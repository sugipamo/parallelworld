//! The way in (pw start): each step that is not done yet, in order, saying before a step that
//! calls an agent what it may cost. Every step looks at the repository to see whether it is done,
//! so running it again goes on from where it stopped.
//!
//!   1. pw init                         no pw-facts.json yet
//!   2. pw discover --new --apply       nothing declared: an agent proposes facts (each checked)
//!   3. pw calibrate                    the reader is not measured here, under its instructions
//!   4. pw maintain                     places nobody has read, as they are now
//!   5. pw check
//!   6. pw confirm --ask               a reading only a person can settle, at a terminal (no cost)
use crate::agent;
use crate::kernel;
use crate::util::*;
use serde_json::Value;
use std::io::{BufRead, IsTerminal, Write};
use std::path::{Path, PathBuf};
use std::process::Command;

/// The files the steps write, which belong in the repository.
const KEPT: [&str; 5] = ["pw-facts.json", "pw-log.jsonl", "pw-calibration.json", ".gitattributes", ".github/workflows/facts.yml"];

struct Step<'a> {
    what: &'a str,
    args: Vec<String>,
    cost: String,
}

/// Run this executable with `args`, in the open: what it prints is what the user sees. Its exit status.
fn run(args: &[String]) -> R<i32> {
    let status = Command::new(agent::me()).args(args).env("PW_START", "1").status().map_err(|e| format!("{}: {}", agent::me(), e))?;
    Ok(status.code().unwrap_or(2))
}

/// Whether to take a step that calls an agent: --yes; else asked, where someone can answer.
fn agreed(step: &Step, yes: bool) -> bool {
    let shown: Vec<String> = step.args.iter().map(|a| if a.is_empty() { "\"\"".to_string() } else { a.clone() }).collect();
    println!("\nNext: {}\n  pw {}\n  {}", step.what, shown.join(" "), step.cost);
    if yes {
        return true;
    }
    if !std::io::stdin().is_terminal() {
        println!("Stopped before it (nothing was spent). To take it: pw start --yes, or the command above.");
        return false;
    }
    print!("Take this step? [y/N] ");
    let _ = std::io::stdout().flush();
    let mut line = String::new();
    let _ = std::io::stdin().lock().read_line(&mut line);
    if matches!(line.trim(), "y" | "Y" | "yes") {
        return true;
    }
    println!("Stopped (nothing was spent). pw start goes on from here.");
    false
}

/// Whether a reading stated by a reader, which no person has confirmed or rejected, keeps a fact from holding.
fn waits_on_a_person(repo: &Path) -> bool {
    Command::new(agent::me()).args(["check", "--repo", &repo.display().to_string(), "--json"]).output().ok()
        .and_then(|o| serde_json::from_slice::<Value>(&o.stdout).ok())
        .map_or(false, |rep| rep["decisions"].as_array().into_iter().flatten().flat_map(|d| d["places"].as_array().into_iter().flatten())
            .any(|p| p["by"] == "stated" && !p["stands"].as_bool().unwrap_or(true)
                 && !p["has"].get("confirmed by a person").and_then(Value::as_bool).unwrap_or(false)))
}

fn declared(repo: &Path) -> R<Vec<Value>> {
    let text = std::fs::read_to_string(repo.join("pw-facts.json")).map_err(|e| format!("pw-facts.json: {}", e))?;
    serde_json::from_str(&text).map_err(|e| format!("pw-facts.json is not JSON: {}", e))
}

pub fn command(args: &[String]) -> R<i32> {
    let usage = "pw start [--repo DIR] [--yes] [--model M] [--second-model M] [--budget DOLLARS]";
    let (mut repo, mut yes, mut model, mut budget) = (PathBuf::from("."), false, agent::MODEL.to_string(), None::<String>);
    let mut second: Option<String> = None;
    let mut i = 0;
    while i < args.len() {
        let flag = args[i].clone();
        let mut value = |what: &str| { i += 1; args.get(i).cloned().ok_or(format!("{} needs {}", flag, what)) };
        match flag.as_str() {
            "--repo" => repo = PathBuf::from(value("a directory")?),
            "--yes" | "-y" => yes = true,
            "--model" => model = value("a model")?,
            "--second-model" => second = Some(value("a model")?).filter(|m| !m.is_empty()),
            "--budget" => {
                let b = value("an amount in dollars")?;
                b.parse::<f64>().map_err(|_| "--budget is an amount in dollars".to_string())?;
                budget = Some(b);
            }
            other => return Err(format!("unknown argument {}; {}", other, usage)),
        }
        i += 1;
    }
    let repo = std::fs::canonicalize(&repo).map_err(|e| format!("{}: {}", repo.display(), e))?;
    // what the steps may write, as it was before: at the end, what changed is what there is to commit
    let before: Vec<Option<Vec<u8>>> = KEPT.iter().map(|f| std::fs::read(repo.join(f)).ok()).collect();
    let r = repo.display().to_string();
    let with = |cmd: &str, extra: &[&str], default_budget: f64| -> (Vec<String>, f64) {
        let mut a: Vec<String> = [cmd, "--repo", &r, "--model", &model].iter().map(|x| x.to_string()).collect();
        a.extend(extra.iter().map(|x| x.to_string()));
        let b = budget.clone().unwrap_or(default_budget.to_string());
        if budget.is_some() {
            a.extend(["--budget".to_string(), b.clone()]);
        }
        (a, b.parse().unwrap_or(default_budget))
    };

    // 1. set up
    if !repo.join("pw-facts.json").exists() {
        println!("1. Setting up (no cost): pw init");
        if run(&["init".into(), "--repo".into(), r.clone()])? != 0 {
            return Ok(2);
        }
    } else {
        println!("1. Set up already: pw-facts.json is there");
    }

    // 2. facts
    if declared(&repo)?.is_empty() {
        agent::ready()?;
        let (a, b) = with("discover", &["--new", "--apply", "--confirm-model", &model], 5.0);
        let step = Step { what: "nothing is declared yet: have an agent propose facts, each place it names checked against the file",
                          args: a, cost: format!("Agent sessions: a few, each spending at most ${} (--budget); each says what it spent.", cents(b)) };
        if !agreed(&step, yes) {
            return Ok(1);
        }
        run(&step.args)?;
        if declared(&repo)?.is_empty() {
            println!("\nNo fact was taken. Declare what this repository states in more than one place in pw-facts.json (pw help facts says how), then run pw start again.");
            return Ok(1);
        }
    } else {
        println!("2. Facts declared already: {} in pw-facts.json", declared(&repo)?.len());
    }

    // 3. the readers measured here: the model, and a second one where asked for
    let readers: Vec<String> = std::iter::once(model.clone()).chain(second.clone().filter(|s| *s != model)).collect();
    for (k, m) in readers.iter().enumerate() {
        if kernel::counts_here(&repo, m) {
            println!("3. Reader measured already: {} (pw-calibration.json)", m);
            continue;
        }
        agent::ready()?;
        let (mut a, b) = with("calibrate", &[], 2.0);
        a[4] = m.clone();                                   // (--model M)
        let why = if k == 0 { "measure it on planted changes with known answers" } else { "the second reader: measure it too, so that what one reader alone read can stand without a person" };
        let step = Step { what: &format!("{} is not measured here as a reader: {}", m, why),
                          args: a, cost: format!("Agent sessions: about 10 to 20, in parallel, each spending at most ${} (--budget). A typical run spends a few dollars; it says what it spent.", cents(b)) };
        if !agreed(&step, yes) {
            return Ok(1);
        }
        run(&step.args)?;
        // every rate as measured meets the bar, but too few trials to be sure of it (one miss in 27): one more run, once
        if !kernel::counts_here(&repo, m) && more_would_tell(&repo, m) {
            let mut again = step.args.clone();
            again.extend(["--seed".to_string(), "2".to_string()]);
            let more = Step { what: &format!("{} read as well as the bar asks, but on too few trials to be sure of it: measure it once more, the counts are added up", m),
                              args: again, cost: step.cost.clone() };
            if !agreed(&more, yes) {
                return Ok(1);
            }
            run(&more.args)?;
        }
        if !kernel::counts_here(&repo, m) {
            println!("\n{} did not meet the bar of pw-rules.json here, so its readings would not count: see what pw calibrate printed above. Nothing further is taken.", m);
            return Ok(1);
        }
    }

    // 4. read what is not read, as it is now (maintain says itself when there is nothing to read)
    // (the readers measured here: a reader not measured would read what does not count)
    let second_arg = second.clone().unwrap_or_default();
    let (a, b) = with("maintain", &["--second-model", &second_arg], 3.0);
    let unread = Command::new(agent::me()).args(["check", "--repo", &r, "--json"]).output().ok()
        .and_then(|o| serde_json::from_slice::<Value>(&o.stdout).ok())
        .map_or(true, |rep| rep["decisions"].as_array().map_or(false, |ds| ds.iter().any(|d| {
            d["unread"].as_array().map_or(false, |u| !u.is_empty())
                // (a reading by a measured reader that still does not stand waits on a person, not on reading again)
                || d["places"].as_array().map_or(false, |ps| ps.iter().any(|p| !p["stands"].as_bool().unwrap_or(true)
                    && !(p["by"] == "stated" && p["has"].get("blind").and_then(Value::as_bool).unwrap_or(false)
                         && (second.is_none() || p["has"].get("read the same by a second model").and_then(Value::as_bool).unwrap_or(false)))))
        })));
    if unread {
        agent::ready()?;
        let step = Step { what: "have a blind reader read the places no reading of stands yet", args: a,
                          cost: format!("Agent sessions: about one per place of a fact, each spending at most ${} (--budget); it says what it spent.", cents(b)) };
        if !agreed(&step, yes) {
            return Ok(1);
        }
        run(&step.args)?;
    } else {
        println!("4. Every place is read as it is now");
    }

    // 5. where it stands
    println!("\n5. The check, as CI runs it: pw check");
    let mut code = run(&["check".into(), "--repo".into(), r.clone()])?;
    // 6. what only a person can settle: a reading no rule lets stand, put to whoever is at the terminal
    if code == 1 && waits_on_a_person(&repo) {
        if std::io::stdin().is_terminal() {
            println!("\n6. Readings only a person can settle (no cost): pw confirm --ask");
            run(&["confirm".into(), "--repo".into(), r.clone(), "--ask".into()])?;
            println!("\nThe check again: pw check");
            code = run(&["check".into(), "--repo".into(), r.clone()])?;
        } else {
            println!("\n6. Some readings only a person can settle: pw confirm --ask --repo {} (in a terminal; each is shown with its passage, no cost)", r);
        }
    }
    if code == 0 {
        let changed: Vec<&str> = KEPT.iter().zip(&before).filter(|(f, b)| std::fs::read(repo.join(f)).ok() != **b).map(|(f, _)| *f).collect();
        if changed.is_empty() {
            println!("\nDone. Nothing changed: there is nothing to commit.");
        } else {
            println!("\nDone. Commit what changed: {}.", changed.join(", "));
            println!("(pw init --hook adds a git pre-commit hook that runs pw check before each commit.)");
        }
    } else if code == 1 {
        println!("\nWhat the check says above needs a person (or another step it names). pw start goes on from there when run again.");
    }
    Ok(code)
}

/// Whether a reader not counted yet could be counted after one more run: it has been measured once,
/// and every rate as measured (not its bound) meets the bar of pw-rules.json.
fn more_would_tell(repo: &Path, model: &str) -> bool {
    let Ok(pooled) = crate::text::measurements(repo, Some(&kernel::instructions_id())) else { return false };
    let Some(m) = pooled.iter().find(|m| m["model"] == model) else { return false };
    let n = |k: &str| m[k].as_f64().unwrap_or(0.0);
    let bar = kernel::rules(repo).ok().and_then(|r| r.get("a blind reader counts if measured").cloned()).unwrap_or_default();
    let at = |k: &str| bar.get(k).and_then(Value::as_f64);
    let rate = |a: f64, b: f64| if b > 0.0 { a / b } else { 0.0 };
    n("runs") == 1.0 && n("planted") > 0.0
        && at("read at least").map_or(true, |x| rate(n("read"), n("planted")) >= x)
        && at("stuck at most").map_or(true, |x| rate(n("stuck"), n("planted")) <= x)
        && at("takes another thing for it at most").map_or(true, |x| rate(n("accepted"), n("decoys")) <= x)
        && at("picks one of two values at most").map_or(true, |x| rate(n("picked"), n("twice")) <= x)
}

fn cents(x: f64) -> String {
    if x.fract() == 0.0 { format!("{}", x as i64) } else { format!("{:.2}", x) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn one_more_run_only_where_the_rates_meet_the_bar_and_the_trials_are_too_few() {
        let dir = std::env::temp_dir().join(format!("pw-start-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let run = |read: i64, accepted: i64| json!({"model": "m", "instructions": kernel::instructions_id(),
            "planted": {"n": 27, "read": read, "stuck": 0}, "decoys": {"n": 30, "accepted": accepted}, "twice": {"n": 34, "picked": 6}});
        let with = |runs: Value| { std::fs::write(dir.join("pw-calibration.json"), runs.to_string()).unwrap(); more_would_tell(&dir, "m") };
        assert!(with(json!([run(26, 0)])));                 // one miss in 27: 0.96 read, but the bound is 0.81
        assert!(!with(json!([run(20, 0)])));                // reads too few as measured
        assert!(!with(json!([run(26, 9)])));                // takes too many decoys as measured
        assert!(!with(json!([run(26, 0), run(26, 0)])));    // measured twice already
        assert!(!more_would_tell(&dir, "other"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn changes_declined_every_time_where_the_text_as_it_is_is_read_are_left_out_of_the_read_rate() {
        let dir = std::env::temp_dir().join(format!("pw-start-left-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let trial = |place: &str, kind: &str, out: &str| json!({"place": place, "fact": "factor", "kind": kind, "outcome": out});
        // each run: `bad` changes declined at how-to.rst, the rest read elsewhere, and the text of how-to.rst as it is
        let run = |bad: usize, control: &str| {
            let mut ts: Vec<Value> = (0..bad).map(|_| trial("how-to.rst", "value replaced", "declined")).collect();
            ts.extend((bad..27).map(|i| trial(&format!("f{}.md", i), "value replaced", "read")));
            ts.push(trial("how-to.rst", "unchanged", control));
            json!({"model": "m", "instructions": kernel::instructions_id(), "planted": {"n": 27, "read": 27 - bad, "stuck": 0},
                   "decoys": {"n": 30, "accepted": 0}, "twice": {"n": 34, "picked": 0}, "trials": ts})
        };
        let with = |runs: Value| { std::fs::write(dir.join("pw-calibration.json"), runs.to_string()).unwrap(); kernel::counts_here(&dir, "m") };
        assert!(with(json!([run(3, "read"), run(3, "read")])));          // 48/48 once the 6 are left out
        assert!(!with(json!([run(3, "read"), run(3, "declined")])));     // the text as it is was not read either
        assert!(!with(json!([run(1, "read")])));                         // too few to tell: 26/27, as measured
        assert!(!with(json!([run(6, "read"), run(6, "read")])));         // 12 of 54 is more than a fifth
        let m = &crate::text::measurements(&dir, Some(&kernel::instructions_id())).unwrap()[0];
        assert_eq!(m["left out"], json!([]));
        std::fs::write(dir.join("pw-calibration.json"), json!([run(3, "read"), run(3, "read")]).to_string()).unwrap();
        let m = &crate::text::measurements(&dir, Some(&kernel::instructions_id())).unwrap()[0];
        assert_eq!((m["planted"].clone(), m["read"].clone(), m["left out"].clone()), (json!(48), json!(48), json!([{"place": "how-to.rst", "fact": "factor", "n": 6}])));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
