//! Replay a repository's history and hold its declared facts against every commit.
//!
//!     cargo run --release --example history -- own  [--rev RANGE] [--out FILE]
//!     cargo run --release --example history -- carried [--rev RANGE] [--out FILE]
//!     cargo run --release --example history -- late --repo DIR --rev REV [--facts FILE] [--record FILE] [--read MODEL] [--out FILE]
//!
//! `own`   This repository's own history. Every commit that has a Python checker (up to 0.16) is
//!         checked by its own `python3 -m pw.check` (PYTHON names another interpreter), with the
//!         declaration, the record, the rules and the calibration the commit itself carries: what
//!         CI said, or would have said, about the commit as it was pushed. (Recorded proofs are
//!         not run through Lean again: the question here is what a commit needed, not whether its
//!         record was tampered with.)
//!
//! `carried`  The same commits, each with the declaration and record it carries, but held by
//!         today's checker: this gives the value every place read as at every commit, which
//!         the older checkers do not print for facts that are in order. Only meaningful for
//!         commits whose record and rules today's checker judges the same way.
//!
//! `late`  A repository that declared its facts late (or never). Today's declaration is held
//!         against every earlier commit: what would have been reported, had the facts been
//!         declared from the start. Places read by a pattern are computed; a place an agent
//!         reads counts as read only for content that some reading in --record is of. With
//!         --read, a blind reader reads each such place whenever its content is one nobody has
//!         read (by `pw maintain`, commit after commit, with no second model); the readings accumulate, so
//!         the same content is never read twice. People's instructions are left out of the
//!         declaration: nobody had laid anything down yet. The rules and the readers'
//!         measurements are those of --repo's working tree.
//!
//! Nothing is written to any repository: each commit is unpacked to a temporary directory and
//! the record is copied.
#[path = "common/pwt.rs"]
mod pwt;

use pwt::{head, tail, truthy, Args, Kernel, PwError, TempDir, CALIBRATION, FACTS, LOG, RULES};
use regex::Regex;
use serde_json::{json, Map, Value};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const USAGE: &str = "history {own,carried,late} [--repo REPO] [--rev REV] [--facts FACTS] [--record RECORD] [--lean {needed,always}] [--read MODEL] [--lean-dir LEAN_DIR] [--out OUT]";

fn git(repo: &Path, args: &[&str]) -> Vec<u8> {
    let r = Command::new("git").arg("-C").arg(repo).args(args).output().expect("git");
    if !r.status.success() {
        panic!("git {} failed ({}): {}", args.join(" "), r.status, String::from_utf8_lossy(&r.stderr));
    }
    r.stdout
}

fn git_text(repo: &Path, args: &[&str]) -> String {
    String::from_utf8_lossy(&git(repo, args)).into_owned()
}

struct Commit {
    sha: String,
    parents: String,
    date: String,
    subject: String,
}

/// Oldest first, parents before children.
fn commits(repo: &Path, rev: &str) -> Vec<Commit> {
    git_text(repo, &["log", "--reverse", "--topo-order", "--format=%H%x09%P%x09%ad%x09%s", "--date=short", rev]).lines().map(|line| {
        let mut f = line.splitn(4, '\t').map(str::to_string);
        Commit { sha: f.next().unwrap_or_default(), parents: f.next().unwrap_or_default(), date: f.next().unwrap_or_default(), subject: f.next().unwrap_or_default() }
    }).collect()
}

fn unpack(repo: &Path, sha: &str, dest: &Path) {
    let mut archive = Command::new("git").arg("-C").arg(repo).args(["archive", sha]).stdout(Stdio::piped()).spawn().expect("git archive");
    let tar = Command::new("tar").arg("-x").arg("-C").arg(dest).stdin(archive.stdout.take().unwrap()).status().expect("tar");
    let done = archive.wait().expect("git archive");
    assert!(done.success() && tar.success(), "could not unpack {}", sha);
}

fn s<'a>(v: &'a Value, key: &str) -> &'a str {
    v.get(key).and_then(Value::as_str).unwrap_or("")
}

fn list(v: &Value, key: &str) -> Vec<Value> {
    v.get(key).and_then(Value::as_array).cloned().unwrap_or_default()
}

/// Why a fact needs attention at a commit: a short word, or None if it is in order.
fn needs(d: &Value) -> Value {
    match s(d, "state") {
        "current" | "re-established" => if list(d, "places").iter().all(|p| truthy(&p["stands"])) { Value::Null } else { json!("unconfirmed") },
        "stale" => json!(if list(d, "unread").iter().any(|u| truthy(&u["broken"])) { "broken" } else { "stale" }),
        other => json!(other),
    }
}

/// What a kernel error was called where the replay keeps it (row["error"]).
fn named(e: PwError) -> String {
    if e.kind == "GateError" {
        panic!("{}", e.msg);
    }
    format!("{}: {}", e.kind, e.msg)
}

/// The facts of `facts` held against the files in `tree`. Without `read`, on a copy of
/// `record`; with it, on `record` itself, which takes the readings a blind reader makes.
fn hold(tree: &Path, facts: &Path, record: Option<&Path>, lean_dir: &Path, always: bool, read: Option<&str>, budget: f64) -> Result<Vec<Value>, String> {
    let work = TempDir::new("pw-history-");
    let scratch: PathBuf = match (read, record) {
        (Some(_), Some(r)) => r.to_path_buf(),
        _ => {
            let scratch = work.path().join(LOG);
            if let Some(r) = record {
                if r.exists() {
                    std::fs::copy(r, &scratch).unwrap();
                }
            }
            scratch
        }
    };
    let mut kernel = Kernel::new(&scratch, "history", Some(lean_dir));
    kernel.always = always;
    kernel.sync(facts).map_err(named)?;
    let mut report = kernel.recheck(tree).map_err(named)?;
    let mut sessions = Vec::new();
    if let Some(model) = read {
        let state = kernel.state().map_err(named)?;
        let agent = |d: &Value, at: &str| -> Result<bool, String> {
            let fact = state["facts"].get(s(d, "h")).ok_or_else(|| format!("KeyError: {}", pwt::py_repr(s(d, "h"))))?;
            let place = list(fact, "places").into_iter().find(|p| s(p, "at") == at).ok_or("StopIteration")?;
            Ok(!truthy(&place["reader"]))
        };
        let mut wanted = 0;
        for d in list(&report, "decisions") {
            for u in list(&d, "unread") {
                if agent(&d, s(&u, "at"))? && !truthy(&u["broken"]) && !s(&u, "why").contains("disagree") && !truthy(&u["declined"]) {
                    wanted += 1;
                }
            }
        }
        if wanted > 0 {
            // pw maintain, on the commit's tree with this record: it reads what nobody has read (and
            // looks at what a pattern reads that no blind reader has, as it is now), with no second model
            std::fs::copy(&scratch, tree.join(LOG)).unwrap();
            std::fs::copy(facts, tree.join(FACTS)).unwrap();
            let r = Command::new(pwt::pw_binary()).arg("maintain").arg("--repo").arg(tree).arg("--lean-dir").arg(lean_dir)
                .args(["--model", model, "--second-model", "", "--budget", &pwt::py_float(budget)]).output().expect("pw maintain");
            std::fs::copy(tree.join(LOG), &scratch).unwrap();
            let stdout = String::from_utf8_lossy(&r.stdout);
            let cost: f64 = Regex::new(r"turns, \$([0-9.]+)").unwrap().captures_iter(&stdout).map(|c| c[1].parse::<f64>().unwrap_or(0.0)).sum();
            let err = tail(String::from_utf8_lossy(&r.stderr).trim(), 300);
            sessions.push(json!({"places": wanted, "cost_usd": (cost * 100.0).round() / 100.0, "error": if err.is_empty() { Value::Null } else { json!(err) }}));
            report = kernel.recheck(tree).map_err(named)?;
        }
    }
    let mut out = Vec::new();
    if !sessions.is_empty() {
        out.push(json!({"sessions": sessions}));
    }
    for d in list(&report, "decisions") {
        let places: Vec<Value> = list(&d, "places").iter().map(|p| {
            let mut m = Map::new();
            for k in ["at", "reads as", "by", "stands"] {
                m.insert(k.into(), p.get(k).cloned().unwrap_or(Value::Null));
            }
            for k in ["against", "not in the whole", "differs from the definition"] {
                if p.get(k).map_or(false, truthy) {
                    m.insert(k.into(), p[k].clone());
                }
            }
            Value::Object(m)
        }).collect();
        let unread: Vec<Value> = list(&d, "unread").iter().map(|u| {
            let mut m = Map::new();
            m.insert("at".into(), u.get("at").cloned().unwrap_or(Value::Null));
            m.insert("why".into(), json!(head(s(u, "why"), 200)));
            m.insert("broken".into(), json!(truthy(&u["broken"])));
            if truthy(&u["declined"]) {
                m.insert("declined".into(), json!(list(u, "declined").iter().map(|x| head(s(x, "why"), 200)).collect::<Vec<_>>()));
            }
            Value::Object(m)
        }).collect();
        out.push(json!({"fact": d["fact"], "state": d["state"], "needs": needs(&d), "places": places, "unread": unread}));
    }
    Ok(out)
}

/// What the commit's own checker says about the commit.
fn own_check(tree: &Path) -> Option<Value> {
    if !tree.join("pw").join("check.py").exists() {
        return None;
    }
    let python = std::env::var("PYTHON").unwrap_or_else(|_| "python3".into());
    let r = Command::new(python).args(["-m", "pw.check", "--repo", "."]).current_dir(tree)
        .env("PYTHONPATH", tree).env("PYTHONDONTWRITEBYTECODE", "1").output().expect("python3");
    let line = Regex::new(r"^(ok  |FAIL|WARN) (\S+)\s+(?:\[[^\]]*\] )?(?:H:\w+ )?fact: (.*)$").unwrap();
    let stdout = String::from_utf8_lossy(&r.stdout).into_owned();
    let lines: Vec<&str> = stdout.lines().collect();
    let mut facts = Vec::new();
    for (i, l) in lines.iter().enumerate() {
        let Some(m) = line.captures(l) else { continue };
        let (mark, state, name) = (&m[1], &m[2], &m[3]);
        let mut detail = Vec::new();
        for more in &lines[i + 1..] {
            if line.is_match(more) {
                break;
            }
            detail.push(more.trim().to_string());
        }
        let why = if mark != "ok  " {
            let broken = detail.iter().any(|x| x.contains("cannot be read as declared") || x.contains("pw.discover"));
            json!(if state == "stale" { if broken { "broken" } else { "stale" } } else if state == "current" || state == "re-established" { "unconfirmed" } else { state })
        } else {
            Value::Null
        };
        let detail = if why.is_null() { vec![] } else { detail };
        facts.push(json!({"fact": name, "state": state, "needs": why, "detail": detail}));
    }
    let code = r.status.code().unwrap_or(-1);
    let stderr = String::from_utf8_lossy(&r.stderr).into_owned();
    let stderr = if (code != 0 && code != 1) || facts.is_empty() { tail(&stderr, 400) } else { String::new() };
    Some(json!({"exit": code, "facts": facts, "stderr": stderr}))
}

struct Replay<'a> {
    repo: &'a Path,
    lean_dir: &'a Path,
    always: bool,
    facts: Option<&'a Path>,
    record: Option<&'a Path>,
    own: bool,
    read: Option<&'a str>,
    carry: &'a [&'a str],
}

fn replay(r: &Replay, rev: &str) -> Vec<Value> {
    let mut rows = Vec::new();
    for (n, c) in commits(r.repo, rev).iter().enumerate() {
        let n = n + 1;
        let tree_dir = TempDir::new("pw-tree-");
        let tree = tree_dir.path();
        unpack(r.repo, &c.sha, tree);
        let changed: Vec<String> = git_text(r.repo, &["show", "--name-only", "--format=", "--first-parent", &c.sha]).split_whitespace().map(str::to_string).collect();
        let mut row = Map::new();
        row.insert("sha".into(), json!(head(&c.sha, 10)));
        row.insert("parents".into(), json!(c.parents.split_whitespace().map(|p| head(p, 10)).collect::<Vec<_>>()));
        row.insert("date".into(), json!(c.date));
        row.insert("subject".into(), json!(c.subject));
        row.insert("changed".into(), json!(changed));
        if r.own {
            let got = if tree.join(FACTS).exists() { own_check(tree) } else { None };
            row.insert("facts".into(), got.as_ref().map_or(Value::Null, |g| g["facts"].clone()));
            if let Some(g) = &got {
                let stderr = s(g, "stderr");
                if !stderr.is_empty() || list(g, "facts").is_empty() {
                    let said = if stderr.is_empty() { "no facts reported" } else { stderr };
                    row.insert("error".into(), json!(head(said.trim().lines().last().unwrap_or(""), 300)));
                }
                row.insert("exit".into(), g["exit"].clone());
            }
        } else if r.facts.is_none() && !tree.join(FACTS).exists() {
            row.insert("facts".into(), Value::Null);
        } else {
            let got = match r.facts {
                None => hold(tree, &tree.join(FACTS), Some(&tree.join(LOG)), r.lean_dir, r.always, None, 3.0),
                Some(facts) => {
                    for name in r.carry {                          // the rules and the readers' measurements of today
                        if r.repo.join(name).exists() {
                            std::fs::copy(r.repo.join(name), tree.join(name)).unwrap();
                        }
                    }
                    hold(tree, facts, r.record, r.lean_dir, r.always, r.read, 3.0)
                }
            };
            match got {
                Ok(mut got) => {
                    if r.facts.is_some() && got.first().map_or(false, |x| x.get("sessions").is_some()) {
                        row.insert("sessions".into(), got.remove(0)["sessions"].clone());
                    }
                    row.insert("facts".into(), json!(got));
                }
                Err(e) => {
                    row.insert("error".into(), json!(head(&e, 300)));
                }
            }
        }
        let mut bad: Vec<String> = row.get("facts").and_then(Value::as_array).into_iter().flatten()
            .filter_map(|f| f["needs"].as_str().filter(|x| !x.is_empty()).map(str::to_string)).collect();
        if let Some(sess) = row.get("sessions").and_then(Value::as_array).filter(|x| !x.is_empty()) {
            bad.push(format!("({} read)", sess.iter().map(|x| x["places"].as_u64().unwrap_or(0)).sum::<u64>()));
        }
        let error = row.get("error").and_then(Value::as_str).filter(|x| !x.is_empty());
        let shown = match error {
            Some(e) => e.to_string(),
            None if row.get("facts").map_or(true, Value::is_null) => "-".to_string(),
            None if bad.is_empty() => "ok".to_string(),
            None => bad.join(", "),
        };
        println!("{:4} {} {:<40} {}", n, s(&Value::Object(row.clone()), "sha"), head(&shown, 40), head(&c.subject, 70));
        rows.push(Value::Object(row));
    }
    rows
}

fn main() {
    let args = Args::parse(USAGE, &["repo", "rev", "facts", "record", "lean", "read", "lean-dir", "out"], &[]);
    let mode = match args.positional.as_slice() {
        [m] if m == "own" || m == "carried" || m == "late" => m.clone(),
        [m] => Args::fail(USAGE, &format!("argument mode: invalid choice: '{}' (choose from 'own', 'carried', 'late')", m)),
        [] => Args::fail(USAGE, "the following arguments are required: mode"),
        more => Args::fail(USAGE, &format!("unrecognized arguments: {}", more[1..].join(" "))),
    };
    let lean = args.get("lean").unwrap_or("needed");
    if lean != "needed" && lean != "always" {
        Args::fail(USAGE, &format!("argument --lean: invalid choice: '{}' (choose from 'needed', 'always')", lean));
    }
    let repo = pwt::absolute(Path::new(args.get("repo").map(PathBuf::from).unwrap_or_else(pwt::root).as_path()));
    let rev = args.get("rev").unwrap_or("HEAD");
    let lean_dir = args.get("lean-dir").map(PathBuf::from).unwrap_or_else(pwt::lean_dir);
    let base = Replay { repo: &repo, lean_dir: &lean_dir, always: lean == "always", facts: None, record: None, own: false, read: None, carry: &[] };
    let rows = match mode.as_str() {
        "own" => replay(&Replay { own: true, ..base }, rev),
        "carried" => replay(&base, rev),
        _ => {
            let work = TempDir::new("pw-history-late-");
            let given = args.get("facts").map(PathBuf::from).unwrap_or_else(|| repo.join(FACTS));
            let declared: Value = serde_json::from_str(&std::fs::read_to_string(&given).unwrap_or_else(|e| panic!("{}: {}", given.display(), e))).expect("a list of facts");
            let declared: Vec<Value> = declared.as_array().expect("a list of facts").iter().map(|d| {
                let mut d = d.clone();
                if let Some(o) = d.as_object_mut() {
                    o.shift_remove("instructions");
                }
                d
            }).collect();
            let facts = work.path().join(FACTS);
            std::fs::write(&facts, serde_json::to_string(&declared).unwrap()).unwrap();
            let record = work.path().join(LOG);                      // the readings made here go to a copy
            std::fs::copy(args.get("record").map(PathBuf::from).unwrap_or_else(|| repo.join(LOG)), &record).expect("the record");
            let read = args.get("read");
            let rows = replay(&Replay { facts: Some(&facts), record: Some(&record), read, carry: &[RULES, CALIBRATION], ..base }, rev);
            if let (Some(_), Some(out)) = (read, args.get("out")) {
                let stem = Path::new(out).with_extension("");
                std::fs::copy(&record, format!("{}.record.jsonl", stem.display())).unwrap();
            }
            rows
        }
    };
    if let Some(out) = args.get("out") {
        pwt::write_json(out, &json!(rows), 1);
    }
}
