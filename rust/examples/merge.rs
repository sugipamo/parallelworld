//! Two branches both add to the record. Is the merged record judged the same whichever way
//! the merge is made, and is the judgement the right one?
//!
//!     cargo run --release --example merge -- [--out FILE]
//!
//! Each scenario builds a small repository with real git: a base commit, two branches that
//! each change files and add to pw-log.jsonl the way `pw maintain` would (computed readings,
//! equations, proofs, a blind reader's readings), then both merges, a into b and b into a. The
//! record is merged by git itself with `merge=union`; other files that conflict are resolved
//! the way the scenario says. After each merge the facts are held against the merged files.
//!
//! Reported per scenario: the state of every fact after each merge, whether the two merges
//! agree, whether that is the state the scenario expects, whether every recorded proof still
//! passes Lean, and whether any line of either branch's record was lost.
#[path = "common/pwt.rs"]
mod pwt;

use pwt::{py_repr, Args, Kernel, TempDir};
use serde_json::{json, Map, Value};
use std::collections::BTreeSet;
use std::process::Command;

const MODEL: &str = "claude-opus-5-5";

// (the two facts are kept apart in each file, so that git does not see edits to both as one conflict)
const K: &str = "LIMIT = 14\n\n\n# how the solver is run\n\n\nMODE = \"fast\"\n";
const D: &str = "## Limits\n\nAt most 14 atoms are solved.\n\n## Background\n\nComponents are solved one at a time.\n\n\
The solver is exact.\n\n## Modes\n\nThe default mode is `fast`.\n";

fn limit() -> Value {
    json!({"name": "limit", "type": "Nat", "gloss": "the largest number of atoms that is solved",
           "places": [{"at": "k.py", "read": {"find": "LIMIT = (\\d+)", "as": "nat"}}, "doc.md::Limits"]})
}

fn mode() -> Value {
    json!({"name": "mode", "type": "String", "gloss": "the default mode",
           "places": [{"at": "k.py", "read": {"find": "MODE = \"(\\w+)\"", "as": "string"}}, "doc.md::Modes"]})
}

/// `fact` with `key` set to `value` (in place, as Python's {**fact, key: value}).
fn with(fact: Value, key: &str, value: Value) -> Value {
    let mut f = fact;
    f.as_object_mut().unwrap().insert(key.into(), value);
    f
}

fn places(fact: &Value) -> Vec<Value> {
    fact["places"].as_array().unwrap().clone()
}

/// What a blind reader reads now: (the fact, or any fact with a place there; the place; value; quote).
type Readings = Vec<(Option<&'static str>, String, String, String)>;

fn doc() -> Readings {
    vec![(None, "doc.md::Limits".into(), "14".into(), "At most 14 atoms are solved.".into()),
         (None, "doc.md::Modes".into(), "\"fast\"".into(), "The default mode is `fast`.".into())]
}

// a blind reader has looked at what the patterns read, once: that holds while the patterns stay as they are
fn code() -> Readings {
    vec![(Some("limit"), "k.py".into(), "14".into(), "LIMIT = 14".into()),
         (Some("mode"), "k.py".into(), "\"fast\"".into(), "MODE = \"fast\"".into())]
}

fn one(at: &str, value: &str, quote: &str) -> Readings {
    vec![(None, at.into(), value.into(), quote.into())]
}

struct Repo {
    dir: TempDir,
    n: usize,
}

struct Git {
    code: i32,
    stdout: String,
}

impl Repo {
    fn new() -> Repo {
        let r = Repo { dir: TempDir::new("pw-merge-"), n: 0 };
        r.git(&["init", "-q", "-b", "base"], &[0]);
        r.write(".gitattributes", "pw-log.jsonl merge=union\n");
        r.write("pw-calibration.json", &json!([{"model": MODEL, "instructions": pwt::instructions(),
                 "planted": {"n": 27, "read": 27, "stuck": 0}, "decoys": {"n": 27, "accepted": 0}}]).to_string());
        r.write("k.py", K);
        r.write("doc.md", D);
        r.facts(&[limit(), mode()]);
        r
    }

    fn git(&self, args: &[&str], ok: &[i32]) -> Git {
        let r = Command::new("git").args(["-c", "user.name=pw", "-c", "user.email=pw@example.invalid"]).args(args).current_dir(self.dir.path()).output().expect("git");
        let code = r.status.code().unwrap_or(-1);
        let stdout = String::from_utf8_lossy(&r.stdout).into_owned();
        if !ok.contains(&code) {
            panic!("git {}: {}{}", args.join(" "), stdout, String::from_utf8_lossy(&r.stderr));
        }
        Git { code, stdout }
    }

    fn write(&self, path: &str, text: &str) {
        std::fs::write(self.dir.path().join(path), text).unwrap();
    }

    fn read(&self, path: &str) -> String {
        std::fs::read_to_string(self.dir.path().join(path)).unwrap()
    }

    fn sub(&self, path: &str, old: &str, new: &str) {
        let text = self.read(path);
        assert!(text.contains(old), "{} {}", path, old);
        self.write(path, &text.replace(old, new));
    }

    fn facts(&self, declared: &[Value]) {
        self.write("pw-facts.json", &(pwt::dumps_indent(&json!(declared), 1) + "\n"));
    }

    fn kernel(&self, actor: &str) -> Kernel {
        let k = Kernel::new(&self.dir.path().join("pw-log.jsonl"), actor, Some(&pwt::lean_dir()));
        k.sync(&self.dir.path().join("pw-facts.json")).unwrap_or_else(|e| panic!("{}", e));
        k
    }

    /// What a round of pw maintain leaves in the record: `readings` for the places a blind
    /// reader reads now; then everything is held against the files.
    fn maintain(&mut self, readings: &Readings) {
        self.n += 1;
        let k = self.kernel(&format!("reader-{}", self.n));
        let st = k.state().unwrap_or_else(|e| panic!("{}", e));
        let withdrawn = &st["withdrawn"];
        let gone = |h: &str| match withdrawn { Value::Object(m) => m.contains_key(h), Value::Array(a) => a.iter().any(|x| x == h), _ => false };
        for (h, fact) in st["facts"].as_object().unwrap() {
            for p in fact["places"].as_array().unwrap() {
                let at = p["at"].as_str().unwrap();
                let name = fact["name"].as_str().unwrap_or("");
                let got = readings.iter().find(|r| r.0 == Some(name) && r.1 == at).or_else(|| readings.iter().find(|r| r.0.is_none() && r.1 == at));
                if let Some((_, _, value, quote)) = got {
                    if !gone(h) {
                        k.read_place(h, at, value, self.dir.path(), quote, true, MODEL).unwrap_or_else(|e| panic!("{}", e));
                    }
                }
            }
        }
        k.recheck(self.dir.path()).unwrap_or_else(|e| panic!("{}", e));
    }

    fn commit(&self, message: &str) {
        self.git(&["add", "-A"], &[0]);
        self.git(&["commit", "-q", "-m", message], &[0]);
    }

    /// Hold the facts against the files, on a copy of the record; and run its proofs through Lean again.
    fn states(&self) -> (Map<String, Value>, usize) {
        let work = TempDir::new("pw-merge-check-");
        std::fs::copy(self.dir.path().join("pw-log.jsonl"), work.path().join("pw-log.jsonl")).unwrap();
        let k = Kernel::new(&work.path().join("pw-log.jsonl"), "check", Some(&pwt::lean_dir()));
        let proofs = k.state().unwrap_or_else(|e| panic!("{}", e))["proofs"].clone();
        let recorded = match proofs { Value::Object(m) => Value::Array(m.keys().map(|x| json!(x)).collect()), other => other };
        k.sync(&self.dir.path().join("pw-facts.json")).unwrap_or_else(|e| panic!("{}", e));
        let mut out = Map::new();
        for d in k.recheck(self.dir.path()).unwrap_or_else(|e| panic!("{}", e))["decisions"].as_array().unwrap() {
            let state = d["state"].as_str().unwrap_or("").to_string();
            let standing = d["places"].as_array().map_or(true, |ps| ps.iter().all(|p| pwt::truthy(&p["stands"])));
            let mut s = state.clone() + if standing || (state != "current" && state != "re-established") { "" } else { " (a reading does not stand)" };
            if state == "stale" {
                let whys: BTreeSet<String> = d["unread"].as_array().into_iter().flatten().map(|u| pwt::head(u["why"].as_str().unwrap_or(""), 60)).collect();
                s += &format!(": {}", whys.into_iter().collect::<Vec<_>>().join("; "));
            }
            out.insert(d["fact"].as_str().unwrap_or("").to_string(), json!(s));
        }
        let refused = k.verify(Some(recorded)).unwrap_or_else(|e| panic!("{}", e));
        (out, refused.as_array().map_or(0, Vec::len))
    }
}

/// A dict of strings as Python prints it.
fn show(m: &Map<String, Value>) -> String {
    format!("{{{}}}", m.iter().map(|(k, v)| format!("{}: {}", py_repr(k), py_repr(v.as_str().unwrap_or("")))).collect::<Vec<_>>().join(", "))
}

fn same(a: &Map<String, Value>, b: &Map<String, Value>) -> bool {
    a.len() == b.len() && a.iter().all(|(k, v)| b.get(k) == Some(v))
}

type Change = Box<dyn Fn(&mut Repo)>;

fn base(repo: &mut Repo, both: bool) {
    let mut r = code();
    if both {
        r.extend(doc());
    }
    repo.maintain(&r);
    repo.commit("base");
}

/// Run one scenario; `a` and `b` change a branch and commit; `resolve` settles conflicts in other files.
fn scenario(name: &str, expect: &[(&str, &str)], a: Change, b: Change, resolve: Option<Change>, setup: Option<Change>, note: &str) -> Value {
    let expected: Map<String, Value> = expect.iter().map(|(f, s)| (f.to_string(), json!(s))).collect();
    let mut merges = Map::new();
    for order in ["a into b", "b into a"] {
        let mut repo = Repo::new();
        match &setup { Some(s) => s(&mut repo), None => base(&mut repo, true) }
        for (branch, change) in [("a", &a), ("b", &b)] {
            repo.git(&["checkout", "-q", "-b", branch, "base"], &[0]);
            change(&mut repo);
            repo.commit(branch);
        }
        let lines = |br: &str| -> BTreeSet<String> { repo.git(&["show", &format!("{}:pw-log.jsonl", br)], &[0]).stdout.lines().map(str::to_string).collect() };
        let (la, lb) = (lines("a"), lines("b"));
        let (into, other) = if order == "a into b" { ("b", "a") } else { ("a", "b") };
        repo.git(&["checkout", "-q", into], &[0]);
        let m = repo.git(&["merge", "--no-edit", "-q", other], &[0, 1]);
        let conflicted: Vec<String> = repo.git(&["diff", "--name-only", "--diff-filter=U"], &[0]).stdout.split_whitespace().map(str::to_string).collect();
        if m.code != 0 {
            match &resolve {
                None => panic!("{}: unexpected conflict in {:?}", name, conflicted),
                Some(f) => f(&mut repo),
            }
            repo.commit("merge");
        }
        let merged: Vec<String> = repo.read("pw-log.jsonl").lines().map(str::to_string).collect();
        let distinct: BTreeSet<&String> = merged.iter().collect();
        let (states, refused) = repo.states();
        let lost = la.union(&lb).filter(|l| !distinct.contains(l)).count();
        merges.insert(order.into(), json!({"states": states, "conflicts": conflicted, "proofs refused": refused,
                                           "record lines lost": lost, "record lines twice": merged.len() - distinct.len()}));
    }
    let x = merges["a into b"]["states"].as_object().unwrap().clone();
    let y = merges["b into a"]["states"].as_object().unwrap().clone();
    let either = same(&x, &y);
    let fits = |got: &str, want: &str| got.starts_with(want) || (want == "current" && got == "re-established"); // (in order either way)
    let keys = |m: &Map<String, Value>| m.keys().cloned().collect::<BTreeSet<_>>();
    let as_expected = keys(&x) == keys(&expected) && expected.iter().all(|(f, s)| fits(x[f].as_str().unwrap_or(""), s.as_str().unwrap()));
    let mark = if either && as_expected { "ok  " } else { "DIFF" };
    println!("{} {}\n       a into b: {}\n       b into a: {}\n       expected: {}", mark, name, show(&x), show(&y), show(&expected));
    for (o, r) in &merges {
        let refused = r["proofs refused"].as_u64().unwrap();
        let lost = r["record lines lost"].as_u64().unwrap();
        if refused > 0 || lost > 0 {
            println!("       {}: {} proof(s) refused, {} record line(s) lost", o, refused, lost);
        }
    }
    json!({"scenario": name, "expected": expected, "note": note, "merges": merges, "same either way": either, "as expected": as_expected})
}

fn run() -> Vec<Value> {
    let mut out = Vec::new();

    // 1. each branch changes another fact, in all its places, and reads the prose again
    let a = || -> Change { Box::new(|r: &mut Repo| {
        r.sub("k.py", "LIMIT = 14", "LIMIT = 15");
        r.sub("doc.md", "At most 14", "At most 15");
        r.maintain(&one("doc.md::Limits", "15", "At most 15 atoms are solved."));
    }) };
    let b: Change = Box::new(|r: &mut Repo| {
        r.sub("k.py", "MODE = \"fast\"", "MODE = \"safe\"");
        r.sub("doc.md", "is `fast`", "is `safe`");
        r.maintain(&one("doc.md::Modes", "\"safe\"", "The default mode is `safe`."));
    });
    out.push(scenario("each branch changes another fact", &[("limit", "current"), ("mode", "current")], a(), b, None, None, ""));

    // 2. both branches do nothing but read the same unchanged places (two sessions ran maintain)
    out.push(scenario("both branches read the same places", &[("limit", "current"), ("mode", "current")],
                      Box::new(|r: &mut Repo| r.maintain(&doc())), Box::new(|r: &mut Repo| r.maintain(&doc())), None,
                      Some(Box::new(|r: &mut Repo| base(r, false))), ""));

    // 3. the classic: one branch changes the value everywhere it knows, the other adds a place that states the old value
    let b3: Change = Box::new(|r: &mut Repo| {
        r.write("notes.md", "## Size\n\nComponents have up to 14 atoms.\n");
        let mut p = places(&limit());
        p.push(json!("notes.md::Size"));
        r.facts(&[with(limit(), "places", json!(p)), mode()]);
        r.maintain(&one("notes.md::Size", "14", "Components have up to 14 atoms."));
    });
    out.push(scenario("one branch changes the value, the other adds a place stating the old one",
                      &[("limit", "violated"), ("mode", "current")], a(), b3, None, None,
                      "no file conflicts: git merges cleanly, and the merged tree is inconsistent"));

    // 4. both change the same value, differently; the conflict is resolved file by file, inconsistently
    let b4 = || -> Change { Box::new(|r: &mut Repo| {
        r.sub("k.py", "LIMIT = 14", "LIMIT = 16");
        r.sub("doc.md", "At most 14", "At most 16");
        r.maintain(&one("doc.md::Limits", "16", "At most 16 atoms are solved."));
    }) };
    let mixed: Change = Box::new(|r: &mut Repo| {          // the code from a, the prose from b
        r.write("k.py", &K.replace("14", "15"));
        r.write("doc.md", &D.replace("14", "16"));
    });
    out.push(scenario("both change the value; conflicts resolved one file from each side",
                      &[("limit", "violated"), ("mode", "current")], a(), b4(), Some(mixed), None, ""));

    let all_a: Change = Box::new(|r: &mut Repo| {
        r.write("k.py", &K.replace("14", "15"));
        r.write("doc.md", &D.replace("14", "15"));
    });
    out.push(scenario("both change the value; conflicts resolved for one side throughout",
                      &[("limit", "current"), ("mode", "current")], a(), b4(), Some(all_a), None,
                      "the other branch's readings are of text that is no longer there, and are simply not used"));

    // 5. the two readers read the same text differently
    let b5: Change = Box::new(|r: &mut Repo| r.maintain(&one("doc.md::Limits", "41", "At most 14 atoms are solved.")));
    let setup5: Change = Box::new(|r: &mut Repo| {
        let mut x = code();
        x.push(doc().remove(1));
        r.maintain(&x);
        r.commit("base");
    });
    out.push(scenario("two readers read the same passage differently", &[("limit", "disputed"), ("mode", "current")],
                      Box::new(|r: &mut Repo| r.maintain(&vec![doc().remove(0)])), b5, None, Some(setup5), ""));

    // 6. one branch stops declaring a fact, the other goes on reading it
    let a6 = || -> Change { Box::new(|r: &mut Repo| {
        r.facts(&[mode()]);
        r.maintain(&vec![]);
    }) };
    fn b6(r: &mut Repo) {
        r.sub("doc.md", "At most 14 atoms are solved.", "At most 14 atoms are solved at once.");
        r.maintain(&one("doc.md::Limits", "14", "At most 14 atoms are solved at once."));
    }
    out.push(scenario("one branch withdraws a fact, the other reads it again", &[("mode", "current")], a6(), Box::new(b6), None, None, ""));

    let keep: Change = Box::new(|r: &mut Repo| r.facts(&[limit(), mode()]));
    let b6b: Change = Box::new(|r: &mut Repo| {           // touches the declaration too, so that git cannot settle it alone
        let mut p = places(&limit());
        p.reverse();
        r.facts(&[with(limit(), "places", json!(p)), mode()]);
        b6(r);
    });
    out.push(scenario("... and the merge keeps the fact after all", &[("limit", "current"), ("mode", "current")], a6(), b6b, Some(keep), None,
                      "the record holds a withdrawal, and the fact is declared again"));

    // 7. one branch rewords the question, the other rewrites the passage; each reads again on its side
    let a7: Change = Box::new(|r: &mut Repo| {
        r.facts(&[with(limit(), "gloss", json!("the largest number of atoms a component may have for inference to be exact")), mode()]);
        r.maintain(&vec![doc().remove(0)]);
    });
    out.push(scenario("one branch rewords the question, the other rewrites the passage", &[("limit", "stale"), ("mode", "current")], a7, Box::new(b6), None, None,
                      "neither reading answers the new question about the new text: it has to be read once more"));

    // 8. both branches add another place to the same fact
    fn add(path: &'static str, text: &'static str, quote: &'static str) -> Change {
        Box::new(move |r: &mut Repo| {
            r.write(path, text);
            let mut p = places(&limit());
            p.push(json!(format!("{}::Size", path)));
            r.facts(&[with(limit(), "places", json!(p)), mode()]);
            r.maintain(&one(&format!("{}::Size", path), "14", quote));
        })
    }
    let both_places: Change = Box::new(|r: &mut Repo| {
        let mut p = places(&limit());
        p.extend([json!("one.md::Size"), json!("two.md::Size")]);
        r.facts(&[with(limit(), "places", json!(p)), mode()]);
    });
    out.push(scenario("both branches add a place to the same fact", &[("limit", "current"), ("mode", "current")],
                      add("one.md", "## Size\n\nUp to 14 atoms.\n", "Up to 14 atoms."),
                      add("two.md", "## Size\n\nNo more than 14 atoms.\n", "No more than 14 atoms."), Some(both_places), None,
                      "pw-facts.json conflicts as text and is resolved by listing both places"));
    out
}

fn main() {
    let usage = "merge [--out OUT]";
    let args = Args::parse(usage, &["out"], &[]);
    if !args.positional.is_empty() {
        Args::fail(usage, &format!("unrecognized arguments: {}", args.positional.join(" ")));
    }
    let results = run();
    println!("\n{} of {} the same either way, {} as expected",
             results.iter().filter(|r| r["same either way"] == true).count(), results.len(),
             results.iter().filter(|r| r["as expected"] == true).count());
    if let Some(out) = args.get("out") {
        pwt::write_json(out, &json!(results), 1);
    }
}
