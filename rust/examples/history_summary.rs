//! Count what the replays in experiments/history/results/ show.
//!
//!     cargo run --release --example history_summary
//!
//! (Python printed the causes of a commit in the order of a set, which is not fixed from one run
//! to the next; here they are counted in sorted order.)
#[path = "common/pwt.rs"]
mod pwt;

use pwt::{head, py_repr};
use serde_json::Value;
use std::collections::BTreeSet;

fn here() -> std::path::PathBuf {
    pwt::root().join("experiments").join("history").join("results")
}

fn load(name: &str) -> Vec<Value> {
    let path = here().join(name);
    let text = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {}", path.display(), e));
    serde_json::from_str::<Value>(&text).unwrap().as_array().cloned().unwrap_or_default()
}

fn s<'a>(v: &'a Value, key: &str) -> &'a str {
    v.get(key).and_then(Value::as_str).unwrap_or("")
}

fn arr<'a>(v: &'a Value, key: &str) -> &'a [Value] {
    v.get(key).and_then(Value::as_array).map(Vec::as_slice).unwrap_or(&[])
}

fn needs(f: &Value) -> Option<&str> {
    f.get("needs").and_then(Value::as_str).filter(|x| !x.is_empty())
}

/// A Counter, keeping the order in which keys were first counted, printed as Python prints a dict.
#[derive(Default)]
struct Counter(Vec<(String, i64)>);

impl Counter {
    fn add(&mut self, key: &str, n: i64) {
        match self.0.iter_mut().find(|(k, _)| k == key) {
            Some((_, c)) => *c += n,
            None => self.0.push((key.to_string(), n)),
        }
    }

    fn show(&self) -> String {
        format!("{{{}}}", self.0.iter().map(|(k, c)| format!("{}: {}", py_repr(k), c)).collect::<Vec<_>>().join(", "))
    }
}

fn causes(r: &Value) -> BTreeSet<String> {
    arr(r, "facts").iter().filter_map(needs).map(str::to_string).collect()
}

/// Runs of consecutive commits that needed attention: (first, length, causes, the commit that ended it).
fn streaks(rows: &[Value]) -> Vec<(Value, usize, Vec<String>, Option<Value>)> {
    let mut out = Vec::new();
    let mut run: Vec<(Value, BTreeSet<String>)> = Vec::new();
    for r in rows {
        let bad = causes(r);
        if !bad.is_empty() {
            run.push((r.clone(), bad));
        } else if !run.is_empty() {
            let all: BTreeSet<String> = run.iter().flat_map(|(_, b)| b.iter().cloned()).collect();
            out.push((run[0].0.clone(), run.len(), all.into_iter().collect(), Some(r.clone())));
            run.clear();
        }
    }
    if !run.is_empty() {
        let all: BTreeSet<String> = run.iter().flat_map(|(_, b)| b.iter().cloned()).collect();
        out.push((run[0].0.clone(), run.len(), all.into_iter().collect(), None));
    }
    out
}

fn own() {
    let rows: Vec<Value> = load("own.json").into_iter().filter(|r| !arr(r, "facts").is_empty()).collect();
    println!("## own: {} commits carry a declaration and a checker", rows.len());
    let from = |sha: &str| rows.iter().position(|r| s(r, "sha") == sha).unwrap_or_else(|| panic!("{} is not in own.json", sha));
    for (label, part) in [("all of them", &rows[..]), ("since CI ran the check (d3aa0e6be1)", &rows[from("d3aa0e6be1")..]),
                          ("since the unused layer was removed (af6a739e8f)", &rows[from("af6a739e8f")..])] {
        let mut count = Counter::default();
        for r in part {
            for c in causes(r) {
                count.add(&c, 1);
            }
        }
        let ok = part.iter().filter(|r| causes(r).is_empty()).count();
        println!("- {}: {} commits, {} in order, {} not; commits by what was needed: {}", label, part.len(), ok, part.len() - ok, count.show());
    }
    println!("- runs of commits that were not in order:");
    for (first, n, causes, end) in streaks(&rows) {
        let ended = end.map_or("None".to_string(), |e| py_repr(&head(s(&e, "subject"), 60)));
        println!("    {} x{} {:<22} {} -> ended by {}", s(&first, "sha"), n, causes.join("/"), py_repr(&head(s(&first, "subject"), 60)), ended);
    }
    let vals: Vec<Value> = load("own-values.json").into_iter().filter(|r| !arr(r, "facts").is_empty()).collect();
    let mut changes: Vec<[String; 4]> = Vec::new();
    let mut touched = 0;
    for w in vals.windows(2) {
        let (a, b) = (&w[0], &w[1]);
        let files: BTreeSet<&str> = arr(b, "facts").iter().flat_map(|f| arr(f, "places")).map(|p| s(p, "at").split("::").next().unwrap_or("")).collect();
        let changed: BTreeSet<&str> = arr(b, "changed").iter().filter_map(Value::as_str).collect();
        touched += (!files.is_disjoint(&changed)) as usize;
        for f in arr(b, "facts") {
            let Some(old) = arr(a, "facts").iter().rev().find(|x| s(x, "fact") == s(f, "fact")) else {
                changes.push([s(b, "sha").into(), s(f, "fact").into(), "declared".into(), arr(f, "places").len().to_string()]);
                continue;
            };
            let mut moved = Vec::new();
            for p in arr(f, "places") {
                for q in arr(old, "places") {
                    if s(q, "at") == s(p, "at") && q["reads as"] != p["reads as"] {
                        moved.push((s(p, "at"), s(q, "reads as"), s(p, "reads as")));
                    }
                }
            }
            let now: BTreeSet<&str> = arr(f, "places").iter().map(|p| s(p, "at")).collect();
            let was: BTreeSet<&str> = arr(old, "places").iter().map(|p| s(p, "at")).collect();
            let added: Vec<&str> = now.difference(&was).cloned().collect();
            let gone: Vec<&str> = was.difference(&now).cloned().collect();
            if !moved.is_empty() {
                changes.push([s(b, "sha").into(), s(f, "fact").into(),
                              format!("value changed in {} of {} places, state {}", moved.len(), arr(f, "places").len(), s(f, "state")),
                              format!("{} -> {}", head(moved[0].1, 40), head(moved[0].2, 40))]);
            }
            if !added.is_empty() || !gone.is_empty() {
                let both: Vec<&str> = added.iter().chain(gone.iter()).cloned().collect();
                changes.push([s(b, "sha").into(), s(f, "fact").into(), format!("places +{} -{}", added.len(), gone.len()), head(&both.join(", "), 80)]);
            }
        }
    }
    println!("- last {} commits (values read by today's checker): {} of {} touched a file a declared place is in", vals.len(), touched, vals.len().saturating_sub(1));
    for c in changes {
        println!("     {}", c.join(" "));
    }
}

fn late(name: &str) {
    let rows = load(name);
    println!("\n## {}: {} commits, today's declaration held against each", name, rows.len());
    let by_sha = |sha: &str| rows.iter().rev().find(|r| s(r, "sha") == sha);
    let facts: Vec<String> = arr(rows.last().unwrap(), "facts").iter().map(|f| s(f, "fact").to_string()).collect();
    let sessions: Vec<&Value> = rows.iter().flat_map(|r| arr(r, "sessions")).collect();
    let failed = sessions.iter().filter(|x| x.get("error").map_or(false, pwt::truthy) || x.get("no answer").map_or(false, pwt::truthy)).count();
    let cost: f64 = sessions.iter().map(|x| x.get("cost_usd").and_then(Value::as_f64).unwrap_or(0.0)).sum();
    // (the places a session read: a list in the recorded results, their number in what the history example writes)
    let read: u64 = sessions.iter().map(|x| match x.get("places") { Some(Value::Array(a)) => a.len() as u64, Some(n) => n.as_u64().unwrap_or(0), None => 0 }).sum();
    println!("- blind reading: {} place readings in {} sessions over {} commits, ${:.2}; failed sessions {}",
             read, sessions.len(), rows.iter().filter(|r| !arr(r, "sessions").is_empty()).count(), cost, failed);
    let fact_in = |r: &Value, name: &str| -> Value { arr(r, "facts").iter().find(|f| s(f, "fact") == name).cloned().unwrap_or_else(|| panic!("StopIteration: {} at {}", name, s(r, "sha"))) };
    let broken = |f: &Value| -> BTreeSet<String> { arr(f, "unread").iter().filter(|u| pwt::truthy(&u["broken"])).map(|u| s(u, "at").to_string()).collect() };
    for name in &facts {
        let line: Vec<Value> = rows.iter().map(|r| fact_in(r, name)).collect();
        let mut states = Counter::default();
        for f in &line {
            states.add(needs(f).unwrap_or("ok"), 1);
        }
        let first_whole = line.iter().position(|f| !arr(f, "unread").iter().any(|u| pwt::truthy(&u["broken"])));
        println!("- {}: {}; every place readable as declared from commit {} of {}", name, states.show(),
                 first_whole.map_or("None".to_string(), |i| (i + 1).to_string()), rows.len());
        // what happened along the way, each commit against its first parent
        let mut events = Counter::default();
        let mut notes = Vec::new();
        for (r, f) in rows.iter().zip(&line) {
            let parents = arr(r, "parents");
            let Some(parent) = parents.first().and_then(Value::as_str).and_then(by_sha) else { continue };
            let was = fact_in(parent, name);
            let (now_broken, was_broken) = (broken(f), broken(&was));
            let broke: Vec<&String> = now_broken.difference(&was_broken).collect();
            let mended = was_broken.difference(&now_broken).count();
            for at in &broke {
                events.add("a place stopped being readable as declared", 1);
                let why = arr(f, "unread").iter().find(|u| s(u, "at") == at.as_str()).map(|u| s(u, "why")).unwrap_or("");
                notes.push(format!("{} broke {}: {}", s(r, "sha"), at, head(why, 90)));
            }
            events.add("a place became readable as declared", mended as i64);
            for p in arr(f, "places") {
                if let Some(q) = arr(&was, "places").iter().rev().find(|q| s(q, "at") == s(p, "at")) {
                    if q["reads as"] != p["reads as"] {
                        events.add("a place's value changed", 1);
                    }
                }
            }
            let violated = |x: &Value| needs(x) == Some("violated");
            if violated(f) != violated(&was) && broke.is_empty() && mended == 0 {
                let kind = if violated(f) { "places came to differ" } else { "places came to agree" };
                events.add(kind, 1);
                notes.push(format!("{} {}: {}", s(r, "sha"), kind, head(s(r, "subject"), 70)));
            }
        }
        println!("    {}", events.show());
        for n in notes.iter().take(12) {
            println!("      {}", n);
        }
    }
}

fn main() {
    own();
    let mut names: Vec<String> = std::fs::read_dir(here()).unwrap().filter_map(|e| e.ok()).map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.starts_with("miclow") && n.ends_with(".json")).collect();
    names.sort();
    for name in names {
        late(&name);
    }
}
