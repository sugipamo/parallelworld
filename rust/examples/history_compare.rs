//! Do two replays of the same commits judge them the same?
//!
//!     cargo run --release --example history_compare -- A.json B.json
//!
//! A and B are outputs of the history example (carried or late) over the same commits, e.g. one
//! made with --lean needed and one with --lean always. Every fact at every commit is compared:
//! its state (current and re-established count as the same: both are in order), and for each
//! place what it read as, whether the reading stands, and what it was found to be against or
//! outside of.
use serde_json::Value;

fn place(p: &Value) -> Vec<Value> {
    ["at", "reads as", "stands", "against", "not in the whole", "differs from the definition"].iter().map(|k| p.get(*k).cloned().unwrap_or(Value::Null)).collect()
}

fn load(path: &str) -> Vec<Value> {
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {}", path, e));
    serde_json::from_str::<Value>(&text).unwrap_or_else(|e| panic!("{}: {}", path, e)).as_array().cloned().unwrap_or_default()
}

fn shown(v: Option<&Value>) -> String {
    match v {
        None | Some(Value::Null) => "None".into(),
        Some(Value::String(s)) => s.clone(),
        Some(other) => other.to_string(),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() < 2 {
        eprintln!("usage: history_compare A.json B.json");
        std::process::exit(2);
    }
    let (a, b) = (load(&args[0]), load(&args[1]));
    let shas = |x: &[Value]| x.iter().map(|r| r["sha"].clone()).collect::<Vec<_>>();
    assert!(shas(&a) == shas(&b), "not the same commits");
    let (mut judged, mut different) = (0, 0);
    let same = |s: &str| s.replace("re-established", "current");
    let none = Vec::new();
    for (x, y) in a.iter().zip(&b) {
        if x.get("error").filter(|e| !e.is_null()) != y.get("error").filter(|e| !e.is_null()) {
            different += 1;
            println!("{}: {} / {}", x["sha"].as_str().unwrap_or(""), shown(x.get("error")), shown(y.get("error")));
        }
        let fx = x.get("facts").and_then(Value::as_array).unwrap_or(&none);
        let fy = y.get("facts").and_then(Value::as_array).unwrap_or(&none);
        for (f, g) in fx.iter().zip(fy) {
            judged += 1;
            let (sf, sg) = (f["state"].as_str().unwrap_or(""), g["state"].as_str().unwrap_or(""));
            let pf: Vec<_> = f["places"].as_array().unwrap_or(&none).iter().map(place).collect();
            let pg: Vec<_> = g["places"].as_array().unwrap_or(&none).iter().map(place).collect();
            if same(sf) != same(sg) || pf != pg {
                different += 1;
                println!("{} {}: {} / {}", x["sha"].as_str().unwrap_or(""), f["fact"].as_str().unwrap_or(""), sf, sg);
            }
        }
    }
    println!("{} commits, {} judgements of a fact at a commit, {} different", a.len(), judged, different);
    std::process::exit(if different > 0 { 1 } else { 0 });
}
