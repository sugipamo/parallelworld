//! How long does a check take as the number of facts grows?
//!
//!     cargo run --release --example scale -- [--sizes 5 20 50] [--lean always|needed] [--out FILE]
//!
//! A repository is made up with N facts, each stated in a code file (read by a pattern) and in
//! a table of a document (read by a pattern). Timed, each in a fresh process, as `pw check`
//! would run:
//!
//!   cold     no record yet: every equation is put to Lean
//!   warm     the record holds the proofs (after `pw check --record`): nothing is put to Lean
//!   verify   warm, with --verify: every recorded proof is run through Lean again (what CI does)
//!   one      warm, after one value was changed in one place: one new equation
//!
//! With --lean always (as these were first measured) every comparison is put to Lean; with
//! --lean needed (the default since 0.10) written-out values are compared as they stand, and
//! nothing here is put to Lean at all.
#[path = "common/pwt.rs"]
mod pwt;

use pwt::{py_float, tenth, Args, TempDir};
use serde_json::json;
use std::path::Path;
use std::process::Command;
use std::time::Instant;

const USAGE: &str = "scale [--sizes N [N ...]] [--lean {always,needed}] [--out OUT]";

fn make(n: usize) -> TempDir {
    let repo = TempDir::new("pw-scale-");
    let dir = repo.path();
    std::fs::write(dir.join("k.py"), (0..n).map(|i| format!("LIMIT_{} = {}\n", i, 100 + i)).collect::<String>()).unwrap();
    std::fs::write(dir.join("doc.md"), format!("## Limits\n\n| name | value |\n|---|---|\n{}", (0..n).map(|i| format!("| limit {} | {} |\n", i, 100 + i)).collect::<String>())).unwrap();
    let facts: Vec<_> = (0..n).map(|i| json!({"name": format!("limit {}", i), "type": "Nat", "places": [
        {"at": "k.py", "read": {"find": format!("^LIMIT_{} = (\\d+)", i), "as": "nat"}},
        {"at": "doc.md::Limits", "read": {"find": format!("\\| limit {} \\| (\\d+) \\|", i), "as": "nat"}}]})).collect();
    std::fs::write(dir.join("pw-facts.json"), serde_json::to_string(&facts).unwrap()).unwrap();
    repo
}

fn check(repo: &Path, lean: &str, more: &[&str]) -> (f64, i32, String) {
    let t = Instant::now();
    let r = Command::new(pwt::pw_binary()).args(["check", "--repo"]).arg(repo).args(["--unconfirmed", "warn", "--lean", lean]).args(more).output()
        .unwrap_or_else(|_| panic!("the pw executable is not there ({}): cargo build --release in rust/ (or point PW_BIN at it)", pwt::pw_binary().display()));
    (tenth(t.elapsed().as_secs_f64()), r.status.code().unwrap_or(-1), String::from_utf8_lossy(&r.stdout).into_owned())
}

fn last(s: &str, n: usize) -> String {
    pwt::tail(s, n)
}

fn main() {
    let args = Args::parse(USAGE, &["sizes", "lean", "out"], &["sizes"]);
    if !args.positional.is_empty() {
        Args::fail(USAGE, &format!("unrecognized arguments: {}", args.positional.join(" ")));
    }
    let sizes: Vec<usize> = match args.all("sizes") {
        Some(v) => v.iter().map(|s| s.parse().unwrap_or_else(|_| Args::fail(USAGE, &format!("argument --sizes: invalid int value: '{}'", s)))).collect(),
        None => vec![5, 20, 50],
    };
    let lean = args.get("lean").unwrap_or("always").to_string();
    if lean != "always" && lean != "needed" {
        Args::fail(USAGE, &format!("argument --lean: invalid choice: '{}' (choose from 'always', 'needed')", lean));
    }
    let mut rows = Vec::new();
    println!("{:>6}{:>9}{:>9}{:>9}{:>9}   seconds", "facts", "cold", "warm", "verify", "one");
    for n in sizes {
        let repo = make(n);
        let dir = repo.path();
        let (cold, code, out) = check(dir, &lean, &[]);
        assert!(code == 0 && out.matches("WARN current").count() == n, "{}", last(&out, 400));
        check(dir, &lean, &["--record"]);
        let (warm, code, _) = check(dir, &lean, &[]);
        let (verify, code2, out) = check(dir, &lean, &["--verify"]);
        let proofs = if lean == "always" { n } else { 0 };
        assert!(code == 0 && code2 == 0 && out.contains(&format!("{} recorded proof(s) verified again, 0 refused", proofs)), "{}", last(&out, 300));
        let text = std::fs::read_to_string(dir.join("k.py")).unwrap();
        std::fs::write(dir.join("k.py"), text.replace("LIMIT_0 = 100", "LIMIT_0 = 99")).unwrap();
        let (one, code, out) = check(dir, &lean, &[]);
        assert!(code == 1 && out.matches("FAIL violated").count() == 1, "{}", last(&out, 300));
        rows.push(json!({"facts": n, "lean": lean, "cold": cold, "warm": warm, "verify": verify, "one": one}));
        println!("{:>6}{:>9}{:>9}{:>9}{:>9}", n, py_float(cold), py_float(warm), py_float(verify), py_float(one));
    }
    if let Some(out) = args.get("out") {
        pwt::write_json(out, &json!(rows), 1);
    }
}
