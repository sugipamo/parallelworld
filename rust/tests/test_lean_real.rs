//! Runs the real Lean kernel. Each test returns early, with a note, when Lean is not installed
//! (no `lake` on PATH and no PW_LAKE). These tests are about what Lean is asked and what is done
//! with its answers: here every comparison is put to it (by default only what has to be worked
//! out is; test_plain.rs).
mod common;
use common::*;
use serde_json::{json, Map, Value};
use std::collections::BTreeSet;
use std::path::Path;
use std::sync::MutexGuard;

const COMM: &str = "∀ a b : Nat, a + b = b + a";
const SUPPOSED: &str = "(supposed)";

/// Lean's turn for this test; None (and a note) where Lean is not installed.
fn lean(test: &str) -> Option<MutexGuard<'static, ()>> {
    if no_lean(test) {
        return None;
    }
    Some(lean_turn())
}

/// A record whose every comparison is put to the Lean gate of this checkout.
fn kern(db: &str) -> Kernel {
    Kernel::gated(db).always()
}

fn p(texts: &[&str]) -> Vec<(String, String)> {
    props(texts)
}

fn ok(v: &Value) -> bool {
    truthy(&v["ok"])
}

fn names_of(v: &Value, key: &str) -> Vec<Value> {
    v.as_array().unwrap().iter().map(|x| getn(x, key)).collect()
}

#[test]
fn test_accepts_valid_proofs() {
    let Some(_turn) = lean("test_accepts_valid_proofs") else { return };
    let gate = Gate::new();
    let v = gate.check("holds", &p(&[COMM]), "intro a b\nexact Nat.add_comm a b");
    assert!(ok(&v) && v["axioms"] == json!([]), "{}", v);
    assert!(ok(&gate.check("not", &p(&["(1 : Nat) < 1"]), "decide")));
    assert!(ok(&gate.check("holds", &p(&[r#"(("a" : String) = ("a" : String)) ∧ (("a" : String) = ("a" : String))"#]), "decide")));
    assert!(ok(&gate.check("not", &p(&[r#"((["a", "b"] : List String) = (["a"] : List String))"#]), "decide")));
}

#[test]
fn test_classical_axioms_are_reported_and_allowed() {
    let Some(_turn) = lean("test_classical_axioms_are_reported_and_allowed") else { return };
    let v = Gate::new().check("holds", &p(&["∀ p : Prop, p ∨ ¬p"]), "intro p\nexact Classical.em p");
    assert!(ok(&v) && v["axioms"].as_array().unwrap().contains(&json!("Classical.choice")), "{}", v);
}

#[test]
fn test_rejects_wrong_and_incomplete_proofs() {
    let Some(_turn) = lean("test_rejects_wrong_and_incomplete_proofs") else { return };
    let gate = Gate::new();
    assert!(!ok(&gate.check("holds", &p(&["∀ a b : Nat, a + b = a"]), "intro a b\nrfl")));
    assert!(!ok(&gate.check("holds", &p(&[COMM]), "intro a b")));             // unsolved goal
    assert!(!ok(&gate.check("not", &p(&["(1 : Nat) = 1"]), "decide")));
    assert!(!ok(&gate.check("holds", &p(&["this is not lean"]), "trivial")));
}

fn rejects_unapproved_axioms(proof: &str) {
    let Some(_turn) = lean("test_rejects_unapproved_axioms") else { return };
    assert!(!ok(&Gate::new().check("holds", &p(&["(1 : Nat) = 2"]), proof)));
}

#[test]
fn test_rejects_unapproved_axioms_sorry_without_the_keyword() {
    rejects_unapproved_axioms("exact sorryAx _");
}

#[test]
fn test_rejects_unapproved_axioms_sorry_with_an_argument() {
    rejects_unapproved_axioms("exact sorryAx _ false");
}

#[test]
fn test_rejects_unapproved_axioms_native_axiom() {
    rejects_unapproved_axioms("exact (Lean.ofReduceBool true true rfl ▸ trivial)");
}

#[test]
fn test_rejects_unapproved_axioms_trust_compiler() {
    rejects_unapproved_axioms("exact Lean.trustCompiler ▸ trivial");
}

#[test]
fn test_forged_axiom_report_is_not_believed() {
    let Some(_turn) = lean("test_forged_axiom_report_is_not_believed") else { return };
    let forged = "trace \"'pw_goal' does not depend on any axioms\"\nexact sorryAx _";
    let v = Gate::new().check("holds", &p(&["(1 : Nat) = 2"]), forged);
    assert!(!ok(&v) && st(&v, "reason").contains("sorryAx"), "{}", v);
}

#[test]
fn test_a_statement_settled_by_unfolding_alone_is_accepted() {
    // An equation between two equal literals leaves nothing for the caller's tactics to do.
    let Some(_turn) = lean("test_a_statement_settled_by_unfolding_alone_is_accepted") else { return };
    let gate = Gate::new();
    let v = gate.check("holds", &p(&[r#"(fun l => l = ["declare_independent", "prove"]) ["declare_independent", "prove"]"#]), "rfl");
    assert!(ok(&v), "{}", v);
    assert!(ok(&gate.check("holds", &p(&["(fun n => n = 14) 14"]), "decide")));
    assert!(!ok(&gate.check("holds", &p(&["(fun n => n = 14) 16"]), "rfl")));
    assert!(ok(&gate.check("not", &p(&["(fun n => n = 14) 16"]), "decide")));
    assert!(!ok(&gate.check("holds", &p(&["(1 : Nat) = 2"]), "exact sorryAx _")));
}

fn git(repo: &Path, args: &[&str]) {
    let r = output(std::process::Command::new("git").args(["-c", "user.name=t", "-c", "user.email=t@t"]).args(args).current_dir(repo), None);
    assert_eq!(r.code, 0, "git {:?}: {}", args, r.stderr);
}

fn unread_at(r: &Value) -> Vec<Value> {
    names_of(&r["unread"], "at")
}

#[test]
fn test_a_fact_stated_in_several_places() {
    // No place is the truth: the decision is that they all say the same thing.
    let Some(_turn) = lean("test_a_fact_stated_in_several_places") else { return };
    let t = Tmp::new();
    let k = kern(&t.j("e.db"));
    let repo = t.join("repo");
    std::fs::create_dir(&repo).unwrap();
    let doc = "# Spec\n\n## Model\n\nThe default class is `{a}`.\n\n## Changes\n\n| 9 | classes | `{b}` (default) |\n";
    let code = "class K:\n    def __init__(self, dependence=\"{c}\"):\n        self.d = dependence\n";
    let doc_of = |a: &str, b: &str| doc.replace("{a}", a).replace("{b}", b);
    let write3 = |a: &str, b: &str, c: &str| {
        write(&repo.join("doc.md"), &doc_of(a, b));
        write(&repo.join("k.py"), &code.replace("{c}", c));
    };
    write3("pqd", "pqd", "pqd");
    git(&repo, &["init", "-q"]);
    git(&repo, &["add", "-A"]);
    git(&repo, &["commit", "-qm", "v1"]);
    let cwd = repo.display().to_string();
    let cwd = cwd.as_str();
    let places = json!(["doc.md::Model", "doc.md::Changes", {"at": "k.py::K.__init__", "reader": pat().find(r#"dependence="(\w+)""#).build()}]);
    let h = k.h("default dependence class", "String", places.clone());
    assert_eq!(k.h("default dependence class", "String", places), h);

    let r = k.first(cwd);
    assert!(r["state"] == "stale" && unread_at(&r) == [json!("doc.md::Model"), json!("doc.md::Changes")], "{}", r);
    let p0 = &r["places"][0];
    assert!(r["places"].as_array().unwrap().len() == 1 && p0["at"] == "k.py::K.__init__" && p0["reads as"] == "\"pqd\"" && p0["by"] == "reader"
            && p0["stands"] == false && p0["has"] == json!({"read the same blind": false}), "{}", r);
    kerr(k.read_place(&h, "doc.md::Model", Some("14"), cwd, None));                     // not a value of the fact's type
    kerr(k.read_place(&h, "doc.md::Elsewhere", Some("\"pqd\""), cwd, None));           // not one of its places
    kerr(k.read_place(&h, "doc.md::Model", Some("\"pqd\""), cwd, Some("The default is pqd.")));     // not what is written there
    let a = k.read_place(&h, "doc.md::Model", Some("\"pqd\""), cwd, Some("The default class is `pqd`.")).unwrap();
    let b = k.read_place(&h, "doc.md::Changes", Some("\"pqd\""), cwd, None).unwrap();
    let r = k.first(cwd);
    assert!(r["state"] == "current" && names_of(&r["places"], "stands") == [json!(false), json!(false), json!(false)], "{}", r);   // they agree; nothing stands yet
    k.sign_off(st(&a, "m"), "reviewer", true).unwrap();
    k.sign_off(st(&b, "m"), "reviewer", true).unwrap();
    assert!(k.first(cwd)["places"].as_array().unwrap().iter().filter(|p| p["by"] == "stated").all(|p| truthy(&p["stands"])));   // now on a person's word

    // an edit elsewhere in the quoted place leaves its reading alone; the unquoted one must be read again
    write(&repo.join("doc.md"), &doc_of("pqd", "pqd").replace("## Changes\n", "## Changes\n\nA note.\n").replace("The default class", "Some remarks first.\n\nThe default class"));
    git(&repo, &["commit", "-qam", "remarks"]);
    let r = k.first(cwd);
    assert!(r["state"] == "stale" && unread_at(&r) == [json!("doc.md::Changes")], "{}", r);
    let b = k.read_place(&h, "doc.md::Changes", Some("\"pqd\""), cwd, Some("| 9 | classes | `pqd` (default) |")).unwrap();
    k.sign_off(st(&b, "m"), "reviewer", true).unwrap();
    assert_eq!(k.first(cwd)["state"], "current");
    write3("pqd", "pqd", "pqd");
    git(&repo, &["commit", "-qam", "remarks removed"]);
    assert_eq!(k.first(cwd)["state"], "current");                                     // both quotes are still there

    // one place changes its mind
    write3("frechet", "pqd", "pqd");
    git(&repo, &["commit", "-qam", "the model section now says frechet"]);
    let r = k.first(cwd);
    assert!(r["state"] == "stale" && unread_at(&r) == [json!("doc.md::Model")], "{}", r);
    k.read_place(&h, "doc.md::Model", Some("\"frechet\""), cwd, None).unwrap();
    let r = k.first(cwd);
    assert_eq!(r["state"], "violated", "{}", r);
    let reads: Map<String, Value> = r["places"].as_array().unwrap().iter().map(|p| (st(p, "at").to_string(), p["reads as"].clone())).collect();
    assert_eq!(Value::Object(reads), json!({"doc.md::Model": "\"frechet\"", "doc.md::Changes": "\"pqd\"", "k.py::K.__init__": "\"pqd\""}));

    // everything follows: the fact changed, and no decision had to be rewritten
    write3("frechet", "frechet", "frechet");
    git(&repo, &["commit", "-qam", "the rest follows"]);
    let r = k.first(cwd);
    assert!(r["state"] == "stale" && unread_at(&r) == [json!("doc.md::Changes")], "{}", r);     // the code was read mechanically
    k.read_place(&h, "doc.md::Changes", Some("\"frechet\""), cwd, None).unwrap();
    assert!(["current", "re-established"].contains(&st(&k.first(cwd), "state")));

    // the list of facts lives in a file; what is no longer declared no longer stands
    write(&repo.join("pw-facts.json"), &dumps(&json!([{"name": "default name", "type": "String", "places": [
        {"at": "k.py", "read": {"find": "dependence=\"(\\w+)\""}}]}])));
    k.sync_facts(&repo.join("pw-facts.json").display().to_string()).unwrap();
    let rep = k.decisions(cwd);
    assert!(rep.len() == 1 && rep[0]["fact"] == "default name" && rep[0]["state"] == "current" && rep[0]["places"][0]["reads as"] == "\"frechet\"");
    write(&repo.join("pw-facts.json"), &dumps(&json!([{"name": "x", "type": "Nat", "places": [{"at": "k.py", "reader": "str(len(data))"}]}])));
    kerr(k.sync_facts(&repo.join("pw-facts.json").display().to_string()));           // no expressions in a list of facts
}

#[test]
fn test_a_list_is_read_off_the_whole_place() {
    // One quoted row cannot stand for a list: if the table changes, it has to be read again.
    let Some(_turn) = lean("test_a_list_is_read_off_the_whole_place") else { return };
    let t = Tmp::new();
    let k = kern(&t.j("e.db"));
    t.write("doc.md", "## Tools\n\n| `a` | first |\n| `b` | second |\n");
    let cwd = t.s();
    let h = k.h("tool names", "List String", json!(["doc.md::Tools"]));
    k.read_place(&h, "doc.md::Tools", Some(r#"["a", "b"]"#), &cwd, Some("| `a` | first |")).unwrap();
    assert_eq!(k.first(&cwd)["state"], "current");
    t.write("doc.md", "## Tools\n\n| `a` | first |\n| `b` | second |\n| `c` | third |\n");
    let r = k.first(&cwd);
    assert!(r["state"] == "stale" && r["unread"][0]["why"] == "it changed since it was read", "{}", r);
}

#[test]
fn test_the_record_is_text_in_the_repository_and_is_not_believed_where_it_can_be_checked() {
    let Some(_turn) = lean("test_the_record_is_text_in_the_repository_and_is_not_believed_where_it_can_be_checked") else { return };
    let t = Tmp::new();
    let log = t.join("pw-log.jsonl");
    let logs = log.display().to_string();
    t.write("k.py", "LIMIT = 14\n");
    t.write("doc.md", "## Limits\n\nAt most 14 atoms.\n");
    let cwd = t.s();
    let places = json!(["doc.md::Limits", {"at": "k.py::LIMIT", "reader": pat().find(r"= (\d+)").kind("nat").build()}]);
    let k = kern(&logs).by("agent");
    let h = k.h("limit", "Nat", places);
    k.read_place(&h, "doc.md::Limits", Some("14"), &cwd, Some("At most 14 atoms.")).unwrap();
    assert!(k.first(&cwd)["state"] == "current" && k.verify().unwrap() == json!([]));
    let text = read(&log);
    let lines: Vec<String> = text.lines().map(String::from).collect();
    assert!(lines.iter().all(|l| { let e: Value = serde_json::from_str(l).unwrap(); e["actor"] == "agent" && e.get("ts").is_some() }));

    // someone else, somewhere else, with only the files and the record: the same answer
    let other = kern(&logs).by("ci");
    assert_eq!(other.first(&cwd)["state"], "current");
    assert_eq!(read(&log).lines().map(String::from).collect::<Vec<_>>(), lines);       // ...and checking adds nothing to the record

    // two branches appended; merged by keeping both, some lines twice
    let mut twice = lines.clone();
    twice.extend(lines[lines.len() - 2..].iter().cloned());
    write(&log, &format!("{}\n", twice.join("\n")));
    assert_eq!(kern(&logs).first(&cwd)["state"], "current");

    // a line claiming the reader read something else is ignored: the reader is run again
    let mut forged: Value = serde_json::from_str(lines.iter().find(|l| l.contains("\"binding\": {") && l.contains("\"type\": \"reading\"")).unwrap()).unwrap();
    forged["obj"] = json!({"id": "O:forged", "type": "Nat", "text": "15"});
    forged["m"] = json!("M:forged");
    write(&log, &format!("{}\n{}\n", lines.join("\n"), dumps(&forged)));
    let r = kern(&logs).first(&cwd);
    assert!(r["state"] == "current" && names_of(&r["places"], "reads as") == [json!("14"), json!("14")], "{}", r);

    // a line claiming a proof Lean never accepted is found out
    let state = k.state().unwrap();
    let agreed = state["facts"][&h]["agreed"].as_array().unwrap();
    let f = agreed.last().unwrap()[1].clone();
    let fake = json!({"ts": 0, "actor": "x", "type": "proof", "relation": "not", "args": [f], "proof": "decide", "proof_sha": "x", "axioms": [], "gamma": "x"});
    write(&log, &format!("{}\n{}\n", lines.join("\n"), dumps(&fake)));
    assert_eq!(kern(&logs).first(&cwd)["state"], "contested");                        // not silently one or the other
    let refused = kern(&logs).verify().unwrap();
    assert_eq!(names_of(&refused, "relation"), [json!("not")], "{}", refused);

    write(&log, &format!("{}\nnot json\n", lines.join("\n")));
    kerr(kern(&logs).state());
}

#[test]
fn test_a_fact_keeps_its_readings_when_its_declaration_changes() {
    // How a place is read, or which places are listed, can change without the fact becoming another one.
    let Some(_turn) = lean("test_a_fact_keeps_its_readings_when_its_declaration_changes") else { return };
    let t = Tmp::new();
    let k = kern(&t.j("e.jsonl"));
    t.write("doc.md", "## Limits\n\nAt most 14 atoms.\n");
    t.write("k.py", "LIMIT = 14\n");
    t.write("c.txt", "limit: 14\n");
    let cwd = t.s();
    let h = k.h("limit", "Nat", json!(["doc.md::Limits", {"at": "k.py::LIMIT", "reader": pat().find(r"LIMIT = (\d+)").kind("nat").build()}]));
    let m = st(&k.read_place(&h, "doc.md::Limits", Some("14"), &cwd, Some("At most 14 atoms.")).unwrap(), "m").to_string();
    k.sign_off(&m, "reviewer", true).unwrap();
    let again = k.h("limit", "Nat", json!(["doc.md::Limits", {"at": "k.py::LIMIT", "reader": pat().find(r"= (\d+)").kind("nat").build()},
                                           {"at": "c.txt", "reader": pat().find(r"limit: (\d+)").kind("nat").build()}]));
    assert_eq!(again, h);
    t.write("pw-rules.json", &dumps(&json!({"a blind reader counts if measured": {},
                                            "a reading stands if any of": [["computed"], ["confirmed by a person"]]})));
    let r = k.decisions(&cwd);
    assert!(r.len() == 1 && ["current", "re-established"].contains(&st(&r[0], "state")) && r[0]["places"].as_array().unwrap().len() == 3, "{:?}", r);
    assert!(place_at(&r[0], "doc.md::Limits")["m"] == json!(m) && r[0]["places"].as_array().unwrap().iter().all(|p| truthy(&p["stands"])));
}

/// Write what pw calibrate would: for each model, how many of 27 planted changes it read (and, of
/// 27 decoys, how many it declined). With keep, the runs are added to those there.
fn measure(cwd: &str, keep: bool, under: Option<&str>, readers: &[(&str, u64)]) {
    let path = Path::new(cwd).join("pw-calibration.json");
    let mut runs: Vec<Value> = if keep && path.exists() { serde_json::from_str::<Value>(&read(&path)).unwrap().as_array().unwrap().clone() } else { vec![] };
    let under = under.map(String::from).unwrap_or_else(instructions);
    for (m, k) in readers {
        runs.push(json!({"model": m, "instructions": under, "planted": {"n": 27, "read": k, "stuck": 27 - k}, "decoys": {"n": 27, "accepted": 27 - k}}));
    }
    write(&path, &dumps(&json!(runs)));
}

#[test]
fn test_a_reading_stands_by_the_rules_not_by_a_number() {
    let Some(_turn) = lean("test_a_reading_stands_by_the_rules_not_by_a_number") else { return };
    let t = Tmp::new();
    let log = t.j("pw-log.jsonl");
    t.write("doc.md", "## Limits\n\nAt most 14 atoms.\n");
    t.write("notes.md", "## Size\n\nComponents have up to 14 atoms.\n");
    t.write("k.py", "LIMIT = 14\n");
    let cwd = t.s();
    let cwd = cwd.as_str();
    let (a, b) = (kern(&log).by("reader-a"), kern(&log).by("reader-b"));
    let place = |h: &str, at: &str| -> Value {
        a.decisions(cwd).into_iter().filter(|d| d["h"] == json!(h)).flat_map(|d| d["places"].as_array().unwrap().clone()).find(|p| p["at"] == json!(at)).unwrap()
    };
    let quote = Some("At most 14 atoms.");

    // a place the kernel computes says the same
    let h = a.h("limit", "Nat", json!(["doc.md::Limits", {"at": "k.py::LIMIT", "reader": pat().find(r"= (\d+)").kind("nat").build()}]));
    a.read_place(&h, "doc.md::Limits", Some("14"), cwd, quote).unwrap();
    let p = place(&h, "k.py::LIMIT");
    assert!(!truthy(&p["stands"]) && p["has"] == json!({"read the same blind": false}));             // computed, but is it about this at all?
    let p = place(&h, "doc.md::Limits");
    assert!(!truthy(&p["stands"]) && truthy(&p["has"]["words occur in the place"]) && truthy(&p["has"]["agrees with a computed place"]) && !truthy(&p["has"]["blind"]));
    a.read_blind(&h, "doc.md::Limits", "14", cwd, quote, "opus").unwrap();
    let p = place(&h, "doc.md::Limits");
    assert!(!truthy(&p["stands"]) && p["unmeasured readers"] == json!(["opus"]));                    // blind, but nobody measured this reader here
    measure(cwd, false, None, &[("opus", 20)]);
    assert!(!truthy(&place(&h, "doc.md::Limits")["stands"]));                                        // measured, and not good enough
    measure(cwd, false, None, &[("opus", 27)]);
    let p = place(&h, "doc.md::Limits");
    assert!(truthy(&p["stands"]) && p["why"] == "blind + words occur in the place + agrees with a computed place");

    // a computed place stands once a reader shown only that place reads off it what the pattern computes
    let code = Some("LIMIT = 14");
    a.decline(&h, "k.py::LIMIT", "this is a line count, not a number of atoms", cwd, true, Some("opus")).unwrap();
    let p = place(&h, "k.py::LIMIT");
    assert!(!truthy(&p["stands"]) && st(&p["declined"][0], "why").starts_with("this is a line count") && p["declined"][0]["model"] == "opus");
    a.read_blind(&h, "k.py::LIMIT", "15", cwd, Some("LIMIT = 14"), "opus").unwrap();
    let p = place(&h, "k.py::LIMIT");
    assert!(!truthy(&p["stands"]) && p["read blind as"] == json!(["15"]) && p["reads as"] == "14");    // the reader and the pattern differ
    b.read_blind(&h, "k.py::LIMIT", "14", cwd, code, "haiku").unwrap();
    assert!(!truthy(&place(&h, "k.py::LIMIT")["stands"]) && place(&h, "k.py::LIMIT")["unmeasured readers"] == json!(["haiku"]));
    b.read_blind(&h, "k.py::LIMIT", "14", cwd, code, "opus").unwrap();
    assert_eq!(place(&h, "k.py::LIMIT")["why"], "computed + read the same blind");
    t.write("k.py", "LIMIT = 14 + 0\n");
    let p = place(&h, "k.py::LIMIT");                                                                // the pattern was checked once; edits around it
    assert!(truthy(&p["stands"]) && p["declined"] == json!([]) && p["read blind as"] == json!([]));    // do not call for a reader again
    t.write("k.py", "LIMIT = 14\n");
    let runs: Value = serde_json::from_str(&t.read("pw-calibration.json")).unwrap();
    let runs: Vec<Value> = runs.as_array().unwrap().iter().map(|r| without(r, "decoys")).collect();
    t.write("pw-calibration.json", &dumps(&json!(runs)));
    assert!(!truthy(&place(&h, "k.py::LIMIT")["stands"]));                                          // never tried on places about something else
    measure(cwd, false, None, &[("opus", 27)]);
    assert!(truthy(&place(&h, "k.py::LIMIT")["stands"]));

    // measuring again until a run comes out well does not help: the runs are added up
    measure(cwd, false, None, &[("opus", 20)]);
    measure(cwd, true, None, &[("opus", 27)]);
    assert!(!truthy(&place(&h, "k.py::LIMIT")["stands"]));                                          // 47 of 54 is still not enough
    measure(cwd, true, None, &[("opus", 27)]);
    measure(cwd, true, None, &[("opus", 27)]);
    measure(cwd, true, None, &[("opus", 27)]);
    assert!(truthy(&place(&h, "k.py::LIMIT")["stands"]));                                           // 128 of 135: only more trials outweigh it
    // and what was measured under other instructions says nothing about the readers as they are instructed now
    measure(cwd, false, Some("another text"), &[("opus", 27)]);
    assert!(!truthy(&place(&h, "k.py::LIMIT")["stands"]));
    measure(cwd, false, None, &[("opus", 27)]);

    // no computed place: one model is not enough, two are
    let g = a.h("size", "Nat", json!(["notes.md::Size"]));
    let size = Some("Components have up to 14 atoms.");
    a.read_blind(&g, "notes.md::Size", "14", cwd, size, "opus").unwrap();
    assert!(!truthy(&place(&g, "notes.md::Size")["stands"]));
    b.read_blind(&g, "notes.md::Size", "14", cwd, size, "opus").unwrap();
    assert!(!truthy(&place(&g, "notes.md::Size")["stands"]));                                       // a second reader of the same model
    b.read_blind(&g, "notes.md::Size", "14", cwd, size, "sonnet").unwrap();
    assert!(!truthy(&place(&g, "notes.md::Size")["stands"]));                                       // the second model is not measured
    measure(cwd, false, None, &[("opus", 27), ("sonnet", 27)]);
    assert_eq!(place(&g, "notes.md::Size")["why"], "blind + words occur in the place + read the same by a second model");

    // a person's word is a rule too; and the project can decide otherwise
    let u = a.h("unit", "String", json!(["doc.md::Limits"]));
    let m = st(&a.read_blind(&u, "doc.md::Limits", "\"原子\"", cwd, quote, "opus").unwrap(), "m").to_string();   // a translation: not in the words
    assert!(!truthy(&place(&u, "doc.md::Limits")["stands"]));
    a.sign_off(&m, "reviewer", true).unwrap();
    assert_eq!(place(&u, "doc.md::Limits")["why"], "confirmed by a person");
    t.write("pw-rules.json", &dumps(&json!({"a blind reader counts if measured": {"read at least": 0.85, "stuck at most": 0.15},
                                            "a reading stands if any of": [["computed"]]})));
    assert!(!truthy(&place(&u, "doc.md::Limits")["stands"]) && !truthy(&place(&h, "doc.md::Limits")["stands"]));
    t.write("pw-rules.json", &dumps(&json!({"a blind reader counts if measured": {}, "a reading stands if any of": [["looks right"]]})));
    kerr(a.recheck(cwd));
}

#[test]
fn test_readers_who_disagree_stop_the_fact() {
    let Some(_turn) = lean("test_readers_who_disagree_stop_the_fact") else { return };
    let t = Tmp::new();
    let log = t.j("pw-log.jsonl");
    t.write("notes.md", "## Size\n\nComponents have up to 14 atoms, sixteen in tests.\n");
    let cwd = t.s();
    let (a, b) = (kern(&log).by("reader-a"), kern(&log).by("reader-b"));
    let g = a.h("size", "Nat", json!(["notes.md::Size"]));
    a.read_blind(&g, "notes.md::Size", "14", &cwd, None, "opus").unwrap();
    let wrong = st(&b.read_blind(&g, "notes.md::Size", "16", &cwd, None, "sonnet").unwrap(), "m").to_string();
    let d = a.first(&cwd);
    let why = st(&d["unread"][0], "why");
    assert!(d["state"] == "disputed" && why.contains("reader-a") && why.contains("reader-b"), "{}", d);
    a.sign_off(&wrong, "reviewer", false).unwrap();                                    // a person settles it
    assert_eq!(a.first(&cwd)["state"], "current");
}

#[test]
fn test_a_reading_answers_the_question_as_it_was_asked() {
    // When a fact's description changes, what was read before answered another question.
    let Some(_turn) = lean("test_a_reading_answers_the_question_as_it_was_asked") else { return };
    let t = Tmp::new();
    let log = t.j("pw-log.jsonl");
    t.write("doc.md", "## Versions\n\nWe use Lean v4.9.0.\n");
    t.write("pin.txt", "lean4:v4.9.0\n");
    let cwd = t.s();
    let cwd = cwd.as_str();
    measure(cwd, false, None, &[("opus", 27)]);
    let a = kern(&log).by("reader-a");
    let places = json!(["doc.md::Versions", {"at": "pin.txt", "reader": pat().find(r":v([0-9.]+)").build()}]);
    let declare = |gloss: &str| st(&a.claim_with("Lean version", "String", places.clone(), json!({"gloss": gloss})).unwrap(), "h").to_string();
    let fact = || a.first(cwd);
    let h = declare("the Lean version");
    let lines = a.events().len();
    assert!(declare("the Lean version") == h && a.events().len() == lines);              // declaring it again records nothing
    assert!(truthy(&a.recheck(cwd).unwrap()) && a.events().len() == lines + 1);          // (the computed reading, once)
    a.recheck(cwd).unwrap();
    assert_eq!(a.events().len(), lines + 1);                                             // checking again records nothing either

    let quote = Some("We use Lean v4.9.0.");
    a.read_blind(&h, "doc.md::Versions", "\"v4.9.0\"", cwd, quote, "opus").unwrap();    // with the v: the description did not say
    a.decline(&h, "pin.txt", "a toolchain line, not a version", cwd, true, Some("opus")).unwrap();
    let r = fact();
    assert!(r["state"] == "violated" && st(&r["places"][1]["declined"][0], "why").starts_with("a toolchain line"));

    assert_eq!(declare("the Lean version, as a bare number without a leading v"), h);   // the same fact, asked more precisely
    let r = fact();
    assert!(r["state"] == "stale" && st(&r["unread"][0], "why").contains("description changed"), "{}", r);   // the old answer is to another question
    assert_eq!(r["places"][0]["declined"], json!([]));                                   // and so is the old refusal
    let m = st(&a.read_blind(&h, "doc.md::Versions", "\"4.9.0\"", cwd, quote, "opus").unwrap(), "m").to_string();
    a.read_blind(&h, "pin.txt", "\"4.9.0\"", cwd, Some("lean4:v4.9.0"), "opus").unwrap();
    let r = fact();
    assert!(["current", "re-established"].contains(&st(&r, "state")) && r["places"].as_array().unwrap().iter().all(|p| truthy(&p["stands"])), "{}", r);

    // a person's confirmation is an answer to the question as it was then, too
    t.write("pw-rules.json", &dumps(&json!({"a blind reader counts if measured": {},
                                            "a reading stands if any of": [["computed"], ["confirmed by a person"]]})));
    assert!(!truthy(&fact()["places"][0]["stands"]));
    a.sign_off(&m, "reviewer", true).unwrap();
    assert_eq!(fact()["places"][0]["why"], "confirmed by a person");
    declare("the version of Lean, as a bare number without a leading v");
    a.read_place(&h, "doc.md::Versions", Some("\"4.9.0\""), cwd, quote).unwrap();      // the same value, read again: the same reading
    assert!(!truthy(&fact()["places"][0]["stands"]));                                   // but nobody confirmed it for this question
    a.sign_off(&m, "reviewer", true).unwrap();
    assert!(truthy(&fact()["places"][0]["stands"]));

    // a record written before descriptions were tracked: the description in force then is the one that counts
    let old = t.join("old.jsonl");
    let mut text = String::new();
    for line in read(Path::new(&log)).lines() {
        let mut e: Value = serde_json::from_str(line).unwrap();
        e.as_object_mut().unwrap().shift_remove("asked");
        if let Some(Value::Object(f)) = e.get_mut("fact") {
            f.shift_remove("asked");
        }
        text += &format!("{}\n", dumps_raw(&e));
    }
    write(&old, &text);
    let b = kern(&old.display().to_string()).by("reader-b");
    assert_eq!(names_of(&b.first(cwd)["places"], "stands"), [json!(true), json!(true)]);
}

#[test]
fn test_a_place_that_writes_the_value_another_way_is_still_read_by_a_declaration() {
    // A list scoped inside a place and rewritten into the other places' spelling; and a reading
    // made before these keys existed is the same reading.
    let Some(_turn) = lean("test_a_place_that_writes_the_value_another_way_is_still_read_by_a_declaration") else { return };
    let t = Tmp::new();
    t.write("pyproject.toml", "classifiers = [\"Python :: 3.10\", \"Python :: 3.11\"]\n");
    t.write("tox.ini", "[tox]\nenvlist = lint,py{310,311}\n\n[testenv:lint]\ncommands = check --target=312\n");
    let cwd = t.s();
    assert_eq!(pat().find("(a)").build(), json!({"language": "pattern", "as": "string", "find": "(a)"}));     // nothing new unless used
    kerr(kern(&t.j("x.jsonl")).claim("versions", "List String", json!([                                       // one place, one way of reading it
        {"at": "tox.ini", "reader": pat().find_all(r"py(\d+)").build()}, {"at": "tox.ini", "reader": pat().find_all(r"target=(\d+)").build()}])));
    t.write("pw-facts.json", &dumps(&json!([{"name": "versions", "type": "List String", "places": [
        {"at": "pyproject.toml", "read": {"find_all": "Python :: ([0-9.]+)", "sort": true}},
        {"at": "tox.ini", "read": {"within": "^envlist = .*py\\{([^}]+)\\}", "find_all": "(\\d+)", "rewrite": ["(\\d)(\\d+)", "\\1.\\2"], "sort": true}}]}])));
    let k = kern(&t.j("pw-log.jsonl"));
    k.sync_facts(&t.j("pw-facts.json")).unwrap();
    let r = k.first(&cwd);
    assert!(r["state"] == "current" && names_of(&r["places"], "reads as") == [json!(r#"["3.10", "3.11"]"#), json!(r#"["3.10", "3.11"]"#)], "{}", r);
    t.write("tox.ini", "[tox]\nenvlist = lint,py{310,311,312}\n\n[testenv:lint]\ncommands = check --target=312\n");
    assert_eq!(k.first(&cwd)["state"], "violated");                              // tox now tries a version the metadata does not list
    t.write("tox.ini", "[tox]\nenvs = lint\n");
    let r = k.first(&cwd);
    assert!(r["state"] == "stale" && st(&r["unread"][0], "why").contains("`within` matches 0 times"), "{}", r);   // the part it was confined to is gone: said, not guessed
}

#[test]
fn test_a_small_place_is_shown_with_what_surrounds_it() {
    let Some(_turn) = lean("test_a_small_place_is_shown_with_what_surrounds_it") else { return };
    let t = Tmp::new();
    t.write("rules.json", r#"{"note": "readers", "bar": {"read at least": 0.85, "stuck at most": 0.15}, "rows": [["a"]]}"#);
    t.write("app.py", "# how many atoms a component may have\nLIMIT = 14\n\ndef f():\n    return LIMIT\n");
    t.write("doc.md", &format!("# Doc\n\n## Limits\n\n{}\n", "A long section. ".repeat(30)));
    let cwd = t.s();
    let around = context("rules.json::bar.read at least", &cwd).unwrap();
    assert!(around.contains("\"read at least\": 0.85") && around.contains("\"stuck at most\": 0.15") && !around.contains("note"));   // the enclosing object
    let limit = context("app.py::LIMIT", &cwd).unwrap();
    assert!(limit.contains("how many atoms") && limit.contains("def f"));                                                        // the lines around it
    assert!(context("doc.md::Limits", &cwd).is_none() && context("app.py", &cwd).is_none());                                    // big enough, or whole
    assert!(context("missing.json::a", &cwd).is_none());
}

#[test]
fn test_changing_a_pattern_keeps_what_a_reader_confirmed_on_the_same_content() {
    // A reader read the value off the place; another pattern that computes that value from the same
    // content is confirmed by the same reading, at the first check and not only at the second.
    let Some(_turn) = lean("test_changing_a_pattern_keeps_what_a_reader_confirmed_on_the_same_content") else { return };
    let t = Tmp::new();
    t.write("pin.toml", "name = \"x\"\nversion = \"0.1.0\"\n");
    let cwd = t.s();
    measure(&cwd, false, None, &[("opus", 27)]);
    let a = kern(&t.j("pw-log.jsonl")).by("reader-a");
    let declare = |rx: &str| a.h("version", "String", json!([{"at": "pin.toml", "reader": pat().find(rx).build()}]));
    let h = declare(r#"version = "([^"]+)""#);
    a.read_blind(&h, "pin.toml", "\"0.1.0\"", &cwd, Some("version = \"0.1.0\""), "opus").unwrap();
    assert!(truthy(&a.first(&cwd)["places"][0]["stands"]));
    assert_eq!(declare(r#"^version = "([0-9.]+)""#), h);
    assert!(truthy(&a.first(&cwd)["places"][0]["stands"]));
}

#[test]
fn test_a_place_may_state_only_some_entries_of_a_list() {
    // An example uses some of the keys there are. It need not list all of them; what it lists has to exist.
    let Some(_turn) = lean("test_a_place_may_state_only_some_entries_of_a_list") else { return };
    let t = Tmp::new();
    t.write("config.py", "KEYS = [\"args\", \"command\", \"env_vars\", \"name\"]\n");
    t.write("doc.md", "## Format\n\nKeys: `args`, `command`, `env_vars`, `name`.\n\n## Example\n\nA task sets `name` and `command`.\n");
    t.write("example.toml", "name = \"a\"\ncommand = \"b\"\nargs = []\n");
    let cwd = t.s();
    let cwd = cwd.as_str();
    measure(cwd, false, None, &[("opus", 27)]);
    let a = kern(&t.j("pw-log.jsonl")).by("reader-a");
    let toml = json!({"at": "example.toml", "reader": pat().find_all(r"^(\w+) = ").sort().build(), "some": true});
    kerr(a.claim("keys", "List String", json!([{"at": "doc.md::Example", "some": true}, toml])));      // nothing states the whole of it
    kerr(a.claim("limit", "Nat", json!(["doc.md::Format", {"at": "doc.md::Example", "some": true}])));  // a number is not stated in part
    t.write("pw-facts.json", &dumps(&json!([{"name": "keys", "type": "List String", "gloss": "the keys of a task, sorted", "places": [
        {"at": "config.py::KEYS", "read": {"find_all": "\"(\\w+)\"", "sort": true}}, "doc.md::Format",
        {"at": "doc.md::Example", "some": true}, {"at": "example.toml", "some": true, "read": {"find_all": "^(\\w+) = ", "sort": true}}]}])));
    let hs = a.sync_facts(&t.j("pw-facts.json")).unwrap();
    assert_eq!(hs.as_array().unwrap().len(), 1);
    let h = st(&json!({"h": hs[0]}), "h").to_string();
    let fact = || a.first(cwd);
    let place = |at: &str| place_at(&fact(), at);
    let r = fact();
    let unread: Vec<(Value, Value)> = r["unread"].as_array().unwrap().iter().map(|u| (u["at"].clone(), u.get("some").cloned().unwrap_or(json!(false)))).collect();
    assert!(r["state"] == "stale" && unread == [(json!("doc.md::Format"), json!(false)), (json!("doc.md::Example"), json!(true))]);
    assert!(st(&r["unread"][1], "question").contains("only expected to mention some") && !st(&r["unread"][0], "question").contains("only expected"));

    let whole = r#"["args", "command", "env_vars", "name"]"#;
    a.read_blind(&h, "doc.md::Format", whole, cwd, Some("Keys: `args`, `command`, `env_vars`, `name`."), "opus").unwrap();
    a.read_blind(&h, "doc.md::Example", r#"["command", "name"]"#, cwd, Some("A task sets `name` and `command`."), "opus").unwrap();
    let r = fact();
    assert_eq!(r["state"], "current", "{}", r);                                       // two of four, three of four: nothing that does not exist
    assert_eq!(names_of(&r["places"], "contained"), [Value::Null, Value::Null, json!(true), json!(true)]);
    assert_eq!(place("doc.md::Format")["why"], "blind + words occur in the place + agrees with a computed place");
    let p = place("doc.md::Example");
    assert!(p["why"] == "blind + words occur in the place + contained in a computed place" && p["has"].get("agrees with a computed place").is_none());
    assert!(!truthy(&place("example.toml")["stands"]));                               // a pattern on an example is checked by a reader like any other
    a.read_blind(&h, "example.toml", r#"["args", "command", "name"]"#, cwd, Some("name = \"a\""), "opus").unwrap();
    assert_eq!(place("example.toml")["why"], "computed + read the same blind");

    // an example that uses a key the code does not know
    t.write("example.toml", "name = \"a\"\ncommand = \"b\"\nenvironment = {}\n");
    let r = fact();
    assert!(r["state"] == "violated" && place("example.toml")["not in the whole"] == json!(["environment"]), "{}", r);
    t.write("example.toml", "name = \"a\"\ncommand = \"b\"\nargs = []\n");
    t.write("doc.md", "## Format\n\nKeys: `args`, `command`, `env_vars`, `name`.\n\n## Example\n\nA task sets `name` and `cmd`.\n");
    assert_eq!(fact()["state"], "stale");                                             // the example changed: read it again
    a.read_blind(&h, "doc.md::Example", r#"["cmd", "name"]"#, cwd, Some("A task sets `name` and `cmd`."), "opus").unwrap();
    let r = fact();
    let p = place("doc.md::Example");
    assert!(r["state"] == "violated" && p["not in the whole"] == json!(["cmd"]) && !truthy(&p["stands"]) && p["has"]["contained in a computed place"] == false);

    // what was read as the whole list is not an answer to "which of them does this mention", nor the other way round
    let mut declared: Value = serde_json::from_str(&t.read("pw-facts.json")).unwrap();
    declared[0]["places"][1] = json!({"at": "doc.md::Format", "some": true});
    t.write("pw-facts.json", &dumps(&declared));
    a.sync_facts(&t.j("pw-facts.json")).unwrap();
    let r = fact();
    assert!(r["state"] == "stale" && r["unread"][0]["at"] == "doc.md::Format" && st(&r["unread"][0], "why").contains("another question"), "{}", r);
}

#[test]
fn test_what_a_person_laid_down_is_an_axiom_and_conflicting_axioms_are_set_aside() {
    // An instruction cannot be shown wrong by the files: the places are held against it. Two that
    // cannot both hold are both set aside, and only that fact waits for a person.
    let Some(_turn) = lean("test_what_a_person_laid_down_is_an_axiom_and_conflicting_axioms_are_set_aside") else { return };
    let t = Tmp::new();
    t.write("a.py", "MODE = \"fast\"\nLIMIT = 14\n");
    t.write("b.toml", "mode = \"fast\"\n");
    t.write("c.md", "## Example\n\nUse `safe` and `fast`.\n");
    let cwd = t.s();
    let declare = |said: &[Value], extra: &[Value]| -> Result<Map<String, Value>, PwErr> {
        let mut mode = json!({"name": "mode", "type": "String", "gloss": "the default mode", "places": [
            {"at": "a.py", "read": {"find": "MODE = \"(\\w+)\""}}, {"at": "b.toml", "read": {"find": "mode = \"(\\w+)\""}}]});
        if !said.is_empty() {
            mode["instructions"] = json!(said);
        }
        let mut facts = vec![mode, json!({"name": "limit", "type": "Nat", "places": [{"at": "a.py", "read": {"find": "LIMIT = (\\d+)", "as": "nat"}}]})];
        facts.extend(extra.iter().cloned());
        t.write("pw-facts.json", &dumps(&json!(facts)));
        let k = kern(&t.j("pw-log.jsonl"));
        k.sync_facts(&t.j("pw-facts.json"))?;
        Ok(k.recheck(&cwd)?["decisions"].as_array().unwrap().iter().map(|d| (st(d, "fact").to_string(), d.clone())).collect())
    };
    let d = |said: &[Value]| declare(said, &[]).unwrap();
    let alice = json!({"is": "fast", "by": "alice", "said": "keep the default on fast", "on": "2026-03-01"});
    let (bob, carol) = (json!({"is": "safe", "by": "bob"}), json!({"is": "fast", "by": "carol"}));
    let against = |r: &Value| names_of(&r["places"], "against");

    assert!(d(&[])["mode"].get("instructions").is_none());                               // nobody said anything: the places only have to agree
    let r = d(&[alice.clone()])["mode"].clone();
    assert!(r["state"] == "current" && r["instructions"] == json!([{"is": "\"fast\"", "by": "alice", "said": "keep the default on fast", "on": "2026-03-01"}]));

    // the places agree with each other, and both are against what was laid down
    let r = d(&[bob.clone()])["mode"].clone();
    assert!(r["state"] == "violated" && against(&r) == [json!(["bob"]), json!(["bob"])], "{}", r);
    // the places differ: without an instruction nobody can say which is wrong; with one, the kernel can
    t.write("b.toml", "mode = \"safe\"\n");
    assert!(against(&d(&[])["mode"]) == [Value::Null, Value::Null] && d(&[])["mode"]["state"] == "violated");
    let r = d(&[alice.clone(), carol.clone()])["mode"].clone();                           // two people, one value
    assert!(r["state"] == "violated" && against(&r) == [Value::Null, json!(["alice", "carol"])], "{}", r);
    t.write("b.toml", "mode = \"fast\"\n");

    // two instructions that cannot both hold: both are set aside, whichever came first, however many agree
    let r = d(&[alice.clone(), bob.clone()]);
    assert!(r["mode"]["state"] == "conflict" && r["mode"]["without the instructions set aside"] == "current", "{}", r["mode"]);
    assert_eq!(names_of(&r["mode"]["instructions"], "set aside"), [json!(["bob"]), json!(["alice"])]);
    assert!(r["mode"]["places"].as_array().unwrap().iter().all(|p| p.get("against").is_none()));     // nothing is concluded from either
    assert_eq!(r["limit"]["state"], "current");                                          // and nothing else is touched
    let r = d(&[alice.clone(), carol.clone(), bob.clone()])["mode"].clone();
    let aside: Vec<Vec<String>> = r["instructions"].as_array().unwrap().iter().map(|i| { let mut v = i.get("set aside").map(strs).unwrap_or_default(); v.sort(); v }).collect();
    assert!(r["state"] == "conflict" && aside == [vec!["bob"], vec!["bob"], vec!["alice", "carol"]]);
    assert_eq!(d(&[alice.clone(), carol.clone()])["mode"]["state"], "current");          // bob's is withdrawn: the rest holds again

    // a place that states only some entries is held against an instruction the same way
    let part = json!({"name": "modes", "type": "List String", "places": [{"at": "c.md::Example", "some": true, "read": {"find_all": "`(\\w+)`", "sort": true}},
                                                                        {"at": "a.py", "read": {"find_all": "MODE = \"(\\w+)\""}}],
                      "instructions": [{"is": ["fast"], "by": "alice"}]});
    let r = declare(&[], &[part]).unwrap()["modes"].clone();
    assert!(r["state"] == "violated" && r["places"][0]["not in the whole"] == json!(["safe"]) && r["places"][0]["against"] == json!(["alice"]), "{}", r);

    // an instruction has an author and a value of the fact's type; the old anonymous "value" is not read
    for bad in [json!({"is": "fast"}), json!({"is": 14, "by": "alice"}), json!({"by": "alice"})] {
        kerr(declare(&[bad], &[]).map(Value::Object));
    }
    kerr(declare(&[alice.clone(), alice.clone()], &[]).map(Value::Object));
    t.write("pw-facts.json", &dumps(&json!([{"name": "mode", "type": "String", "places": ["a.py"], "value": "\"fast\""}])));
    kerr(kern(&t.j("pw-log.jsonl")).sync_facts(&t.j("pw-facts.json")));
}

/// pw propagate on `cwd`, whose pw-facts.json is `facts`; with `told`, its agents are the stand-in
/// (rust/examples/fake_claude.rs), told what to answer. The plan it makes (as JSON), or what it prints.
fn propagate(cwd: &str, facts: &Value, suppose: &[(&str, Value)], told: Option<Value>, apply: bool, json_out: bool) -> Res {
    let on_file: Value = serde_json::from_str(&read(&Path::new(cwd).join("pw-facts.json"))).unwrap();
    assert_eq!(&on_file, facts);
    let mut args: Vec<String> = vec!["propagate".into(), "--repo".into(), cwd.into()];
    if json_out { args.push("--json".into()); }
    if apply { args.push("--apply".into()); }
    for (name, value) in suppose {
        args.push("--suppose".into());
        args.push(format!("{}={}", name, value.as_str().map(String::from).unwrap_or_else(|| dumps(value))));
    }
    let mut e: Env = vec![];
    if let Some(told) = told {
        let spec = Path::new(cwd).join("..").join("told.json");
        write(&spec, &dumps(&with(&json!({"result": plain_result()}), told)));
        e = env(&[("PW_CLAUDE", &fake_claude()), ("FAKE_PLAN", &spec.display().to_string())]);
        args.push("--agent".into());
    }
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let r = pw_run(&args, &e, None);
    if r.code == 2 {
        let msg = r.stderr.trim();
        return Err(PwErr { kind: "KernelError".into(), msg: msg.strip_prefix("pw: ").unwrap_or(msg).to_string() });
    }
    Ok(if json_out { serde_json::from_str(&r.stdout).unwrap_or_else(|_| panic!("{}{}", r.stdout, r.stderr)) } else { json!(r.stdout) })
}

fn plan(cwd: &str, facts: &Value) -> Value {
    propagate(cwd, facts, &[], None, false, true).unwrap()
}

fn pairs(v: &Value, a: &str, b: &str) -> Vec<(Value, Value)> {
    v.as_array().unwrap().iter().map(|x| (x[a].clone(), x[b].clone())).collect()
}

/// The new text of each file a plan writes.
fn new_texts(got: &Value) -> Map<String, Value> {
    got["files"].as_object().unwrap().iter().map(|(k, v)| (k.clone(), v[1].clone())).collect()
}

#[test]
fn test_what_was_laid_down_is_written_into_the_places_and_read_back() {
    // The check in reverse: a place read by a simple pattern gets the instructed value written
    // into it, confirmed by reading it back. A value can also be supposed, to see what would follow.
    let Some(_turn) = lean("test_what_was_laid_down_is_written_into_the_places_and_read_back") else { return };
    let t = Tmp::new();
    t.write("app.py", "def run(mode=\"fast\", limit=0.9):\n    return mode\n\nMODES = [\"fast\", \"safe\"]\n");
    t.write("conf.toml", "[a]\nmode = \"x\"\n\n[b]\nmode = \"fast\"\n");
    t.write("doc.md", "## Mode\n\nThe default mode is `fast`.\n");
    let cwd = t.s();
    let cwd = cwd.as_str();
    let facts = |said: &[Value]| -> Vec<Value> {
        vec![json!({"name": "mode", "type": "String", "gloss": "the default mode", "instructions": said, "places": [
                 {"at": "app.py::run", "read": {"find": "mode=\"(\\w+)\""}},
                 {"at": "conf.toml", "read": {"within": "\\[b\\]\\n([^\\[]*)", "find": "mode = \"(\\w+)\""}},
                 "doc.md::Mode"]}),
             json!({"name": "limit", "type": "Nat", "places": [{"at": "app.py::run", "read": {"find": "limit=([0-9.]+)", "as": "permille"}}]}),
             json!({"name": "modes", "type": "List String", "places": [{"at": "app.py::MODES", "read": {"find_all": "\"(\\w+)\"", "sort": true}}]})]
    };
    let declare = |said: &[Value]| -> (Value, Kernel) {
        let fs: Vec<Value> = facts(said).into_iter().map(|f| if truthy(&getn(&f, "instructions")) { f } else { without(&f, "instructions") }).collect();
        let fs = json!(fs);
        t.write("pw-facts.json", &dumps(&fs));
        let k = kern(&t.j("pw-log.jsonl"));
        k.sync_facts(&t.j("pw-facts.json")).unwrap();
        (fs, k)
    };
    let (fs, k) = declare(&[json!({"is": "fast", "by": "alice"})]);
    let h = k.fact_named("mode");
    k.read_place(&h, "doc.md::Mode", Some("\"fast\""), cwd, Some("The default mode is `fast`.")).unwrap();
    let got = plan(cwd, &fs);
    assert!(got["files"] == json!({}) && !truthy(&got["written"]) && !truthy(&got["by hand"]));          // every place already says it

    // alice changes her mind: the instruction is edited, and the places follow
    let (fs, k) = declare(&[json!({"is": "safe", "by": "alice"})]);
    let got = plan(cwd, &fs);
    assert_eq!(pairs(&got["written"], "at", "to"), [(json!("app.py::run"), json!("\"safe\"")), (json!("conf.toml"), json!("\"safe\""))]);
    let by_hand: Vec<(Value, bool)> = got["by hand"].as_array().unwrap().iter().map(|b| (b["at"].clone(), st(b, "why").contains("reader"))).collect();
    assert_eq!(by_hand, [(json!("doc.md::Mode"), true)]);                                                  // prose is not written by a pattern
    let mut files: Vec<String> = got["files"].as_object().unwrap().keys().cloned().collect();
    files.sort();
    assert_eq!(files, ["app.py", "conf.toml"]);
    assert_eq!(got["files"]["app.py"][1], "def run(mode=\"safe\", limit=0.9):\n    return mode\n\nMODES = [\"fast\", \"safe\"]\n");   // that piece and nothing else
    assert_eq!(got["files"]["conf.toml"][1], "[a]\nmode = \"x\"\n\n[b]\nmode = \"safe\"\n");                                     // the one inside [b]
    let shown = propagate(cwd, &fs, &[], None, false, false).unwrap();
    let shown = shown.as_str().unwrap();
    assert!(shown.contains("-def run(mode=\"fast\"") && shown.contains("+def run(mode=\"safe\"") && shown.contains("nothing was written"));
    assert!(t.read("app.py").starts_with("def run(mode=\"fast\""));                                     // looking writes nothing
    for (path, new) in new_texts(&got) {
        t.write(&path, new.as_str().unwrap());
    }
    let r = k.decisions(cwd).into_iter().find(|d| d["fact"] == "mode").unwrap();
    assert_eq!(names_of(&r["places"], "against"), [Value::Null, Value::Null, json!(["alice"])]);       // only the prose is left

    // a hypothesis: nobody laid it down, nothing is added to the declaration, but what would follow is shown
    let (fs, _) = declare(&[json!({"is": "safe", "by": "alice"})]);
    let got = propagate(cwd, &fs, &[("limit", json!(850)), ("modes", json!(["fast"]))], None, false, true).unwrap();
    let app = got["files"]["app.py"][1].as_str().unwrap();
    assert!(app.starts_with("def run(mode=\"safe\", limit=0.85):") && got["written"][0]["by"] == json!([SUPPOSED]));
    assert_eq!(names_of(&got["by hand"], "fact"), [json!("mode")]);                                     // (prose; the list is written back:)
    assert!(app.contains("MODES = [\"fast\"]"));
    assert_eq!(serde_json::from_str::<Value>(&t.read("pw-facts.json")).unwrap(), fs);
    // supposing something against what a person laid down is refused, and nothing is written for that fact
    let got = propagate(cwd, &fs, &[("mode", json!("turbo"))], None, false, true).unwrap();
    let by: BTreeSet<String> = got["refused"][0]["instructions"].as_array().unwrap().iter().map(|i| st(i, "by").to_string()).collect();
    assert!(got["files"] == json!({}) && truthy(&got["refused"][0]["supposed"]) && by == BTreeSet::from(["alice".to_string(), SUPPOSED.to_string()]));
    kerr(propagate(cwd, &fs, &[("no such fact", json!(1))], None, false, true));
    // what the pattern cannot confirm is not written: "so safe" is not a word the pattern reads
    let (plain, _) = declare(&[]);
    let got = propagate(cwd, &plain, &[("mode", json!("so safe"))], None, false, true).unwrap();
    assert!(got["files"] == json!({}) && got["by hand"].as_array().unwrap().iter().filter(|b| b["at"] != "doc.md::Mode").all(|b| st(b, "why").contains("can no longer be read")));
}

#[test]
fn test_a_definition_takes_its_value_from_other_facts() {
    // A count, a first entry: nothing new is claimed, only what follows from facts already declared.
    let Some(_turn) = lean("test_a_definition_takes_its_value_from_other_facts") else { return };
    let t = Tmp::new();
    t.write("app.py", "MODES = [\"fast\", \"safe\"]\nVERSIONS = [\"3.10\", \"3.11\"]\n");
    t.write("doc.md", "## Modes\n\nThere are 2 modes.\n");
    t.write("pyproject.toml", "requires-python = \">=3.10\"\nversions = [\"3.10\", \"3.11\"]\n");
    let cwd = t.s();
    let cwd = cwd.as_str();
    let modes = json!({"name": "modes", "type": "List String", "places": [{"at": "app.py::MODES", "read": {"find_all": "\"(\\w+)\"", "sort": true}}]});
    let versions = json!({"name": "versions", "type": "List String", "places": [
        {"at": "app.py::VERSIONS", "read": {"find_all": "\"([0-9.]+)\"", "sort": true}},
        {"at": "pyproject.toml", "read": {"within": "versions = \\[([^\\]]*)\\]", "find_all": "\"([0-9.]+)\"", "sort": true}}]});
    let count = json!({"name": "number of modes", "type": "Nat", "defined": {"from": ["modes"], "as": "fun ms => ms.length"},
                       "places": [{"at": "doc.md::Modes", "read": {"find": "There are (\\d+) modes", "as": "nat"}}]});
    let oldest = json!({"name": "oldest version", "type": "String", "defined": {"from": ["versions"], "as": "fun vs => vs.headD \"\""},
                        "places": [{"at": "pyproject.toml", "read": {"find": "requires-python = \">=([0-9.]+)\""}}]});
    let check = |facts: &[&Value]| -> Result<Map<String, Value>, PwErr> {
        t.write("pw-facts.json", &dumps(&json!(facts)));
        let k = kern(&t.j("pw-log.jsonl"));
        k.sync_facts(&t.j("pw-facts.json"))?;
        Ok(k.recheck(cwd)?["decisions"].as_array().unwrap().iter().map(|d| (st(d, "fact").to_string(), d.clone())).collect())
    };
    let four = [&count, &modes, &versions, &oldest];
    let r = check(&four).unwrap();                                                   // (declared before the facts it is defined from: no matter)
    assert!(["modes", "number of modes", "versions", "oldest version"].iter().all(|n| r[*n]["state"] == "current"), "{:?}", r);

    // a mode is added in the code: the list is still one place agreeing with itself, but the count in the document is now wrong
    t.write("app.py", "MODES = [\"fast\", \"safe\", \"turbo\"]\nVERSIONS = [\"3.10\", \"3.11\"]\n");
    let r = check(&four).unwrap();
    let d = &r["number of modes"];
    assert!(r["modes"]["state"] == "re-established" && d["state"] == "violated" && d["gives"] == "3", "{}", d);
    assert!(truthy(&d["places"][0]["differs from the definition"]) && d["places"][0].get("against").is_none());
    let all4 = json!([count, modes, versions, oldest]);
    let got = plan(cwd, &all4);                                                        // and written back, it reads 3
    assert!(got["files"]["doc.md"][1] == "## Modes\n\nThere are 3 modes.\n" && got["written"][0]["by"] == json!(["the definition from modes"]));
    t.write("doc.md", got["files"]["doc.md"][1].as_str().unwrap());
    assert!(["current", "re-established"].contains(&st(&check(&four).unwrap()["number of modes"], "state")));

    // the facts a definition is built on disagree: there is nothing to hold its places against
    t.write("pyproject.toml", "requires-python = \">=3.10\"\nversions = [\"3.9\", \"3.10\", \"3.11\"]\n");
    let r = check(&four).unwrap();
    assert!(r["versions"]["state"] == "violated" && r["oldest version"]["state"] == "waits" && r["oldest version"]["waits for"] == json!(["versions is violated"]));
    // a person settles it; the definition follows what was laid down, and names the place that now differs
    let laid = with(&versions, json!({"instructions": [{"is": ["3.9", "3.10", "3.11"], "by": "alice"}]}));
    let r = check(&[&count, &modes, &laid, &oldest]).unwrap();
    let d = &r["oldest version"];
    assert!(r["versions"]["state"] == "violated" && d["state"] == "violated" && d["gives"] == "\"3.9\"" && truthy(&d["places"][0]["differs from the definition"]), "{}", d);
    // supposing a value for a fact shows what follows for the facts defined from it
    t.write("pyproject.toml", "requires-python = \">=3.10\"\nversions = [\"3.10\", \"3.11\"]\n");
    check(&four).unwrap();
    let got = propagate(cwd, &all4, &[("versions", json!(["3.11", "3.12"]))], None, false, true).unwrap();
    assert!(pairs(&got["written"], "at", "to").contains(&(json!("pyproject.toml"), json!("\"3.11\""))));
    assert!(got["files"]["pyproject.toml"][1].as_str().unwrap().contains("requires-python = \">=3.11\""));

    // a definition of a definition; and what is not a definition
    let twice = json!({"name": "twice the modes", "type": "Nat", "defined": {"from": ["number of modes"], "as": "fun n => 2 * n"},
                       "places": [{"at": "doc.md::Modes", "read": {"find": "There are (\\d+) modes", "as": "nat"}}]});
    let r = check(&[&count, &modes, &twice]).unwrap();
    assert!(r["twice the modes"]["state"] == "violated" && r["twice the modes"]["gives"] == "6");
    for bad in [with(&count, json!({"defined": {"from": ["nothing"], "as": "fun ms => ms.length"}})),         // from a fact that is not declared
                with(&count, json!({"defined": {"from": ["modes"], "as": "fun ms => ms"}})),                   // not a Nat
                with(&count, json!({"defined": {"from": ["number of modes"], "as": "fun n => n"}})),           // from itself
                with(&count, json!({"instructions": [{"is": 2, "by": "alice"}]})),                             // a definition takes no instruction
                with(&count, json!({"defined": {"from": ["twice the modes"], "as": "fun n => n"}}))] {         // in a circle
        kerr(check(&[&bad, &modes, &twice]).map(Value::Object));
    }
}

#[test]
fn test_an_agent_may_propose_the_new_text_of_a_place_and_it_is_read_back() {
    // Where nothing can write mechanically (a list written as YAML items, prose), an agent's proposed text is taken only if
    // it is an edit, leaves every other declared place as it reads, and reads back as the value.
    let Some(_turn) = lean("test_an_agent_may_propose_the_new_text_of_a_place_and_it_is_read_back") else { return };
    let t = Tmp::new();
    let code = "modes:\n  - fast\n  - safe\ndefault: fast\n";
    t.write("app.yaml", code);
    t.write("doc.md", "## Modes\n\nThe modes are `fast` and `safe`. The default is `fast`.\n");
    let cwd = t.s();
    let cwd = cwd.as_str();
    let facts = json!([{"name": "modes", "type": "List String", "gloss": "the modes, sorted", "instructions": [{"is": ["fast", "safe", "turbo"], "by": "alice"}],
                        "places": [{"at": "app.yaml", "read": {"find_all": "- (\\w+)", "sort": true}}, "doc.md::Modes"]},
                       {"name": "default", "type": "String", "places": [{"at": "app.yaml", "read": {"find": "default: (\\w+)"}}]}]);
    t.write("pw-facts.json", &dumps(&facts));
    let k = kern(&t.j("pw-log.jsonl"));
    k.sync_facts(&t.j("pw-facts.json")).unwrap();
    let h = k.fact_named("modes");
    k.read_place(&h, "doc.md::Modes", Some(r#"["fast", "safe"]"#), cwd, Some("The modes are `fast` and `safe`. The default is `fast`.")).unwrap();
    let got = plan(cwd, &facts);
    assert!(names_of(&got["by hand"], "at") == [json!("app.yaml"), json!("doc.md::Modes")] && got["files"] == json!({}));     // without an agent: left by hand

    let new_doc = "## Modes\n\nThe modes are `fast`, `safe` and `turbo`. The default is `fast`.\n";
    let log = t.parent().join("prompts.jsonl");
    let told = |edit: Value, read: &str| -> Value {
        write(&log, "");
        json!({"edit": edit, "log": log.display().to_string(),
               "read": {"doc.md::Modes": {"object": read, "quote": "The modes are `fast`, `safe` and `turbo`. The default is `fast`."}}})
    };
    let all = r#"["fast", "safe", "turbo"]"#;
    let good = json!({"app.yaml": "modes:\n  - fast\n  - safe\n  - turbo\ndefault: fast\n", "doc.md::Modes": new_doc});

    let got = propagate(cwd, &facts, &[], Some(told(good.clone(), all)), false, true).unwrap();
    assert_eq!(pairs(&got["written"], "at", "how"), [(json!("app.yaml"), json!("changed by an agent; read back with its pattern")),
                                                     (json!("doc.md::Modes"), json!("changed by an agent; read back by a blind reader"))]);
    assert!(got["files"]["app.yaml"][1] == good["app.yaml"] && got["files"]["doc.md"][1] == new_doc && !truthy(&got["by hand"]));
    assert!(got["readings"].as_array().unwrap().len() == 1 && t.read("app.yaml") == code);                 // nothing written by looking
    let s = sessions(&log);
    assert_eq!(s.iter().map(|x| x["env"].get("PW_TOOLS").cloned().unwrap_or(json!("read"))).collect::<Vec<_>>(), [json!("edit"), json!("read")]);
    assert!(st(&s[0], "prompt").contains("The modes are `fast` and `safe`.") && !st(&s[1], "prompt").contains("alice"));
    let reader_prompt = st(&s[1], "prompt");
    assert!(reader_prompt.contains(new_doc.split('\n').nth(2).unwrap()) && !reader_prompt.split("=== h:").next().unwrap().contains("turbo"));   // the reader is shown the proposed text, not what to expect

    // written, with the reader's reading taken over: the places now say what was laid down
    propagate(cwd, &facts, &[], Some(told(good.clone(), all)), true, true).unwrap();
    assert!(t.read("app.yaml") == good["app.yaml"] && t.read("doc.md") == new_doc);
    let r = k.decisions(cwd).into_iter().find(|d| d["fact"] == "modes").unwrap();
    assert!(["current", "re-established"].contains(&st(&r, "state")) && r["places"].as_array().unwrap().iter().all(|p| p.get("against").is_none()), "{}", r);
    t.write("app.yaml", code);
    t.write("doc.md", "## Modes\n\nThe modes are `fast` and `safe`. The default is `fast`.\n");

    let why = |answers: Value, read: &str| -> (Map<String, Value>, Value) {
        let got = propagate(cwd, &facts, &[], Some(told(answers, read)), false, true).unwrap();
        (got["by hand"].as_array().unwrap().iter().map(|b| (st(b, "at").to_string(), b["why"].clone())).collect(), got)
    };
    let app = |answers: Value| why(answers, all).0["app.yaml"].as_str().unwrap().to_string();
    // the edit does not give the value when read back
    assert!(app(with(&good, json!({"app.yaml": "modes:\n  - fast\n  - turbo\ndefault: fast\n"}))).contains("reads as"));
    // the edit would change what another declared place reads as
    assert!(app(with(&good, json!({"app.yaml": "modes:\n  - fast\n  - safe\n  - turbo\ndefault: turbo\n"}))).contains("would read as"));
    // a rewrite, not an edit
    assert!(app(with(&good, json!({"app.yaml": format!("{}{}", "# modes\n".repeat(60), good["app.yaml"].as_str().unwrap())}))).contains("rewrote"));
    // no answer; the passage returned as it was; and an agent that says it cannot
    assert!(app(json!({"doc.md::Modes": new_doc})).contains("no answer"));
    assert!(app(with(&good, json!({"app.yaml": code}))).contains("unchanged"));
    assert!(app(with(&good, json!({"app.yaml": {"cannot": "no room"}}))).contains("cannot be done: no room"));
    // the blind reader does not read the value off the proposed prose: the prose is not taken
    let (left, got) = why(good.clone(), r#"["fast", "safe"]"#);
    assert!(left["doc.md::Modes"].as_str().unwrap().contains("a blind reader shown it reads") && got["files"].get("doc.md").is_none() && got["files"].get("app.yaml").is_some());
}

fn always() -> CheckOpts {
    CheckOpts { unconfirmed: "warn", lean: "always", ..Default::default() }
}

#[test]
fn test_checking_does_not_write_to_the_record() {
    // pw check works on a copy of the record: trying something out leaves nothing in a committed file.
    let Some(_turn) = lean("test_checking_does_not_write_to_the_record") else { return };
    let t = Tmp::new();
    let (repo, record) = (t.s(), t.j("pw-log.jsonl"));
    t.write("k.py", "LIMIT = 14\n");
    t.write("doc.md", "## Limits\n\nAt most 14 atoms.\n");
    t.write("pw-facts.json", &dumps(&json!([{"name": "limit", "type": "Nat", "places": [
        {"at": "k.py", "read": {"find": r"= (\d+)", "as": "nat"}},
        {"at": "doc.md::Limits", "read": {"find": r"most (\d+)", "as": "nat"}}]}])));

    let (failed, out) = check_run(&repo, &record, always()).unwrap();
    assert!(!failed);                                                   // (no blind reader has seen the patterns: a warning here)
    assert!(out.contains("WARN current"));
    assert!(!Path::new(&record).exists());                              // not even created

    t.write("k.py", "LIMIT = 15\n");                                    // changed on purpose, to see the check fail
    let (failed, out) = check_run(&repo, &record, always()).unwrap();
    assert!(failed);
    assert!(out.contains("FAIL violated") && !Path::new(&record).exists());

    assert!(check_run(&repo, &record, CheckOpts { keep: true, ..always() }).unwrap().0);       // asked to record: it does
    let kept = read(Path::new(&record));
    let types: BTreeSet<String> = kept.lines().map(|l| st(&serde_json::from_str::<Value>(l).unwrap(), "type").to_string()).collect();
    assert_eq!(types, BTreeSet::from(["claim", "reading", "agree", "proof"].map(String::from)));
    assert!(kept.lines().all(|l| serde_json::from_str::<Value>(l).unwrap()["actor"] == "check"));

    t.write("k.py", "LIMIT = 16\n");
    let (failed, out) = check_run(&repo, &record, CheckOpts { verify: true, ..always() }).unwrap();
    assert!(failed);
    assert_eq!(read(Path::new(&record)), kept);                         // an existing record is read, and left as it was
    assert!(out.contains("1 recorded proof(s) verified again, 0 refused"), "{}", out);     // the record's proof, not the one this check just made

    // a proof written into the record by hand is still found out, by a check that records nothing
    let f = kept.lines().map(|l| serde_json::from_str::<Value>(l).unwrap()).find(|e| e["type"] == "agree").unwrap()["f"].clone();
    let fake = json!({"ts": 0, "actor": "x", "type": "proof", "relation": "holds", "args": [f], "proof": "decide", "proof_sha": "x", "axioms": [], "gamma": "x"});
    append(Path::new(&record), &format!("{}\n", dumps(&fake)));
    let forged = read(Path::new(&record));
    let (failed, out) = check_run(&repo, &record, CheckOpts { verify: true, ..always() }).unwrap();
    assert!(failed);
    assert!(out.contains("1 recorded proof(s) verified again, 1 refused") && read(Path::new(&record)) == forged, "{}", out);
}

fn listdir(dir: &Path) -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().file_name().to_string_lossy().into_owned()).collect();
    names.sort();
    names
}

#[test]
fn test_lean_is_not_run_where_the_tool_is_kept() {
    // The Lean project may be a shared checkout or a read-only install: the gate builds and checks elsewhere.
    let Some(_turn) = lean("test_lean_is_not_run_where_the_tool_is_kept") else { return };
    let t = Tmp::new();
    let (project, work) = (t.join("lean"), t.join("work"));
    std::fs::create_dir(&project).unwrap();
    let ours = Path::new(&lean_dir()).to_path_buf();
    let names: Vec<String> = ["lean-toolchain", "Gamma.lean", "lakefile.toml", "lake-manifest.json"].iter().filter(|n| ours.join(n).exists()).map(|n| n.to_string()).collect();
    for n in &names {
        std::fs::copy(ours.join(n), project.join(n)).unwrap();
    }
    let mut gate = Gate::at(&project.display().to_string());
    gate.env = env(&[("PW_LEAN_WORK", &work.display().to_string())]);
    assert!(ok(&gate.check("holds", &p(&["(1 : Nat) = 1"]), "rfl")));
    assert!(!ok(&gate.check("holds", &p(&["(1 : Nat) = 2"]), "rfl")));
    assert!(ok(&gate.typecheck(&[("Nat".into(), "14".into())])) && gate.evaluate("Nat", "[1, 2, 3].length") == "3");
    let mut sorted = names.clone();
    sorted.sort();
    assert_eq!(listdir(&project), sorted);                              // nothing was written next to the project
    let homes = listdir(&work);
    assert_eq!(homes.len(), 1);
    let mut built = names.clone();
    built.push(".lake".into());
    built.sort();
    assert_eq!(listdir(&work.join(&homes[0])), built);                  // built there; what each check wrote is gone

    let gamma = read(&project.join("Gamma.lean"));
    write(&project.join("Gamma.lean"), &format!("{}\ndef pwTestExtra : Nat := 7\n", gamma));
    assert_eq!(gate.evaluate("Nat", "pwTestExtra"), "7");               // other premises: another directory, not the old build
    assert_eq!(listdir(&work).len(), 2);

    std::fs::remove_file(project.join("lakefile.toml")).unwrap();
    let v = gate.check("holds", &p(&["(1 : Nat) = 1"]), "rfl");
    assert!(!ok(&v) && st(&v, "reason").contains("is not the Lean project"), "{}", v);
}

#[test]
fn test_a_reading_counts_by_the_reader_that_made_it() {
    // A reader is a model with its instructions. When the instructions change, what was read
    // under the earlier ones still rests on the reader that read it, as measured then; only what
    // is read from now on needs the new reader measured.
    let Some(_turn) = lean("test_a_reading_counts_by_the_reader_that_made_it") else { return };
    let t = Tmp::new();
    t.write("k.py", "LIMIT = 14\nSIZE = 3\n");
    t.write("doc.md", "## Limits\n\nAt most 14 atoms.\n\n## Size\n\nThree, that is 3, parts.\n");
    let cwd = t.s();
    let cwd = cwd.as_str();
    let mut k = kern(&t.j("pw-log.jsonl")).by("reader-1");
    let limit = k.h("limit", "Nat", json!(["doc.md::Limits", {"at": "k.py", "reader": pat().find(r"LIMIT = (\d+)").kind("nat").build()}]));
    let size = k.h("size", "Nat", json!(["doc.md::Size", {"at": "k.py", "reader": pat().find(r"SIZE = (\d+)").kind("nat").build()}]));
    let stated = |k: &Kernel, h: &str| -> Value {
        k.decisions(cwd).into_iter().filter(|d| d["h"] == json!(h)).flat_map(|d| d["places"].as_array().unwrap().clone()).find(|p| p["by"] == "stated").unwrap()
    };
    let stands = |k: &Kernel, h: &str| truthy(&stated(k, h)["stands"]);

    k.instructions = "first".into();
    k.read_blind(&limit, "doc.md::Limits", "14", cwd, Some("At most 14 atoms."), "opus").unwrap();
    assert!(!stands(&k, &limit));                                       // nobody measured yet
    measure(cwd, false, Some("first"), &[("opus", 27)]);
    assert!(stands(&k, &limit));

    k.instructions = "second".into();                                   // the instructions are reworded
    assert!(stands(&k, &limit));                                        // ...what was read before stays as it was
    let mut other = kern(&k.db).by("reader-2");
    other.instructions = "second".into();
    other.read_blind(&size, "doc.md::Size", "3", cwd, Some("Three, that is 3, parts."), "opus").unwrap();
    assert!(!stands(&k, &size));                                        // ...what is read now is by a reader not yet measured
    assert_eq!(stated(&k, &size)["unmeasured readers"], json!(["opus"]));
    measure(cwd, true, Some("second"), &[("opus", 27)]);
    assert!(stands(&k, &size) && stands(&k, &limit));

    measure(cwd, false, Some("second"), &[("opus", 27)]);               // the earlier measurement is taken out of the file
    assert!(stands(&k, &size) && !stands(&k, &limit));                  // ...and the earlier reading has nothing to rest on
}

#[test]
fn test_a_way_of_reading_new_to_the_record_is_pointed_out() {
    // A check does not write. A computed place whose way of reading is not in the record stands
    // for the text as it is, and would stop standing at the next edit: the check says so, and
    // recording once (no reader is called) keeps it.
    let Some(_turn) = lean("test_a_way_of_reading_new_to_the_record_is_pointed_out") else { return };
    let t = Tmp::new();
    let (repo, record) = (t.s(), t.j("pw-log.jsonl"));
    t.write("k.py", "LIMIT = 14\n");
    t.write("doc.md", "## Limits\n\nAt most 14 atoms.\n");
    measure(&repo, false, None, &[("opus", 27)]);
    let declare = |find: &str| t.write("pw-facts.json", &dumps(&json!([{"name": "limit", "type": "Nat", "places": [
        "doc.md::Limits", {"at": "k.py", "read": {"find": find, "as": "nat"}}]}])));
    declare(r"= (\d+)");
    let k = kern(&record).by("reader");
    k.sync_facts(&t.j("pw-facts.json")).unwrap();
    let h = k.first_fact();
    k.read_blind(&h, "doc.md::Limits", "14", &repo, Some("At most 14 atoms."), "opus").unwrap();
    k.read_blind(&h, "k.py", "14", &repo, Some("LIMIT = 14"), "opus").unwrap();       // a blind reader has looked at what the pattern reads
    k.recheck(&repo).unwrap();
    let (failed, out) = check_run(&repo, &record, CheckOpts::default()).unwrap();
    assert!(!failed && !out.contains("note:"));

    declare(r"LIMIT = (\d+)");                                          // the pattern is rewritten; it reads the same value
    let (failed, out) = check_run(&repo, &record, CheckOpts::default()).unwrap();
    assert!(!failed);
    assert!(out.contains("note: the way k.py is read is not in the record yet"));
    let kept = read(Path::new(&record));
    t.write("k.py", "# the limit\nLIMIT = 14\n");                       // an edit that leaves the value alone
    assert!(check_run(&repo, &record, CheckOpts::default()).unwrap().0);        // ...and the place no longer stands

    t.write("k.py", "LIMIT = 14\n");
    assert_eq!(read(Path::new(&record)), kept);
    let (failed, out) = check_run(&repo, &record, CheckOpts { keep: true, ..Default::default() }).unwrap();     // recorded once, as the note says
    assert!(!failed && !out.contains("note:"));
    t.write("k.py", "# the limit\nLIMIT = 14\n");
    assert!(!check_run(&repo, &record, CheckOpts::default()).unwrap().0);       // ...the same edit now leaves it standing
}

#[test]
fn test_proofs_checked_together_are_each_checked() {
    // Many proofs in one module: the same verdicts as one by one, and one bad proof among
    // them does not pass, nor does it take the others down with it.
    let Some(_turn) = lean("test_proofs_checked_together_are_each_checked") else { return };
    let gate = Gate::new();
    let good = vec![("holds", p(&["(14 : Nat) = 14"]), "rfl"), ("not", p(&[r#"("a" : String) = "b""#]), "decide"),
                    ("holds", p(&["∀ p : Prop, p ∨ ¬p"]), "intro p\nexact Classical.em p"), ("holds", p(&[r#"(["a", "b"] : List String) = ["a", "b"]"#]), "decide")];
    let got = gate.check_many(&good);
    let one_by_one: Vec<Value> = good.iter().map(|(r, items, pr)| gate.check(r, items, pr)).collect();
    assert!(got.iter().map(ok).collect::<Vec<_>>() == [true; 4] && got == one_by_one);
    assert!(truthy(&got[2]["axioms"]) && got[0]["axioms"] == json!([]));             // each with its own axioms
    let mut bad = good[..2].to_vec();
    bad.push(("holds", p(&["(1 : Nat) = 2"]), "rfl"));
    bad.push(("holds", p(&["(1 : Nat) = 2"]), "exact sorryAx _"));
    bad.extend(good[2..].iter().cloned());
    let got = gate.check_many(&bad);
    assert_eq!(got.iter().map(ok).collect::<Vec<_>>(), [true, true, false, false, true, true]);
    let forged = vec![good[0].clone(), ("holds", p(&["(1 : Nat) = 2"]), "trace \"'PW1.pw_goal' does not depend on any axioms\"\nexact sorryAx _"), good[1].clone()];
    assert_eq!(gate.check_many(&forged).iter().map(ok).collect::<Vec<_>>(), [true, false, true]);
    assert!(gate.check_many(&[]).is_empty() && ok(&gate.check_many(&good[..1])[0]));
    // a proof that passes alone only by what another one leaves behind does not pass: nothing is left behind
    let leak = vec![("holds", p(&["True"]), "have h : (1 : Nat) = 1 := rfl\ntrivial"), ("holds", p(&["(1 : Nat) = 2"]), "exact h")];
    assert_eq!(gate.check_many(&leak).iter().map(ok).collect::<Vec<_>>(), [true, false]);
}

#[test]
fn test_a_value_read_by_its_structure_is_written_back_as_the_file_writes_it() {
    // A key of a TOML, JSON or YAML file, a Python literal: the value is replaced where it stands,
    // with the file's own spelling and nothing else, and read back (#22).
    let Some(_turn) = lean("test_a_value_read_by_its_structure_is_written_back_as_the_file_writes_it") else { return };
    let t = Tmp::new();
    let cwd = t.s();
    let cwd = cwd.as_str();
    let cargo = "[package]\nname = \"app\"   # the crate\nversion = \"9.9.9\"\n\n[dependencies]\nfoo = { version = \"9.9.9\" }\n";
    t.write("Cargo.toml", cargo);
    t.write("package.json", "{\n  \"name\": \"app\",\n  \"version\": \"0.1.0\",\n  \"other\": \"0.1.0\"\n}\n");
    t.write("conf.yaml", "app:\n  version: 0.1.0   # kept in step\n  workers: 4\n");
    t.write("app.py", "VERSION = \"0.1.0\"\nWORKERS = 4\n");
    t.write("doc.md", "## Version\n\nThis is version 0.1.0.\n");
    let mut facts = json!([{"name": "version", "type": "String", "instructions": [{"is": "0.2.0", "by": "alice"}], "places": [
                               {"at": "Cargo.toml", "read": {"data": "package.version"}},
                               {"at": "package.json", "read": {"data": "version"}},
                               {"at": "conf.yaml", "read": {"data": "app.version"}},
                               {"at": "app.py::VERSION", "read": {"python": "value"}},
                               "doc.md::Version"]},
                           {"name": "workers", "type": "Nat", "instructions": [{"is": 8, "by": "alice"}], "places": [
                               {"at": "conf.yaml", "read": {"data": "app.workers", "as": "nat"}}, {"at": "app.py::WORKERS", "read": {"python": "value", "as": "nat"}},
                               {"at": "app.py", "read": {"find": r"WORKERS = (\d+)", "as": "nat"}}]}]);       // (two places of one fact in one file)
    t.write("pw-facts.json", &dumps(&facts));
    let k = kern(&t.j("pw-log.jsonl"));
    k.sync_facts(&t.j("pw-facts.json")).unwrap();
    let h = k.fact_named("version");
    k.read_place(&h, "doc.md::Version", Some("\"0.1.0\""), cwd, Some("This is version 0.1.0.")).unwrap();
    let got = plan(cwd, &facts);
    let how: BTreeSet<(String, String)> = got["written"].as_array().unwrap().iter().map(|w| (st(w, "at").to_string(), st(w, "how").to_string())).collect();
    let mut want: BTreeSet<(String, String)> = ["Cargo.toml", "package.json", "conf.yaml", "app.py::VERSION", "app.py::WORKERS"].iter()
        .map(|a| (a.to_string(), "read back with its way of reading".to_string())).collect();
    want.insert(("app.py".into(), "read back with its pattern".into()));
    assert_eq!(how, want);
    let files = new_texts(&got);
    assert_eq!(files["Cargo.toml"], cargo.replace("version = \"9.9.9\"\n\n", "version = \"0.2.0\"\n\n"));       // the dependency's 9.9.9 is not the one read
    assert_eq!(files["package.json"], "{\n  \"name\": \"app\",\n  \"version\": \"0.2.0\",\n  \"other\": \"0.1.0\"\n}\n");
    assert_eq!(files["conf.yaml"], "app:\n  version: 0.2.0   # kept in step\n  workers: 8\n");
    assert_eq!(files["app.py"], "VERSION = \"0.2.0\"\nWORKERS = 8\n");
    assert_eq!(names_of(&got["by hand"], "at"), [json!("doc.md::Version")]);
    let shown = propagate(cwd, &facts, &[], None, false, false).unwrap();
    assert!(shown.as_str().unwrap().contains("(or: pw propagate --agent"));                             // the next step is named (#22)

    // where replacing the value would change something else too, nothing is written
    t.write("package.json", "{\"version\": \"0.1.0\", \"list\": [\"0.1.0\"]}\n");
    facts[0]["places"] = json!([{"at": "package.json", "read": {"data": "version"}}, "doc.md::Version"]);
    t.write("pw-facts.json", &dumps(&facts));
    let got = plan(cwd, &facts);
    assert_eq!(serde_json::from_str::<Value>(got["files"]["package.json"][1].as_str().unwrap()).unwrap(), json!({"version": "0.2.0", "list": ["0.1.0"]}));
    t.write("list.py", "L = [\"0.1.0\"]\n");
    facts[0]["places"] = json!([{"at": "package.json", "read": {"data": "list"}}, {"at": "list.py::L", "read": {"python": "value"}}]);
    facts[0]["type"] = json!("List String");
    facts[0]["instructions"] = json!([{"is": ["0.2.0"], "by": "alice"}]);
    t.write("pw-facts.json", &dumps(&facts));
    let got = plan(cwd, &facts);
    assert!(got["files"]["package.json"][1] == "{\"version\": \"0.1.0\", \"list\": [\"0.2.0\"]}\n" && got["files"]["list.py"][1] == "L = [\"0.2.0\"]\n");
}

#[test]
fn test_a_list_is_written_back_as_the_file_writes_lists() {
    // A bracketed list read by its structure: entries taken out, new ones added after the last,
    // in the list's own quotes and layout; the order of what is read, where the reading does not sort (#3).
    let Some(_turn) = lean("test_a_list_is_written_back_as_the_file_writes_lists") else { return };
    let t = Tmp::new();
    let cwd = t.s();
    t.write("pyproject.toml", "[project]\nclassifiers = [\n    'A',\n    'B',\n]\nkeywords = ['x', 'y']\n");
    t.write("tools.rs", "pub const TOOLS: [&str; 2] = [\"read_place\", \"not_stated\"];\n");
    t.write("doc.md", "## Tools\n\n`read_place`, `not_stated`.\n");
    let facts = json!([{"name": "classifiers", "type": "List String", "instructions": [{"is": ["A", "C"], "by": "alice"}], "places": [
                           {"at": "pyproject.toml", "read": {"data": "project.classifiers", "sort": true}}]},
                       {"name": "tools", "type": "List String", "instructions": [{"is": ["read_place", "not_stated", "tools"], "by": "alice"}], "places": [
                           {"at": "tools.rs", "read": {"rust": "value", "item": "TOOLS"}}, "doc.md::Tools"]}]);
    t.write("pw-facts.json", &dumps(&facts));
    let k = kern(&t.j("pw-log.jsonl"));
    k.sync_facts(&t.j("pw-facts.json")).unwrap();
    let h = k.fact_named("tools");
    k.read_place(&h, "doc.md::Tools", Some(r#"["read_place", "not_stated"]"#), &cwd, Some("`read_place`, `not_stated`.")).unwrap();
    let got = plan(&cwd, &facts);
    let files = new_texts(&got);
    assert_eq!(files["pyproject.toml"], "[project]\nclassifiers = [\n    'A',\n    'C',\n]\nkeywords = ['x', 'y']\n", "{:?}", files);     // one a line, as it was
    assert_eq!(files["tools.rs"], "pub const TOOLS: [&str; 2] = [\"read_place\", \"not_stated\", \"tools\"];\n");           // (the length in the type is the file's to fix)
    assert_eq!(names_of(&got["by hand"], "at"), [json!("doc.md::Tools")]);
}

#[test]
fn test_a_place_that_lists_some_entries_stands_while_another_place_waits_to_be_read() {
    // One place of a fact changed and is not read yet: the fact waits. A place that lists some of
    // the entries, unchanged, is still held against what the places that are read give (#25).
    let Some(_turn) = lean("test_a_place_that_lists_some_entries_stands_while_another_place_waits_to_be_read") else { return };
    let t = Tmp::new();
    t.write("config.py", "KEYS = [\"functions\", \"include_paths\", \"tasks\"]\n");
    t.write("README.md", "## Format\n\nThe keys are `functions`, `include_paths` and `tasks`.\n\n## Use\n\nPut your `tasks` in it.\n");
    let cwd = t.s();
    measure(&cwd, false, None, &[("opus", 27)]);
    let k = kern(&t.j("pw-log.jsonl")).by("reader");
    let h = k.h("keys", "List String", json!([{"at": "config.py::KEYS", "reader": pat().find_all(r#""(\w+)""#).kind("string").sort().build()},
                                              "README.md::Format", {"at": "README.md::Use", "some": true}]));
    k.read_blind(&h, "README.md::Format", r#"["functions", "include_paths", "tasks"]"#, &cwd, Some("The keys are `functions`, `include_paths` and `tasks`."), "opus").unwrap();
    k.read_blind(&h, "README.md::Use", r#"["tasks"]"#, &cwd, Some("Put your `tasks` in it."), "opus").unwrap();
    let usage = || {
        let d = k.decisions(&cwd).into_iter().find(|d| d["h"] == json!(h)).unwrap();
        (d["state"].clone(), place_at(&d, "README.md::Use"))
    };
    let (state, p) = usage();
    assert!(state == "current" && truthy(&p["stands"]) && st(&p, "why").contains("contained in a computed place"), "{}", p);
    t.write("README.md", "## Format\n\nThe keys used are `functions`, `include_paths` and `tasks`.\n\n## Use\n\nPut your `tasks` in it.\n");
    let (state, p) = usage();
    assert!(state == "stale" && truthy(&p["stands"]) && truthy(&p["has"]["contained in a computed place"]), "{}", p);     // (it was not changed)
}

#[test]
fn test_a_reader_is_not_asked_to_sort_a_list_the_fact_compares_sorted() {
    // Where a fact's ways of reading sort the list, what a reader states is put in that order
    // before it is recorded: a reader who gives the order of the text, or sorts another way (kB
    // before KiB), reads the same list as the pattern does.
    let Some(_turn) = lean("test_a_reader_is_not_asked_to_sort_a_list_the_fact_compares_sorted") else { return };
    let t = Tmp::new();
    t.write("units.rs", "const UNITS: [&str; 4] = [\"B\", \"kB\", \"KiB\", \"MB\"];\n");
    t.write("doc.md", "## Units\n\nThe units are `B`, `kB`, `KiB` and `MB`.\n");
    let cwd = t.s();
    let k = kern(&t.j("pw-log.jsonl")).by("reader");
    let h = k.h("units", "List String", json!([{"at": "units.rs", "reader": pat().find_all(r#""(\w+)""#).kind("string").sort().build()}, "doc.md::Units"]));
    k.read_place(&h, "doc.md::Units", Some(r#"["B", "kB", "KiB", "MB"]"#), &cwd, Some("The units are `B`, `kB`, `KiB` and `MB`.")).unwrap();
    let d = k.decisions(&cwd).into_iter().find(|d| d["h"] == json!(h)).unwrap();
    assert!(d["state"] == "current" && names_of(&d["places"], "reads as") == [json!(r#"["B", "KiB", "MB", "kB"]"#), json!(r#"["B", "KiB", "MB", "kB"]"#)], "{}", d);
    // a fact no way of reading sorts keeps the order the reader gives
    let o = k.h("order", "List String", json!(["doc.md::Units"]));
    k.read_place(&o, "doc.md::Units", Some(r#"["B", "kB", "KiB", "MB"]"#), &cwd, Some("The units are `B`, `kB`, `KiB` and `MB`.")).unwrap();
    let d = k.decisions(&cwd).into_iter().find(|d| d["h"] == json!(o)).unwrap();
    assert_eq!(d["places"][0]["reads as"], r#"["B", "kB", "KiB", "MB"]"#);
}

/// Two places of one fact, each read blind by a measured reader, and nothing computed.
fn stale_lock(t: &Tmp) -> Kernel {
    t.write("a.md", "## Stale\n\nA lock goes stale after 90 seconds.\n");
    t.write("b.md", "## Stale\n\nLocks older than 90 seconds are stale.\n");
    let repo = t.s();
    measure(&repo, false, None, &[("opus", 27)]);
    t.write("pw-facts.json", &dumps(&json!([{"name": "stale", "type": "Nat", "gloss": "seconds until a lock is stale", "places": ["a.md::Stale", "b.md::Stale"]}])));
    let k = kern(&t.j("pw-log.jsonl")).by("reader");
    k.sync_facts(&t.j("pw-facts.json")).unwrap();
    let h = k.first_fact();
    for (at, q) in [("a.md::Stale", "A lock goes stale after 90 seconds."), ("b.md::Stale", "Locks older than 90 seconds are stale.")] {
        k.read_blind(&h, at, "90", &repo, Some(q), "opus").unwrap();
    }
    k
}

#[test]
fn test_what_a_measured_reader_alone_cannot_settle_is_put_to_a_person() {
    // Two places read blind by a measured reader, and nothing computed: reading again adds nothing,
    // so the check names a person (pw confirm) or a second measured model, not pw maintain.
    let Some(_turn) = lean("test_what_a_measured_reader_alone_cannot_settle_is_put_to_a_person") else { return };
    let t = Tmp::new();
    stale_lock(&t);
    let (failed, out) = check_run(&t.s(), &t.j("pw-log.jsonl"), CheckOpts::default()).unwrap();
    assert!(failed);
    assert!(out.contains("each was read blind by a measured reader") && out.contains("pw confirm --who NAME") && !out.contains("pw maintain (a blind reading)"));
}

#[test]
fn test_a_person_settles_what_waits_on_one_by_answering_each_reading() {
    // pw confirm --ask shows each reading a fact waits on a person for, with its passage, and
    // takes y (confirm), n (reject), s (skip) or q (stop); then the record says who settled it.
    let Some(_turn) = lean("test_a_person_settles_what_waits_on_one_by_answering_each_reading") else { return };
    let t = Tmp::new();
    stale_lock(&t);
    let (repo, record) = (t.s(), t.j("pw-log.jsonl"));
    let ask = |answers: &str, a: &[&str]| { let mut all = vec!["confirm", "--repo", repo.as_str(), "--ask"]; all.extend_from_slice(a); pw_run(&all, &vec![], Some(answers)) };
    let r = ask("s\nq\n", &["--who", "alice"]);
    assert!(r.stdout.contains("a.md::Stale") && r.stdout.contains("because it says: A lock goes stale after 90 seconds.") && r.stdout.contains("nothing was confirmed"), "{}", r.stdout);
    assert!(!read(Path::new(&record)).contains("sign_off"));
    let r = ask("maybe\ny\ny\n", &["--who", "alice"]);                               // (an answer it does not take is asked again)
    assert!(r.stdout.matches("Does the place say that?").count() == 3 && r.stdout.matches("confirmed M:").count() == 2 && r.stdout.contains("(by alice)"), "{}", r.stdout);
    assert!(!check_run(&repo, &record, CheckOpts::default()).unwrap().0);           // both places stand, confirmed by a person
    assert_eq!(ask("", &["--who", "alice"]).stdout.trim(), "nothing was confirmed or rejected");     // (nothing waits any more)
}

#[test]
fn test_start_puts_what_waits_on_a_person_to_one() {
    // pw start, with every place read by a measured reader and a fact still waiting on a person:
    // nothing is read again, and without a terminal it says how to settle it (pw confirm --ask).
    let Some(_turn) = lean("test_start_puts_what_waits_on_a_person_to_one") else { return };
    let t = Tmp::new();
    stale_lock(&t);
    let repo = t.s();
    let r = pw_run(&["start", "--repo", &repo, "--model", "opus"], &env(&[("PW_CLAUDE", &t.j("no-claude"))]), None);
    assert!(r.stdout.contains("4. Every place is read as it is now"), "{}{}", r.stdout, r.stderr);       // (reading again would add nothing)
    assert!(r.stdout.contains(&format!("6. Some readings only a person can settle: pw confirm --ask --repo {}", repo)) && r.code == 1);
}
