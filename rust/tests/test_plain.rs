//! Written-out values are compared as they stand: no Lean, no proof, nothing to forge.
mod common;
use common::*;
use serde_json::{json, Map, Value};

const CODE: &str = "LIMIT = 14\nMODES = ['fast', \"safe\"]\n";
const DOC: &str = "## Limits\n\nAt most 14.\n\n## Modes\n\n`fast`, `safe`\n";

fn repo(t: &Tmp, code: &str, doc: &str) -> String {
    t.write("k.py", code);
    t.write("doc.md", doc);
    t.s()
}

fn facts() -> Vec<Value> {
    vec![
        json!({"name": "limit", "type": "Nat", "places": [{"at": "k.py", "read": {"find": r"LIMIT = (\d+)", "as": "nat"}},
                                                          {"at": "doc.md::Limits", "read": {"find": r"most (\d+)", "as": "nat"}}]}),
        json!({"name": "modes", "type": "List String", "places": [{"at": "k.py::MODES", "read": {"python": "value", "sort": true}},
                                                                 {"at": "doc.md::Modes", "read": {"find_all": "`(\\w+)`", "sort": true}, "some": true}]}),
    ]
}

fn states(t: &Tmp, facts: &[Value]) -> (Kernel, Map<String, Value>) {
    t.write("pw-facts.json", &dumps(&json!(facts)));
    let k = Kernel::new(&t.j("pw-log.jsonl"));
    k.sync_facts(&t.j("pw-facts.json")).unwrap();
    let got = k.by_name(&t.s());
    (k, got)
}

#[test]
fn test_values_are_compared_without_lean() {
    let t = Tmp::new();
    repo(&t, CODE, DOC);
    let (k, got) = states(&t, &facts());
    assert!(got["limit"]["state"] == "current" && got["modes"]["state"] == "current" && got.len() == 2 && !truthy(&k.needs_lean().unwrap()));
    assert!(!truthy(&k.state().unwrap()["proofs"]) && !truthy(&k.state().unwrap()["props"]));     // nothing was put to anyone as a proposition

    repo(&t, "LIMIT = 15\nMODES = ['fast']\n", DOC);
    let (_, got) = states(&t, &facts());
    assert_eq!(got["limit"]["state"], "violated");
    assert!(got["modes"]["state"] == "violated" && got["modes"]["places"][1]["not in the whole"] == json!(["safe"]));

    let laid = [with(&facts()[0], json!({"instructions": [{"is": 14, "by": "ann"}]})), facts()[1].clone()];
    let (_, got) = states(&t, &laid);
    let against: Vec<Value> = got["limit"]["places"].as_array().unwrap().iter().map(|p| getn(p, "against")).collect();
    assert_eq!(against, [json!(["ann"]), Value::Null]);
    let both = [with(&facts()[0], json!({"instructions": [{"is": 14, "by": "ann"}, {"is": 15, "by": "bob"}]})), facts()[1].clone()];
    let (_, got) = states(&t, &both);
    assert_eq!(got["limit"]["state"], "conflict");
}

#[test]
fn test_a_value_of_the_wrong_kind_is_refused_without_lean() {
    let t = Tmp::new();
    repo(&t, CODE, DOC);
    let k = Kernel::new(&t.j("pw-log.jsonl"));
    let h = k.h("limit", "Nat", json!([{"at": "k.py", "reader": pat().find(r"LIMIT = (\w+)").build()}]));     // reads a string, for a number
    kerr_m(k.read_place(&h, "k.py", None, &t.s(), None), "is not a Nat written out");
    kerr_m(k.claim_with("other", "Nat", json!(["doc.md::Limits"]), json!({"instructions": [{"is": "\"fourteen\"", "by": "ann"}]})), "not a Nat written out");
}

#[test]
fn test_what_the_record_says_lean_proved_is_not_used() {
    // A line added to the record claiming a proof changes nothing: the values are looked at.
    let t = Tmp::new();
    repo(&t, "LIMIT = 15\nMODES = ['fast', 'safe']\n", DOC);
    t.write("pw-facts.json", &dumps(&json!(facts())));
    let record = t.join("pw-log.jsonl");
    let (_, got) = states(&t, &facts());
    let h = got["limit"]["h"].clone();
    let lean = "(((15) : Nat) = ((14) : Nat))";
    let lines = [json!({"ts": 0, "actor": "x", "type": "agree", "h": h, "f": "F:forged", "lean": lean, "guards": []}),
                 json!({"ts": 0, "actor": "x", "type": "proof", "relation": "holds", "args": ["F:forged"], "proof": "rfl", "proof_sha": "x", "axioms": [], "gamma": "x"})];
    append(&record, &lines.iter().map(|l| format!("{}\n", dumps(l))).collect::<String>());
    let (failed, out) = check_run(&t.s(), &record.display().to_string(), warn()).unwrap();
    assert!(failed);
    assert!(out.contains("FAIL violated"));
}

#[test]
fn test_a_definition_needs_lean() {
    let t = Tmp::new();
    let no = env(&[("PW_LAKE", &t.j("no-lake"))]);                                   // (as where Lean is not installed)
    repo(&t, CODE, "## Limits\n\nAt most 14.\n\n## Modes\n\n`fast`, `safe`: 2 modes\n");
    let count = json!({"name": "number of modes", "type": "Nat", "defined": {"from": ["modes"], "as": "fun ms => ms.length"},
                       "places": [{"at": "doc.md::Modes", "read": {"find": r"(\d+) modes", "as": "nat"}}]});
    let mut all = facts();
    all.push(count);
    t.write("pw-facts.json", &dumps(&json!(all)));
    let mut k = Kernel::new(&t.j("pw-log.jsonl"));
    k.env = no.clone();
    kerr_m(k.sync_facts(&t.j("pw-facts.json")), "Lean");                           // a definition is a Lean function: it is not taken unseen
    k.claim("modes", "List String", json!(["doc.md::Modes"])).unwrap();
    k.claim_with("number of modes", "Nat", json!(["doc.md::Modes"]), json!({"defined": {"from": ["modes"], "as": "fun ms => ms.length"}})).unwrap();
    assert!(truthy(&k.needs_lean().unwrap()));
    kerr_m(k.recheck(&t.s()), "Lean");                                              // what the definition gives has to be worked out
    let r = check_run(&t.s(), &t.j("pw-log.jsonl"), CheckOpts { env: no, ..Default::default() });     // the command says so before anything else
    let e = r.err().expect("the check cannot be made");
    assert!(e.msg.contains("Lean"), "{:?}", e);
}

#[test]
fn test_a_partial_place_with_an_entry_of_its_own_is_named() {
    // The places stating the whole agree, an example lists something they do not have: that is
    // said, with the entry (and not passed over as 'not judged').
    let t = Tmp::new();
    repo(&t, CODE, "## Limits\n\nAt most 14.\n\n## Modes\n\n`fast`, `bogus`\n");
    let mut places = facts()[1]["places"].as_array().unwrap().clone();
    places.push(json!({"at": "k.py", "read": {"find_all": r#"'(\w+)'|\"(\w+)\""#.split('|').next().unwrap(), "sort": true}, "some": true}));
    let two = [facts()[0].clone(), with(&facts()[1], json!({"places": places}))];
    let (_, got) = states(&t, &facts());
    let part = &got["modes"]["places"][1];
    assert!(got["modes"]["state"] == "violated" && part["not in the whole"] == json!(["bogus"]) && !truthy(&getn(part, "whole undecided")));
    t.write("pw-facts.json", &dumps(&json!(facts())));
    let (_, out) = check_run(&t.s(), &t.j("pw-log.jsonl"), warn()).unwrap();
    assert!(out.contains("not among the entries the other places state: bogus") && !two.is_empty());
}

#[test]
fn test_a_place_listing_part_of_another_fact_may_be_written_within_that_fact() {
    // In a tree of scopes, the middle one lists part of the scope above it and is the whole of its
    // own: writing what was laid down for its own fact into it is taken where the fact above is
    // judged no worse, its whole still holding all it lists (#32); not where it would list more.
    let t = Tmp::new();
    t.write("tree/root.json", r#"{"egress": ["llm", "localmodel-2b"]}"#);
    t.write("tree/approver.json", r#"{"egress": ["llm"]}"#);
    t.write("tree/brief.json", r#"{"egress": ["llm"]}"#);
    let facts = json!([
        {"name": "egress pamo allows", "type": "List String", "places": [
            {"at": "tree/root.json", "read": {"data": "egress"}}, {"at": "tree/approver.json", "read": {"data": "egress"}, "some": true}]},
        {"name": "egress the approver allows", "type": "List String", "instructions": [{"is": ["llm", "localmodel-2b"], "by": "pamo"}],
         "places": [{"at": "tree/approver.json", "read": {"data": "egress"}}, {"at": "tree/brief.json", "read": {"data": "egress"}}]}]);
    t.write("pw-facts.json", &dumps(&facts));
    let r = pw_args(&["propagate", "--repo", &t.s()]);
    assert!(r.stdout.contains("egress the approver allows: tree/approver.json  [\"llm\"] -> [\"llm\", \"localmodel-2b\"]") && !r.stdout.contains("by hand"), "{}{}", r.stdout, r.stderr);

    t.write("tree/root.json", r#"{"egress": ["llm"]}"#);
    let r = pw_args(&["propagate", "--repo", &t.s()]);
    assert!(r.stdout.contains("tree/approver.json reads as [\"llm\"] and is left to change by hand") && r.stdout.contains("for egress pamo allows, not [\"llm\"]"), "{}{}", r.stdout, r.stderr);
}

#[test]
fn test_a_fact_within_another_is_held_to_it() {
    // A scope inside another (#33): the part's list within the whole's, its number and its date at
    // most the whole's. What it is held to is what was laid down for the other, or what the other's
    // places agree on; while the other is not settled, there is nothing to hold it against.
    let t = Tmp::new();
    let root = |egress: &str, day: u32, until: &str| t.write("root.json", &format!(r#"{{"egress": {}, "perDay": {}, "until": "{}"}}"#, egress, day, until));
    let sub = |egress: &str, day: u32, until: &str| t.write("sub.json", &format!(r#"{{"egress": {}, "perDay": {}, "until": "{}"}}"#, egress, day, until));
    let fact = |name: &str, typ: &str, file: &str, read: Value, within: Option<&str>| {
        let mut f = json!({"name": name, "type": typ, "places": [{"at": file, "read": read}]});
        if let Some(w) = within { f["within"] = json!(w); }
        f
    };
    let facts = |extra: Value| -> Vec<Value> {
        let mut v = vec![
            fact("egress", "List String", "root.json", json!({"data": "egress", "sort": true}), None),
            fact("sub egress", "List String", "sub.json", json!({"data": "egress", "sort": true}), Some("egress")),
            fact("per day", "Nat", "root.json", json!({"data": "perDay", "as": "nat"}), None),
            fact("sub per day", "Nat", "sub.json", json!({"data": "perDay", "as": "nat"}), Some("per day")),
            fact("until", "String", "root.json", json!({"data": "until"}), None),
            fact("sub until", "String", "sub.json", json!({"data": "until"}), Some("until"))];
        if let Some(o) = extra.as_object() { for (k, x) in o { v[k.parse::<usize>().unwrap()] = with(&v[k.parse::<usize>().unwrap()], x.clone()); } }
        v
    };
    root(r#"["llm", "local"]"#, 20, "2027-03-31");
    sub(r#"["llm"]"#, 10, "2027-01-31");
    let (_, got) = states(&t, &facts(json!({})));
    assert!(["sub egress", "sub per day", "sub until"].iter().all(|n| got[*n]["state"] == "current" && got[*n]["within"] == json!(n.trim_start_matches("sub ").to_string())), "{:?}", got);

    sub(r#"["llm", "web"]"#, 30, "2027-06-30");
    let (_, got) = states(&t, &facts(json!({})));
    assert!(["sub egress", "sub per day", "sub until"].iter().all(|n| got[*n]["state"] == "violated"));
    assert_eq!(got["sub egress"]["not within"], json!({"fact": "egress", "value": r#"["llm", "local"]"#, "outside": ["web"]}));
    assert_eq!(got["sub per day"]["not within"], json!({"fact": "per day", "value": "20"}));
    assert_eq!(got["egress"]["state"], "current");                      // the whole is not judged by its parts

    // what was laid down for the other is what it is held to, though its places do not say it yet;
    // what was laid down for this one has to be within that: if not, it is set aside
    sub(r#"["llm"]"#, 10, "2027-01-31");
    let laid = facts(json!({"0": {"instructions": [{"is": ["llm"], "by": "pamo"}]}, "1": {"instructions": [{"is": ["llm", "local"], "by": "boss"}]}}));
    let (_, got) = states(&t, &laid);
    assert!(got["egress"]["state"] == "violated" && got["sub egress"]["state"] == "conflict", "{:?}", got["sub egress"]);
    assert_eq!(got["sub egress"]["instructions"][0]["set aside"], json!([r#"not within egress (["llm"])"#]));
    let laid = facts(json!({"0": {"instructions": [{"is": ["llm", "local"], "by": "pamo"}]}, "1": {"instructions": [{"is": ["llm"], "by": "boss"}]}}));
    let (_, got) = states(&t, &laid);
    assert_eq!(got["sub egress"]["state"], "current");

    // the other not settled: this one waits
    t.write("root.json", r#"{"egress": ["llm", "local"], "perDay": "many", "until": "2027-03-31"}"#);
    let (_, got) = states(&t, &facts(json!({})));
    assert!(got["sub per day"]["state"] == "waits" && got["sub per day"]["waits for"] == json!(["per day is stale"]), "{:?}", got["sub per day"]);

    // what cannot be declared
    for (bad, says) in [(json!({"1": {"within": "nobody"}}), "which is not declared"), (json!({"3": {"within": "egress"}}), "they have to be the same"),
                        (json!({"0": {"within": "sub egress"}}), "within itself")] {
        t.write("pw-facts.json", &dumps(&json!(facts(bad))));
        let r = pw_args(&["check", "--repo", &t.s()]);
        assert!(r.stderr.contains(says) || r.stdout.contains(says), "{}{}", r.stdout, r.stderr);
    }
}
