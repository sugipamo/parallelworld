//! pw discover: an agent that looks for the places of declared facts, and the checks that stand
//! between what it reports and the declaration. Driven from outside, through the executable only:
//! the screening of a reported place (`pw kernel` op screen_place), the tools the agent reports
//! through (`pw mcp` with PW_TOOLS=find), and whole runs of `pw discover` with a stand-in for claude
//! (PW_CLAUDE, rust/examples/fake_claude.rs) that says what a plan tells it to, through the same
//! tools a real session has.
mod common;
use common::*;
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// Check one reported place against the files, as the find tools do before keeping it.
fn screen(repo: &str, typ: &str, at: &str, value: Value, quote: &str, how: Value) -> Result<Value, String> {
    let req = with(&json!({"op": "screen_place", "cwd": repo, "type": typ, "at": at, "value": value, "quote": quote}), how);
    let r: Value = serde_json::from_str(&pw_run(&["kernel"], &vec![], Some(&req.to_string())).stdout).unwrap();
    if let Some(e) = r.get("error") {
        assert_eq!(r["kind"], "Refused");
        return Err(e.as_str().unwrap().to_string());
    }
    Ok(r["ok"].clone())
}

fn refused(repo: &str, typ: &str, at: &str, value: Value, quote: &str, how: Value) -> String {
    match screen(repo, typ, at, value, quote, how) {
        Ok(v) => panic!("expected a refusal, got {}", v),
        Err(e) => e,
    }
}

// ---- screening a reported place ------------------------------------------------------------------

#[test]
fn test_a_proposed_place_is_checked_against_the_file() {
    let t = Tmp::new();
    let repo = t.s();
    let repo = repo.as_str();
    let none = || json!({});
    t.write("guide.md", "# Guide\n\n## Limits\n\nAt most 14 atoms are solved. The class is `fast`.\n\n## Other\n\nNothing.\n");
    t.write("app.py", "LIMIT = 14\n\ndef run(threshold=0.9, mode=\"fast\"):\n    return threshold\n\nNAMES = [\"b\", \"a\"]\n");
    t.write("pw-log.jsonl", "{}\n");

    let p = screen(repo, "Nat", "guide.md::Limits", json!(14), "At most 14 atoms are solved.", none()).unwrap();
    assert_eq!(p, json!({"at": "guide.md::Limits", "read": null, "value": 14, "quote": "At most 14 atoms are solved."}));
    assert_eq!(screen(repo, "Nat", "guide.md::Limits", json!("14"), "At most 14 atoms are solved.", none()).unwrap()["value"], 14);     // JSON text is accepted too
    assert!(refused(repo, "Nat", "guide.md::Limits", json!(14), "At most 14 atoms can be solved.", none()).contains("word for word"));
    assert!(refused(repo, "Nat", "guide.md::Other", json!(14), "At most 14 atoms are solved.", none()).contains("word for word"));         // the quote is in another part
    assert!(refused(repo, "Nat", "guide.md::Limits", json!(15), "At most 14 atoms are solved.", none()).contains("does not occur in the quote"));
    assert_eq!(refused(repo, "Nat", "guide.md::Limit", json!(14), "x", none()), "guide.md has no heading 'Limit'; its headings are ['Guide', 'Limits', 'Other']");
    assert!(refused(repo, "Nat", "missing.md", json!(14), "x", none()).contains("no file"));
    assert!(refused(repo, "Nat", "guide.md::Limits", json!("\"14\""), "At most 14 atoms are solved.", none()).contains("not a value of type Nat"));
    assert_eq!(refused(repo, "Bool", "guide.md::Limits", json!(14), "x", none()), "a type is one of ['Int', 'List Nat', 'List String', 'Nat', 'String'], not 'Bool'");
    assert_eq!(refused(repo, "Nat", "guide.md::Limits", json!(-1), "At most 14 atoms are solved.", none()), "a Nat is not negative");
    for own in ["pw-log.jsonl", "../guide.md", ".git/config", "/etc/hostname"] {
        assert!(refused(repo, "Nat", own, json!(14), "x", none()).contains("not a file of the project"), "{}", own);
    }

    let p = screen(repo, "Nat", "app.py::LIMIT", json!(14), "LIMIT = 14", json!({"find": r"LIMIT = (\d+)"})).unwrap();
    assert_eq!(p["read"], json!({"find": r"LIMIT = (\d+)", "as": "nat"}));
    let p = screen(repo, "Nat", "app.py::run", json!(900), "def run(threshold=0.9", json!({"find": r"threshold=([0-9.]+)", "kind": "permille"})).unwrap();
    assert_eq!(p["read"]["as"], "permille");                                           // a computed value need not be in the quote
    assert!(refused(repo, "Nat", "app.py::run", json!(900), "def run(threshold=0.9", none()).contains("needs a pattern"));
    assert!(refused(repo, "Nat", "app.py::LIMIT", json!(15), "LIMIT = 14", json!({"find": r"LIMIT = (\d+)"})).contains("not the value you gave"));
    assert!(refused(repo, "Nat", "app.py", json!(14), "LIMIT = 14", json!({"find": r"(\d+)"})).contains("does not work"));                     // matches more than once
    assert!(refused(repo, "Nat", "app.py::LIMIT", json!(14), "LIMIT = 14", json!({"find": r"(?m)^LIMIT = (\d+)"})).contains("inline flags"));  // not common to all engines
    // a pattern can be confined to one part of the place, and a piece can be rewritten into the other places' spelling
    t.write("tox.ini", "[tox]\nenvlist = lint,py{310,311,315t},docs\n\n[gh]\npython =\n    3.10 = py310\n");
    t.write("cli.py", "quote = Choice([\"always\", \"never\"])\nfmt = option(\"--format\", Choice([\"simple\", \"json\"]))\n");
    let p = screen(repo, "List String", "tox.ini", json!(["3.10", "3.11"]), "envlist = lint,py{310,311,315t},docs",
                   json!({"find_all": r"(\d+)(?:,|$)", "within": r"^envlist = .*py\{([^}]+)\}", "rewrite": [r"(\d)(\d+)", r"\1.\2"]})).unwrap();
    assert_eq!(p["read"], json!({"find_all": r"(\d+)(?:,|$)", "as": "string", "sort": true,
                                 "within": [r"^envlist = .*py\{([^}]+)\}"], "rewrite": [r"(\d)(\d+)", r"\1.\2"]}));
    let p = screen(repo, "List String", "cli.py", json!(["json", "simple"]), r#"fmt = option("--format", Choice(["simple", "json"]))"#,
                   json!({"find_all": r#""(\w+)""#, "within": r#""--format", Choice\(\[([^\]]+)\]"#})).unwrap();
    assert_eq!(p["read"]["within"], json!([r#""--format", Choice\(\[([^\]]+)\]"#]));
    assert!(refused(repo, "List String", "cli.py", json!(["json"]), r#"quote = Choice(["always", "never"])"#,
                    json!({"find_all": r#""(\w+)""#, "within": r"Choice\(\[([^\]]+)\]"})).contains("`within` matches 2 times"));
    assert!(refused(repo, "List String", "tox.ini", json!(["3.10"]), "envlist = lint,py{310,311,315t},docs",
                    json!({"find_all": r"(\w+)(?:,|$)", "within": r"py\{([^}]+)\}", "rewrite": [r"(\d)(\d+)", r"\1.\2"]})).contains("does not match '315t' as a whole"));
    for bad in [json!([r"(\d)", r"\2"]), json!([r"(\d)", r"\n"]), json!([r"(?=x)(\d)", r"\1"])] {
        assert!(refused(repo, "List String", "tox.ini", json!(["3.10"]), "envlist = lint,py{310,311,315t},docs", json!({"find_all": r"(\d+),", "rewrite": bad})).contains("does not work"));
    }
    assert!(truthy(&screen(repo, "Nat", "app.py::LIMIT", json!(14), "LIMIT = 14", json!({"find": r"^(?:LIMIT) = (\d+)"})).unwrap()["read"]));    // (?: ) is fine
    let p = screen(repo, "List String", "app.py::NAMES", json!(["a", "b"]), r#"NAMES = ["b", "a"]"#, json!({"find_all": r#""(\w)""#})).unwrap();
    assert_eq!(p["read"], json!({"find_all": r#""(\w)""#, "as": "string", "sort": true}));
    t.write("notes.txt", "14\n");
    assert!(refused(repo, "Nat", "notes.txt::x", json!(14), "14", none()).contains("only Markdown, reStructuredText, JSON and Python"));
    // or by its structure, which has to give the value too
    let p = screen(repo, "List String", "app.py::NAMES", json!(["b", "a"]), r#"NAMES = ["b", "a"]"#, json!({"structure": {"python": "strings"}})).unwrap();
    assert_eq!(p["read"], json!({"python": "strings", "sort": true}));
    assert!(refused(repo, "Nat", "app.py::LIMIT", json!(15), "LIMIT = 14", json!({"structure": {"python": "value", "as": "nat"}}))
            .contains("read that way the place gives 14, not the value you gave"));
    assert!(refused(repo, "Nat", "app.py::LIMIT", json!(14), "LIMIT = 14", json!({"structure": {"python": "value"}, "find": "x"})).contains("not both"));
    assert!(refused(repo, "Nat", "app.py::LIMIT", json!(14), "LIMIT = 14", json!({"structure": {"python": "nope"}})).contains("does not work on the place"));
}

#[test]
fn test_a_proposed_pattern_must_not_spell_out_the_value() {
    // A pattern that fits only the present value turns a changed value into an unreadable place.
    let t = Tmp::new();
    t.write("ch.rs", "fn topics() -> Vec<&str> {\n    vec![\"system.return\"]\n}\nconst LIMIT: u32 = 14;\n");
    let repo = t.s();
    let repo = repo.as_str();
    assert!(refused(repo, "String", "ch.rs", json!("system.return"), r#"vec!["system.return"]"#, json!({"find": r#"vec!\["(system\.return)""#})).contains("fits only the value"));
    assert!(refused(repo, "Nat", "ch.rs", json!(14), "const LIMIT: u32 = 14;", json!({"find": r"LIMIT: u32 = (14);", "kind": "nat"})).contains("fits only the value"));
    let kept = screen(repo, "String", "ch.rs", json!("system.return"), r#"vec!["system.return"]"#, json!({"find": r#"vec!\["(system\.[a-z]+)""#})).unwrap();
    assert_eq!(kept["read"]["find"], r#"vec!\["(system\.[a-z]+)""#);
    assert_eq!(screen(repo, "Nat", "ch.rs", json!(14), "const LIMIT: u32 = 14;", json!({"find": r"LIMIT: u32 = (\d+);", "kind": "nat"})).unwrap()["read"]["as"], "nat");
    assert!(truthy(&screen(repo, "List String", "ch.rs", json!(["system.return"]), r#"vec!["system.return"]"#, json!({"find_all": r#""([a-z.]+)""#})).unwrap()["read"]["find_all"]));
}

// ---- the tools the agent reports through -----------------------------------------------------------

/// Start `pw mcp` with the find tools, make the calls; the tools it lists and what each call said.
fn find_session(env: &Env, calls: &[(&str, Value)]) -> (Vec<Value>, Vec<Value>) {
    let mut all = vec![("PW_TOOLS".to_string(), Some("find".to_string()))];
    all.extend(env.iter().cloned());
    let replies = mcp(&all, calls);
    (replies["1"]["result"]["tools"].as_array().unwrap().clone(), said(&replies, calls.len()))
}

#[test]
fn test_what_the_searching_agent_can_report() {
    // finished, add_place, replace_place, gone, new_fact: what is kept (one line each in PW_OUT),
    // what is refused and why. The server remembers what was reported while it runs.
    let t = Tmp::new();
    for (name, text) in [("guide.md", "## Limits\n\nAt most 14 atoms are solved. The class is `fast`.\n"),
                         ("app.py", "LIMIT = 14\n\ndef run(mode=\"fast\"):\n    pass\n\nNAMES = [\"b\", \"a\"]\n"),
                         ("notes.md", "Try `a`.\n"), ("other.md", "Mode: slow\n")] {
        t.write(name, text);
    }
    t.write("told.json", &dumps(&json!([{"name": "limit", "type": "Nat", "places": ["guide.md::Limits"]}])));
    let out = t.join("out.jsonl");
    let run = json!({"at": "app.py::run", "value": "fast", "quote": r#"mode="fast""#, "find": r#"mode="(\w+)""#});
    let calls = [("finished", json!({"fact": "nope", "searched": "x"})),
                 ("finished", json!({"fact": "limit", "searched": "  "})),
                 ("finished", json!({"searched": "  everywhere,\n  twice "})),
                 ("add_place", json!({"fact": "nope", "at": "app.py::LIMIT", "value": 14, "quote": "LIMIT = 14"})),
                 ("add_place", json!({"fact": "limit", "at": "guide.md::Limits", "value": 14, "quote": "At most 14 atoms are solved."})),
                 ("add_place", json!({"fact": "limit", "at": "app.py::LIMIT", "value": 14, "quote": "LIMIT = 14", "some": true})),
                 ("add_place", json!({"fact": "limit", "at": "app.py::LIMIT", "value": "15", "quote": "LIMIT = 14", "find": r"LIMIT = (\d+)"})),
                 ("add_place", json!({"fact": "limit", "at": "app.py::LIMIT", "value": "14", "quote": "LIMIT = 14", "find": r"LIMIT = (\d+)"})),
                 ("add_place", json!({"fact": "limit", "at": "app.py::LIMIT", "value": 14, "quote": "LIMIT = 14", "find": r"LIMIT = (\d+)"})),   // (it is listed now)
                 ("add_place", json!({"fact": "limit", "at": "app.py::LIMIT", "value": 14})),
                 ("replace_place", json!({"fact": "limit", "old": "nope.md", "at": "guide.md::Limits", "value": 14, "quote": "x"})),
                 ("replace_place", json!({"fact": "limit", "old": "guide.md::Limits", "at": "app.py::LIMIT", "value": 14, "quote": "LIMIT = 14"})),
                 ("replace_place", json!({"fact": "limit", "old": "guide.md::Limits", "at": "guide.md::Limits", "value": 14, "quote": "At most 14 atoms are solved."})),
                 ("gone", json!({"fact": "limit", "old": "x.md", "why": "w"})),
                 ("gone", json!({"fact": "limit", "old": "guide.md::Limits", "why": " "})),
                 ("gone", json!({"fact": "limit", "old": "guide.md::Limits", "why": "the  section\nwas cut"})),
                 ("new_fact", json!({"name": "limit", "type": "Nat", "gloss": "g", "places": []})),
                 ("new_fact", json!({"name": "mode", "type": "String", "gloss": " ", "places": []})),
                 ("new_fact", json!({"name": "mode", "type": "String", "gloss": "the mode", "places": [run]})),
                 ("new_fact", json!({"name": "mode", "type": "String", "gloss": "the mode", "places": [
                     run, {"at": "guide.md::Limits", "value": "fast", "quote": "The class is `fast`.", "bogus": 1}, {"value": 1}]})),
                 ("new_fact", json!({"name": "names", "type": "List String", "gloss": "the names", "places": [
                     {"at": "app.py::NAMES", "value": ["a"], "quote": r#"NAMES = ["b", "a"]"#, "some": true},
                     {"at": "notes.md", "value": ["a"], "quote": "Try `a`.", "some": true}]})),
                 ("new_fact", json!({"name": "mode", "type": "String", "gloss": "the mode", "places": [
                     {"at": "app.py::run", "value": "fast", "quote": r#"mode="fast""#, "some": true}, run]})),
                 ("new_fact", json!({"name": "mode", "type": "String", "gloss": "the  mode", "places": [run, {"at": "other.md", "value": "slow", "quote": "Mode: slow"}]})),
                 ("add_place", json!({"fact": "mode", "at": "guide.md::Limits", "value": "fast", "quote": "The class is `fast`."})),
                 ("nothing", json!({}))];
    let (tools, said) = find_session(&env(&[("PW_WORKDIR", &t.s()), ("PW_OUT", &out.display().to_string()), ("PW_DISCOVER_FACTS", &t.j("told.json"))]), &calls);
    assert_eq!(tools.iter().map(|t| t["name"].clone()).collect::<Vec<_>>(), [json!("finished"), json!("add_place"), json!("replace_place"), json!("gone"), json!("not_this_rule"), json!("new_fact")]);
    assert!(tools[1]["inputSchema"]["required"] == json!(["fact", "at", "value", "quote"]) && tools[1]["inputSchema"]["properties"].get("structure").is_some());
    assert_eq!(said[0], json!({"error": "no declared fact is named 'nope'; the names are ['limit']"}));
    assert!(said[1] == json!({"error": "say what you searched for and where"}) && said[2] == json!({"noted": "new facts"}));
    assert!(st(&said[3], "error").starts_with("no declared fact is named 'nope'"));
    assert_eq!(said[4], json!({"error": "guide.md::Limits is already listed for this fact"}));
    assert_eq!(said[5], json!({"error": "only a list can be stated in part"}));
    assert_eq!(said[6], json!({"error": "the pattern reads 14 off the place, not the value you gave"}));
    assert!(said[7] == json!({"kept": "app.py::LIMIT"}) && said[8] == json!({"error": "app.py::LIMIT is already listed for this fact"}));
    assert!(st(&said[9], "error").contains("quote"));
    assert_eq!(said[10], json!({"error": "nope.md is not listed for this fact; its places are ['app.py::LIMIT', 'guide.md::Limits']"}));
    assert_eq!(said[11], json!({"error": "app.py::LIMIT is already listed for this fact"}));
    assert_eq!(said[12], json!({"kept": "guide.md::Limits -> guide.md::Limits"}));
    assert!(said[13] == json!({"error": "x.md is not listed for this fact"}) && said[14] == json!({"error": "say what happened to the statement"}));
    assert_eq!(said[15], json!({"noted": "guide.md::Limits"}));
    assert_eq!(said[16], json!({"error": "'limit' is already declared; use add_place for further places"}));
    assert_eq!(said[17], json!({"error": "say in one sentence exactly what the value is"}));
    assert_eq!(said[18], json!({"error": "a thing stated in one place has nothing to disagree with; give at least two different places"}));
    assert_eq!(said[19], json!({"error": "nothing was kept; fix these places and report the thing again", "places": {
        "guide.md::Limits": "a place has at, value, quote and optionally find, find_all, kind, within, rewrite, structure, each, spell, names, some; not ['bogus']",
        "None": "a place has at, value, quote and optionally find, find_all, kind, within, rewrite, structure, each, spell, names, some; not []"}}));
    assert_eq!(said[20], json!({"error": "every place is marked as stating only some entries; one place has to state the whole list"}));
    assert_eq!(said[21], json!({"error": "nothing was kept; fix these places and report the thing again", "places": {"app.py::run": "only a list can be stated in part"}}));
    assert_eq!(said[22], json!({"kept": "mode", "the places that state the whole agree": false}));       // reported as they are
    assert_eq!(said[23], json!({"kept": "guide.md::Limits"}));                                          // a proposed fact takes further places
    assert!(said[24].get("error").is_some());

    let lines = lines_of(&out);
    assert_eq!(lines[0], json!({"started": true}));
    assert_eq!(lines[1], json!({"finished": "", "searched": "everywhere, twice"}));
    assert_eq!(lines[2], json!({"fact": "limit", "place": {"at": "app.py::LIMIT", "read": {"as": "nat", "find": r"LIMIT = (\d+)"}, "value": 14, "quote": "LIMIT = 14", "some": false}}));
    assert_eq!(lines[3], json!({"replace": {"fact": "limit", "old": "guide.md::Limits"},
                                "place": {"at": "guide.md::Limits", "read": null, "value": 14, "quote": "At most 14 atoms are solved.", "some": false}}));
    assert_eq!(lines[4], json!({"gone": {"fact": "limit", "old": "guide.md::Limits", "why": "the section was cut"}}));
    assert!(lines[5]["new"] == json!({"name": "mode", "type": "String", "gloss": "the mode"})
            && lines[5]["places"].as_array().unwrap().iter().map(|p| p["at"].clone()).collect::<Vec<_>>() == [json!("app.py::run"), json!("other.md")]);
    assert!(lines[6]["fact"] == "mode" && lines.len() == 7);
}

#[test]
fn test_a_long_file_is_named_by_its_part() {
    // A long Markdown or reStructuredText file is not taken whole (every reader would be shown all
    // of it): the section that holds the quote is taken instead; where there is none, the agent is
    // told to name the part. An .rst section can be named. A file without headings is taken whole.
    let t = Tmp::new();
    let filler: String = (0..30).map(|i| format!("Section {}\n----------\n\n{}\n\n", i, "Some words about it. ".repeat(40))).collect();
    t.write("how-to.rst", &format!("How to\n======\n\n{}Polling\n-------\n\nThe lock polls every 0.05 seconds.\n\n", filler));
    t.write("told.json", &dumps(&json!([{"name": "poll", "type": "String", "places": ["a.md"]}])));
    t.write("a.md", "Polls every 0.05 seconds.\n");
    t.write("long.md", &format!("{}Polls every 0.05 seconds, all told.\n\n# Later\n\nMore.\n", "Some words about it. ".repeat(1200)));
    t.write("flat.md", &format!("{}Polls every 0.05 seconds, all told.\n", "Some words about it. ".repeat(1200)));
    let (_, said) = find_session(&env(&[("PW_WORKDIR", &t.s()), ("PW_OUT", &t.j("out.jsonl")), ("PW_DISCOVER_FACTS", &t.j("told.json"))]), &[
        ("add_place", json!({"fact": "poll", "at": "how-to.rst", "value": "\"0.05\"", "quote": "The lock polls every 0.05 seconds."})),
        ("add_place", json!({"fact": "poll", "at": "how-to.rst::Nope", "value": "0.05", "quote": "The lock polls every 0.05 seconds."})),
        ("add_place", json!({"fact": "poll", "at": "how-to.rst::Polling", "value": "\"0.05\"", "quote": "The lock polls every 0.05 seconds."})),
        ("add_place", json!({"fact": "poll", "at": "long.md", "value": "\"0.05\"", "quote": "Polls every 0.05 seconds, all told."})),
        ("add_place", json!({"fact": "poll", "at": "flat.md", "value": "\"0.05\"", "quote": "Polls every 0.05 seconds, all told."}))]);
    assert_eq!(said[0], json!({"kept": "how-to.rst::Polling"}));            // named whole: the section that holds the quote is taken
    assert!(st(&said[1], "error").contains("has no heading 'Nope'; its headings are ['How to', 'Section 0'"));
    assert!(st(&said[2], "error").contains("already listed"));
    assert!(st(&said[3], "error").contains("too long to be shown whole") && st(&said[3], "error").contains("long.md::PART"));   // no section to take
    assert_eq!(said[4], json!({"kept": "flat.md"}));                       // no heading at all: nothing smaller to name
}

// ---- whole runs, with a stand-in for claude --------------------------------------------------------

fn ok() -> Value {
    json!({"num_turns": 3, "total_cost_usd": 0.1, "result": "found nothing", "subtype": "success", "is_error": false})
}

/// `pw discover` on <tmp>/repo with the stand-in for claude following a plan.
struct Runs {
    t: Tmp,
}

impl Runs {
    fn new() -> Runs {
        let t = Tmp::new();
        std::fs::create_dir(t.join("repo")).unwrap();
        Runs { t }
    }

    fn repo(&self) -> PathBuf {
        self.t.join("repo")
    }

    fn repo_s(&self) -> String {
        self.repo().display().to_string()
    }

    /// The completed process, and the sessions the stand-in was asked to run.
    fn run(&self, plan: Value, args: &[&str]) -> (Out, Vec<Value>) {
        let log = self.t.join("log.jsonl");
        let _ = std::fs::remove_file(&log);
        self.t.write("plan.json", &dumps(&with(&plan, json!({"log": log.display().to_string()}))));
        let repo = self.repo_s();
        let mut all = vec!["discover", "--repo", repo.as_str(), "--model", "m", "--confirm-model", "r", "--budget", "1"];
        all.extend_from_slice(args);
        let r = pw_run(&all, &env(&[("PW_CLAUDE", &fake_claude()), ("FAKE_PLAN", &self.t.j("plan.json")), ("XDG_CACHE_HOME", &self.t.j("cache"))]), None);
        let both = format!("{}{}", r.stdout, r.stderr);
        assert!(!both.contains("Traceback") && !both.contains("panicked at"), "{}", both);
        let s = sessions(&log);
        (r, s)
    }

    fn files(&self, facts: Option<Value>, texts: &[(&str, &str)]) -> PathBuf {
        let repo = self.repo();
        for (name, text) in texts {
            write(&repo.join(name), text);
        }
        if let Some(f) = facts {
            write(&repo.join("pw-facts.json"), &dumps(&f));
        }
        repo
    }
}

fn incomplete(out: &str) -> Vec<String> {
    out.lines().filter_map(|l| l.split_once("INCOMPLETE: ").map(|(_, x)| x.to_string())).collect()
}

fn arg_after<'a>(argv: &'a Value, flag: &str) -> &'a Value {
    let a = argv.as_array().unwrap();
    &a[a.iter().position(|x| x == flag).unwrap() + 1]
}

fn at_of(p: &Value) -> String {
    p.as_str().map(String::from).unwrap_or_else(|| st(p, "at").to_string())
}

#[test]
fn test_a_search_that_failed_does_not_look_like_one_that_found_nothing() {
    let w = Runs::new();
    let facts = json!([{"name": "limit", "type": "Nat", "places": ["guide.md::Limits", "app.py::LIMIT"]}]);
    w.files(Some(facts.clone()), &[("guide.md", "## Limits\n\nAt most 14 atoms are solved.\n"), ("app.py", "LIMIT = 14\n"), ("other.py", "LIMIT = 14\n")]);
    let place = |at: &str| json!({"fact": "limit", "place": {"at": at, "read": null, "value": 14, "quote": "LIMIT = 14"}});

    let (r, sessions) = w.run(json!({"further": {"lines": [], "result": ok()}}), &["--only", "further", "--no-controls"]);   // the tools never came up: the agent only talked
    assert_eq!(incomplete(&r.stdout), ["the reporting tools never started, so the agent could not report anything",
                                       "the agent did not say it finished searching for: limit"]);
    assert!(r.stdout.contains("nothing proposed (but the search was incomplete: this does not mean there is nothing)"));
    assert!(r.stdout.trim_end().ends_with("part of this run failed (marked INCOMPLETE or ???? above): that is not a finding, run it again") && r.code == 1);
    // how the session was run: reading the repository and reporting through our tools, nothing else
    assert_eq!(sessions.len(), 1);
    let s = &sessions[0];
    let argv = &s["argv"];
    assert!(arg_after(argv, "--tools") == "Read,Grep,Glob" && arg_after(argv, "--model") == "m");
    let allowed = format!("Read,Grep,Glob,{}", ["add_place", "new_fact", "replace_place", "gone", "finished"].iter().map(|t| format!("mcp__pw__{}", t)).collect::<Vec<_>>().join(","));
    assert_eq!(arg_after(argv, "--allowedTools"), &json!(allowed));
    assert!(std::fs::canonicalize(st(s, "cwd")).unwrap() == std::fs::canonicalize(w.repo()).unwrap() && s["env"]["PW_TOOLS"] == "find");
    assert!(st(s, "prompt").starts_with("You are looking through a project's files") && st(s, "prompt").contains("    known place: guide.md::Limits\n    known place: app.py::LIMIT\n"));
    assert!(s["told"] == facts && r.stdout.contains("   further: 3 turns, $0.1"));

    let (r, _) = w.run(json!({"further": {"lines": [{"started": true}]}}), &["--only", "further", "--no-controls"]);     // tools up, but the agent never said it was done
    assert_eq!(incomplete(&r.stdout), ["the agent did not say it finished searching for: limit"]);
    let (r, _) = w.run(json!({"further": {"lines": [{"started": true}, {"finished": "limit"}], "result": with(&ok(), json!({"subtype": "error_max_budget_usd", "is_error": true}))}}),
                       &["--only", "further", "--no-controls"]);
    assert_eq!(incomplete(&r.stdout), ["the session ended with error_max_budget_usd"]);
    let (r, _) = w.run(json!({"further": {"lines": [{"started": true}, {"finished": "limit"}], "result": null}}), &["--only", "further", "--no-controls"]);
    assert_eq!(incomplete(&r.stdout), ["the session gave no result: boom"]);
    assert!(r.stdout.contains("   further: None turns, $None"));
    let (r, sessions) = w.run(json!({"new": {"lines": [{"started": true}, {"finished": ""}]}}), &["--only", "new"]);
    assert!(incomplete(&r.stdout).is_empty() && r.code == 0 && r.stdout.contains("looking for new facts with m"));
    assert!(st(&sessions[0], "prompt").contains("Already declared (do not report these again):\n\n- \"limit\" (type Nat): limit\n") && !st(&sessions[0], "prompt").contains("known place"));
    let (r, _) = w.run(json!({"further": {"lines": [{"started": true}, {"finished": "limit"}]}}), &["--only", "further", "--no-controls"]);   // only now does nothing mean nothing
    assert!(incomplete(&r.stdout).is_empty() && !r.stdout.contains("hidden known places") && r.code == 0);
    assert_eq!(r.stdout.lines().last().unwrap(), "nothing proposed");

    // a known place left out as a control: coming back with it shows the search works, and is not a proposal
    let (r, sessions) = w.run(json!({"further": {"lines": [{"started": true}, place("HIDDEN-FILE"), place("other.py::LIMIT"), {"finished": "limit"}]},
                                     "read": {"other.py::LIMIT": {"object": "14", "quote": "LIMIT = 14"}}}), &["--only", "further", "--seed", "3"]);
    let hidden = ["guide.md::Limits", "app.py::LIMIT"].into_iter().find(|at| !st(&sessions[0], "prompt").contains(at)).unwrap();
    let told: Vec<String> = sessions[0]["told"][0]["places"].as_array().unwrap().iter().map(at_of).collect();
    let rest: Vec<String> = facts[0]["places"].as_array().unwrap().iter().map(at_of).filter(|at| at != hidden).collect();
    assert_eq!(told, rest);
    assert!(r.stdout.contains("   further: 1 of 1 hidden known places came back") && r.code == 0, "{}", r.stdout);
    assert!(r.stdout.contains("   keep other.py::LIMIT  says 14\n        LIMIT = 14\n        a blind reader reads 14 off it\n"));
    assert!(r.stdout.contains("1 of 1 proposed place(s) kept, 0 dropped, 0 not checked"));
    assert!(r.stdout.contains("nothing was written. To write the kept places as shown, without searching again: pw discover --apply-last"));
    let reader = &sessions[1]["argv"];                                  // the blind reader: the place alone, and nothing to read files with
    assert!(arg_after(reader, "--tools") == "" && arg_after(reader, "--allowedTools") == "mcp__pw__read_place,mcp__pw__not_stated");
    assert!(arg_after(reader, "--model") == "r" && st(&sessions[1], "prompt").contains("place: other.py::LIMIT"));
    assert!(!w.repo().join("pw-log.jsonl").exists() && serde_json::from_str::<Value>(&read(&w.repo().join("pw-facts.json"))).unwrap() == facts);
    // the search that does not come back with it is doubtful; a place nobody answered for is not checked
    let (r, _) = w.run(json!({"further": {"lines": [{"started": true}, place("other.py::LIMIT"), {"finished": "limit"}]}}), &["--only", "further", "--seed", "3"]);
    assert!(r.stdout.contains("   further: 0 of 1 hidden known places came back"));
    assert!(r.stdout.contains(&format!("   further: the search did not come back with limit at {}: it may have missed other places of that fact too", hidden)));
    assert!(r.stdout.contains("   ???? other.py::LIMIT  says 14\n") && r.stdout.contains("the blind reader neither read it nor declined: not checked"));
    assert!(r.stdout.contains("0 of 1 proposed place(s) kept, 0 dropped, 1 not checked") && r.code == 1);
    assert!(r.stdout.contains("part of this run failed"));
}

fn kernel(req: Value) -> Value {
    serde_json::from_str(&pw_run(&["kernel"], &vec![], Some(&req.to_string())).stdout).unwrap()
}

/// The (place, blind) of the readings the proposals were read by.
fn proposed_readings(repo: &Path) -> BTreeSet<(String, bool)> {
    lines_of(&repo.join("pw-log.jsonl")).iter().filter(|e| e["type"] == "reading" && st(e, "actor").starts_with("proposed-"))
        .map(|e| (st(e, "place").to_string(), e["blind"].as_bool().unwrap())).collect()
}

#[test]
fn test_a_declared_place_that_cannot_be_read_is_said_and_can_be_repaired() {
    let w = Runs::new();
    let facts = json!([{"name": "limit", "type": "Nat", "places": ["guide.md::Limits", {"at": "app.py::LIMIT", "read": {"find": "LIMIT = (\\d+)", "as": "nat"}}]},
                       {"name": "other", "type": "Nat", "places": ["notes.md"]}]);
    let repo = w.files(Some(facts.clone()), &[("guide.md", "## Limits\n\nAt most 14 atoms are solved.\n"), ("app.py", "LIMIT = 14\n"), ("notes.md", "14\n")]);
    let rs = repo.display().to_string();
    let db = repo.join("pw-log.jsonl").display().to_string();
    let h = kernel(json!({"db": db, "actor": "t", "op": "sync", "path": repo.join("pw-facts.json").display().to_string()}))["ok"][0].clone();
    kernel(json!({"db": db, "actor": "t", "op": "read", "h": h, "place": "guide.md::Limits", "obj": "14", "cwd": rs, "quote": "At most 14 atoms are solved."}));
    assert_eq!(kernel(json!({"db": db, "actor": "t", "op": "recheck", "cwd": rs}))["ok"]["decisions"][0]["state"], "current");
    let (r, _) = w.run(json!({}), &["--only", "repair"]);
    assert!(r.stdout == "nothing to do: every declared place can be read\n" && r.code == 0);

    // the heading is renamed, the constant is renamed: neither place is where it was declared
    write(&repo.join("guide.md"), "## Bounds\n\nAt most 14 atoms are solved.\n");
    write(&repo.join("app.py"), "MAX_ATOMS = 14\n");
    let record = read(&repo.join("pw-log.jsonl"));
    let fix = json!({"repair": {"calls": [
        ["replace_place", {"fact": "limit", "old": "guide.md::Limits", "at": "guide.md::Bounds", "value": 14, "quote": "At most 14 atoms are solved."}],
        ["replace_place", {"fact": "limit", "old": "app.py::LIMIT", "at": "app.py::MAX_ATOMS", "value": 14, "quote": "MAX_ATOMS = 14", "find": r"MAX_ATOMS = (\d+)"}],
        ["gone", {"fact": "limit", "old": "guide.md::Limits", "why": "x"}],
        ["finished", {"fact": "limit", "searched": "the guide and the code"}]]},
        "read": {"guide.md::Bounds": {"object": "14", "quote": "At most 14 atoms are solved."}, "app.py::MAX_ATOMS": {"object": "14", "quote": "MAX_ATOMS = 14"}}});
    let (r, sessions) = w.run(fix.clone(), &["--only", "repair"]);
    let out = &r.stdout;
    assert!(out.starts_with("cannot be read as declared: limit at guide.md::Limits: guide.md no longer has a part named 'Limits'\n\
                             cannot be read as declared: limit at app.py::LIMIT: "), "{}", out);
    assert!(out.contains("looking for where unreadable places went with m") && sessions[0]["job"] == "repair");
    assert_eq!(sessions[0]["replies"].as_array().unwrap()[..2], [json!({"kept": "guide.md::Limits -> guide.md::Bounds"}), json!({"kept": "app.py::LIMIT -> app.py::MAX_ATOMS"})]);
    // the agent is told which places cannot be read, and only about the facts concerned
    let prompt = st(&sessions[0], "prompt");
    assert!(prompt.contains("CANNOT BE READ: guide.md no longer has a part named 'Limits'\n      listed as: guide.md::Limits\n") && !prompt.contains("\"other\""));
    assert!(prompt.contains("      listed as: app.py::LIMIT   read by: {\"find\": \"LIMIT = (\\\\d+)\", \"as\": \"nat\"}\n"), "{}", prompt);
    assert_eq!(sessions[0]["told"].as_array().unwrap().iter().map(|f| f["name"].clone()).collect::<Vec<_>>(), [json!("limit")]);
    assert!(out.contains("the agent says the project no longer states limit at guide.md::Limits: x\n   taking a declared place away is for a person: remove it from pw-facts.json if that is so"));
    assert!(out.contains("\nplace(s) of: limit\n   keep guide.md::Bounds  (instead of guide.md::Limits)  says 14\n"));
    assert!(out.contains("   keep app.py::MAX_ATOMS  (instead of app.py::LIMIT)  says 14  (computed)\n        MAX_ATOMS = 14\n        read: {\"as\": \"nat\", \"find\": \"MAX_ATOMS = (\\\\d+)\"}\n"), "{}", out);   // the way of reading, as it would be written (#21)
    assert!(out.contains("2 of 2 proposed place(s) kept, 0 dropped, 0 not checked") && out.contains("nothing was written"));
    assert!(!out.contains("still cannot be read") && r.code == 0);
    assert!(read(&repo.join("pw-log.jsonl")) == record && serde_json::from_str::<Value>(&read(&repo.join("pw-facts.json"))).unwrap() == facts);   // (without --apply: only looked)

    let merged = json!([{"name": "limit", "type": "Nat", "places": ["guide.md::Bounds", {"at": "app.py::MAX_ATOMS", "read": {"as": "nat", "find": r"MAX_ATOMS = (\d+)"}}]},
                        facts[1]]);
    let expected = format!("{}\n", dumps_indent(&merged, 1));
    let both = BTreeSet::from([("guide.md::Bounds".to_string(), true), ("app.py::MAX_ATOMS".to_string(), true)]);
    // what was shown is written as it was shown, with no search (#21); not once a file it read has changed
    write(&repo.join("app.py"), "MAX_ATOMS = 14\n# touched\n");
    let (r, sessions) = w.run(json!({}), &["--apply-last"]);
    assert!(r.code == 2 && r.stderr.contains("app.py changed since that run") && sessions.is_empty());
    write(&repo.join("app.py"), "MAX_ATOMS = 14\n");
    let (r, sessions) = w.run(json!({}), &["--apply-last"]);
    assert!(sessions.is_empty() && r.code == 0, "{}{}", r.stdout, r.stderr);
    assert!(r.stdout.contains("kept: limit at guide.md::Bounds\nkept: limit at app.py::MAX_ATOMS\n") && r.stdout.contains("with its 2 blind reading(s) in the record; nothing was searched again"));
    assert_eq!(read(&repo.join("pw-facts.json")), expected);
    assert_eq!(proposed_readings(&repo), both);
    let check = pw_args(&["check", "--repo", &rs, "--unconfirmed", "warn"]);
    assert!(!check.stdout.contains("cannot be read as declared"));
    let (r, _) = w.run(json!({}), &["--apply-last"]);
    assert!(r.code == 2 && r.stderr.contains("there is no result of a run without --apply"));      // (taken once)

    write(&repo.join("pw-facts.json"), &dumps(&facts));
    write(&repo.join("pw-log.jsonl"), &record);
    let (r, _) = w.run(fix, &["--only", "repair", "--apply"]);
    assert!(r.stdout.contains("written to pw-facts.json; their blind readings are in the record.\nThen: pw check --record (no reader is called") && r.code == 0);
    assert_eq!(read(&repo.join("pw-facts.json")), expected);
    assert_eq!(proposed_readings(&repo), both);
    let check = pw_args(&["check", "--repo", &rs, "--unconfirmed", "warn"]);
    assert!(!check.stdout.contains("cannot be read as declared") && !check.stdout.contains("pw.discover"));

    // a place the agent cannot find again stays unreadable, and the run says so
    write(&repo.join("pw-facts.json"), &dumps(&facts));
    let (r, _) = w.run(json!({"repair": {"lines": [{"started": true}, {"gone": {"fact": "limit", "old": "app.py::LIMIT", "why": "removed"}}, {"finished": "limit"}]}}), &["--only", "repair"]);
    assert!(r.stdout.contains("nothing proposed\n") && r.code == 1);
    assert!(r.stdout.ends_with("still cannot be read as declared: limit at guide.md::Limits\nstill cannot be read as declared: limit at app.py::LIMIT\n"), "{}", r.stdout);
}

#[test]
fn test_what_a_blind_reader_confirms_is_merged_into_the_declaration() {
    // The places kept are added as pw-facts.json lists places (a name, or with its way of reading
    // and "some"); a place a reader declines is dropped, and a new thing left with one place is not
    // declared. What is written is a declaration that can be checked.
    let w = Runs::new();
    let repo = w.files(Some(json!([{"name": "limit", "type": "Nat", "places": ["guide.md::Limits"]}])), &[
        ("guide.md", "## Limits\n\nAt most 14 atoms are solved. The class is `fast`.\n\n## Names\n\nThe names are `a` and `b`.\n\n## Threshold\n\nThe threshold is 0.9.\n"),
        ("app.py", "LIMIT = 14\n\ndef run(threshold=0.9, mode=\"fast\"):\n    return threshold\n\nNAMES = [\"b\", \"a\"]\n"),
        ("notes.md", "Try `a`.\n"), ("other.md", "## Budget\n\nThe budget is 14 dollars.\n")]);
    let plan = json!({
        "further": {"calls": [
            ["add_place", {"fact": "limit", "at": "app.py::LIMIT", "value": 14, "quote": "LIMIT = 14", "find": r"LIMIT = (\d+)"}],
            ["add_place", {"fact": "limit", "at": "other.md::Budget", "value": 14, "quote": "The budget is 14 dollars."}],
            ["finished", {"fact": "limit", "searched": "everywhere"}]]},
        "new": {"calls": [
            ["new_fact", {"name": "class", "type": "String", "gloss": "the class", "places": [
                {"at": "guide.md::Limits", "value": "fast", "quote": "The class is `fast`."},
                {"at": "app.py::run", "value": "fast", "quote": r#"mode="fast""#, "find": r#"mode="(\w+)""#}]}],
            ["new_fact", {"name": "names", "type": "List String", "gloss": "the names, sorted", "places": [
                {"at": "app.py::NAMES", "value": ["a", "b"], "quote": r#"NAMES = ["b", "a"]"#, "structure": {"python": "strings"}},
                {"at": "notes.md", "value": ["a"], "quote": "Try `a`.", "some": true}]}],
            ["add_place", {"fact": "names", "at": "guide.md::Names", "value": ["a", "b"], "quote": "The names are `a` and `b`."}],
            ["new_fact", {"name": "threshold", "type": "Nat", "gloss": "the threshold, in thousandths", "places": [
                {"at": "app.py::run", "value": 900, "quote": "def run(threshold=0.9", "find": r"threshold=([0-9.]+)", "kind": "permille"},
                {"at": "guide.md::Threshold", "value": 900, "quote": "The threshold is 0.9.", "find": r"threshold is (\d+\.\d+)", "kind": "permille"}]}],
            ["finished", {"searched": "everywhere"}]]},
        "read": {"app.py::LIMIT": {"object": "14", "quote": "LIMIT = 14"},
                 "other.md::Budget": {"why": "it is about the budget"},
                 "guide.md::Limits": {"object": "\"fast\"", "quote": "The class is `fast`."},
                 "app.py::run": {"by type": {"String": {"object": "\"fast\"", "quote": r#"mode="fast""#},
                                             "Nat": {"object": "900", "quote": "def run(threshold=0.9"}}},
                 "app.py::NAMES": {"object": r#"["a", "b"]"#, "quote": r#"NAMES = ["b", "a"]"#},
                 "notes.md": {"object": r#"["a"]"#, "quote": "Try `a`."},
                 "guide.md::Names": {"object": r#"["a", "b"]"#, "quote": "The names are `a` and `b`."},
                 "guide.md::Threshold": {"why": "it is about another threshold"}},
        "follow": {"lines": [{"started": true}, {"finished": "class"}, {"finished": "names"}]}});
    let (r, sessions) = w.run(plan, &["--new", "--apply"]);
    let out = &r.stdout;
    let jobs: BTreeSet<Option<String>> = sessions.iter().map(|s| s.get("job").and_then(Value::as_str).map(String::from)).collect();
    assert_eq!(jobs, BTreeSet::from([Some("further".to_string()), Some("new".to_string()), Some("follow".to_string()), Some("same".to_string()), None]));
    let follow = sessions.iter().find(|s| s["job"] == "follow").unwrap();
    assert_eq!(follow["told"].as_array().unwrap().iter().map(|f| f["name"].clone()).collect::<Vec<_>>(), [json!("class"), json!("names")]);   // the new facts kept, as they would be declared
    assert!(out.contains("looking for further places of the new fact(s) class, names with m (one more session, at most $1; --no-follow leaves this out)"), "{}", out);
    assert!(out.contains("no further place of class, names proposed"));
    assert!(out.contains("looking for further places of declared facts, new facts with m") && !out.contains("hidden known places"));   // (one place: no control)
    let replies: Vec<Value> = sessions.iter().map(|s| getn(s, "replies")).collect();
    assert!(sessions.iter().all(|s| s.get("replies").and_then(Value::as_array).map_or(true, |rs| rs.iter().all(|x| x.get("error").is_none()))), "{:?}", replies);
    assert!(out.contains("   drop other.md::Budget  says 14\n        The budget is 14 dollars.\n        a blind reader says the place does not state this: it is about the budget\n"));
    assert!(out.contains("\nnew fact: names  (List String)\n   the names, sorted\n   keep app.py::NAMES  says [\"a\", \"b\"]  (computed)\n") && out.contains("   keep notes.md  lists in part [\"a\"]\n"));
    // the reader declines one place of a new thing: what is left of it is one place, which is not declared
    assert!(out.contains("   drop app.py::run  says 900  (computed)\n") && out.contains("; but what was kept of this thing is one place, or only places that state it in part"));
    assert!(out.contains("\nnew fact: threshold  (Nat)\n   the threshold, in thousandths\n") && out.split("new fact: threshold").nth(1).unwrap().matches("the kept places do not state the same value").count() == 1);
    assert!(out.contains("6 of 9 proposed place(s) kept, 3 dropped, 0 not checked") && r.code == 0, "{}", out);
    let written: Value = serde_json::from_str(&read(&repo.join("pw-facts.json"))).unwrap();
    assert_eq!(written, json!([
        {"name": "limit", "type": "Nat", "places": ["guide.md::Limits", {"at": "app.py::LIMIT", "read": {"as": "nat", "find": r"LIMIT = (\d+)"}}]},
        {"name": "class", "type": "String", "gloss": "the class", "places": ["guide.md::Limits", {"at": "app.py::run", "read": {"as": "string", "find": r#"mode="(\w+)""#}}]},
        {"name": "names", "type": "List String", "gloss": "the names, sorted",
         "places": [{"at": "app.py::NAMES", "read": {"python": "strings", "sort": true}}, {"at": "notes.md", "some": true}, "guide.md::Names"]}]));
    let check = pw_args(&["check", "--repo", &repo.display().to_string(), "--unconfirmed", "warn"]);
    let both = format!("{}{}", check.stdout, check.stderr);
    assert!((check.code == 0 || check.code == 1) && !both.contains("could not"), "{}", both);
}

#[test]
fn test_a_new_fact_is_looked_for_further_in_the_same_run() {
    // What --new takes is a fact with the places one search came back with: where else it is
    // stated is looked for at once, with what was kept as what is known (#24). A run that keeps
    // nothing is remembered as that, for --apply-last.
    let w = Runs::new();
    let repo = w.files(Some(json!([])), &[("a.rs", "const P: &str = \"system.function.\";\n"), ("b.py", "P = \"system.function.\"\n"),
                                          ("c.rs", "if t.starts_with(\"system.function.\") {}\n")]);
    let plan = json!({"new": {"calls": [
                          ["new_fact", {"name": "prefix", "type": "String", "gloss": "the topic prefix", "places": [
                              {"at": "a.rs", "value": "system.function.", "quote": "const P: &str = \"system.function.\";"},
                              {"at": "b.py", "value": "system.function.", "quote": "P = \"system.function.\""}]}],
                          ["finished", {"searched": "everywhere"}]]},
                      "follow": {"calls": [
                          ["add_place", {"fact": "prefix", "at": "c.rs", "value": "system.function.", "quote": "if t.starts_with(\"system.function.\") {}"}],
                          ["finished", {"fact": "prefix", "searched": "the rest"}]]},
                      "read": {"a.rs": {"object": "\"system.function.\"", "quote": "const P: &str = \"system.function.\";"},
                               "b.py": {"object": "\"system.function.\"", "quote": "P = \"system.function.\""},
                               "c.rs": {"object": "\"system.function.\"", "quote": "if t.starts_with(\"system.function.\") {}"}}});
    let (r, sessions) = w.run(plan, &["--new", "--no-patterns"]);
    let jobs: Vec<Value> = sessions.iter().filter(|s| truthy(&getn(s, "job"))).map(|s| s["job"].clone()).collect();
    assert_eq!(jobs, [json!("new"), json!("follow"), json!("same")], "{}", r.stdout);
    assert!(r.stdout.contains("\nplace(s) of: prefix\n   keep c.rs  says \"system.function.\"\n") && r.stdout.contains("1 of 1 further place(s) of the new fact(s) kept"));
    assert!(r.code == 0 && read(&repo.join("pw-facts.json")) == "[]");
    let (r, sessions) = w.run(json!({}), &["--apply-last"]);
    assert!(sessions.is_empty() && r.stdout.contains("kept: prefix at a.rs\nkept: prefix at b.py\nkept: prefix at c.rs\n"));
    let written: Value = serde_json::from_str(&read(&repo.join("pw-facts.json"))).unwrap();
    let places: Vec<Value> = written.as_array().unwrap().iter().flat_map(|f| f["places"].as_array().unwrap().clone()).collect();
    assert_eq!(places, [json!("a.rs"), json!("b.py"), json!("c.rs")]);

    let (r, _) = w.run(json!({"new": {"lines": [{"started": true}, {"finished": ""}]}}), &["--new", "--no-follow"]);
    assert!(r.stdout.contains("nothing proposed"));
    let (r, sessions) = w.run(json!({}), &["--apply-last"]);
    assert!(r.code == 0 && sessions.is_empty() && r.stdout.contains("kept no place: there is nothing to write") && r.stdout.contains("seconds ago"));
}

#[test]
fn test_what_there_is_nothing_to_do_for() {
    let w = Runs::new();
    let (r, sessions) = w.run(json!({}), &[]);
    assert_eq!(r.stdout, "No facts are declared in pw-facts.json, so there is nothing to look after. With --new the agent proposes some.\n");
    assert!(r.code == 0 && sessions.is_empty());
    let r = pw_run(&["discover", "--repo", &w.repo_s()], &env(&[("PW_CLAUDE", &w.t.j("none"))]), None);
    assert!(r.code == 2 && r.stderr.contains("the `claude` command is not on PATH"));       // before anything is paid for
    let r = pw_args(&["discover", "--only", "everything"]);
    assert!(r.code == 2 && r.stderr.contains("--only is one of repair, further, new"));
    assert!(pw_args(&["discover", "--help"]).stdout.starts_with("pw discover:"));
}

/// A pattern that reads by position or by layout is refused: a likely edit is tried on the place,
/// and the reading must not change without a word. (Each case is one the audit of three
/// repositories found: experiments/onboarding/RESULTS.md.)
#[test]
fn test_a_pattern_that_reads_by_position_or_layout_is_refused() {
    let t = Tmp::new();
    let repo = t.s();
    t.write("ci.yml", "strategy:\n  matrix:\n    node:\n      - 26\n      - 22\n    steps:\n      - run: test\n");
    t.write("doc.1", "Time metrics accept units ns, us, ms, s, min, h.\nOther text.\n");
    t.write("cfg.toml", "[package]\nversion = \"1.2.3\"\n");
    t.write("app.py", "MODES = [\n    \"fast\",\n    \"safe\",\n]\n");
    // the last entry before a line, as the lowest version: another entry after it is read instead
    let e = refused(&repo, "Nat", "ci.yml", json!(22), "- 22", json!({"find": "- (\\d+)\\n\\s+steps:"}));
    assert!(e.contains("takes the value by its position"), "{}", e);
    // units read off one physical line: wrapping it loses some
    let e = refused(&repo, "List String", "doc.1", json!(["h", "min", "ms", "ns", "s", "us"]), "accept units ns, us, ms, s, min, h.",
                    json!({"find_all": "([a-z]+)", "within": "accept units ([^\\n]*)"}));
    assert!(e.contains("depends on how the list is laid out"), "{}", e);
    // read by what names it: kept
    assert!(screen(&repo, "String", "cfg.toml", json!("1.2.3"), "version = \"1.2.3\"", json!({"find": "^version = \"([0-9.]+)\""})).is_ok());
    assert!(screen(&repo, "List String", "app.py::MODES", json!(["fast", "safe"]), "\"fast\",", json!({"find_all": "\"(\\w+)\""})).is_ok());
    // the CI job pw init wrote is this tool's own file, not a place of the project
    t.write(".github/workflows/facts.yml", "      - uses: actions/checkout@abc # v7.0.1\n");
    assert!(refused(&repo, "String", ".github/workflows/facts.yml", json!("7.0.1"), "# v7.0.1", json!({"find": "# v([0-9.]+)"})).contains("not a file of the project"));
}

/// A gloss is a specification's sentence: a name only the code knows (one the documentation never
/// mentions) is refused; a name the documentation tells its users (an environment variable) is not.
#[test]
fn test_a_gloss_says_the_rule_not_where_the_code_keeps_it() {
    let t = Tmp::new();
    t.write("README.md", "Set FORCE_COLOR to choose the level.\n");
    t.write("a.rs", "const TIME_UNITS: [&str; 2] = [\"ns\", \"s\"];\n");
    t.write("doc.md", "Units: `ns`, `s`.\n");
    let told = t.join("told.json");
    write(&told, "[]");
    let place = |at: &str, quote: &str| json!({"at": at, "value": ["ns", "s"], "quote": quote});
    let fact = |gloss: &str| ("new_fact", json!({"name": "units", "type": "List String", "gloss": gloss,
        "places": [place("a.rs", "const TIME_UNITS: [&str; 2] = [\"ns\", \"s\"];"), place("doc.md", "Units: `ns`, `s`.")]}));
    let (_, said) = find_session(&env(&[("PW_WORKDIR", &t.s()), ("PW_OUT", &t.j("out.jsonl")), ("PW_DISCOVER_FACTS", &told.display().to_string())]),
        &[fact("the entries of TIME_UNITS"), fact("the units a time may be given in, set by FORCE_COLOR"), fact("the units a time may be given in")]);
    assert!(said[0]["error"].as_str().unwrap().contains("it names TIME_UNITS, which only the code knows"), "{}", said[0]);
    assert!(said[1].get("kept").is_some() && said[2].get("error").is_some(), "{:?}", said);       // (the third is declared already)
}


#[test]
fn test_where_the_documentation_writes_a_value_is_found_by_the_value() {
    // A search reads what it chooses to; where the documentation writes the value a fact holds as,
    // that part is proposed too, and kept where a blind reader says it states the fact. A longer
    // number that has the value in it, a changelog, and a part the reader says is about something
    // else are not taken.
    let w = Runs::new();
    let facts = json!([{"name": "default timeout", "type": "String", "gloss": "how long a lock is waited for unless told otherwise",
                        "places": [{"at": "app.py::TIMEOUT", "read": {"python": "value", "as": "string"}},
                                   {"at": "config.json", "read": {"data": "timeout"}}]}]);
    let repo = w.files(Some(facts.clone()), &[
        ("app.py", "TIMEOUT = \"0.25\"\n"), ("config.json", "{\"timeout\": \"0.25\"}\n"),
        ("docs/how-to.rst", "Waiting\n=======\n\nThe lock waits 0.25 seconds by default.\n"),
        ("docs/bench.md", "# Bench\n\nThe median wait was 0.25 seconds.\n"),
        ("README.md", "# Thing\n\nVersion 10.25 is out, and 0.250 too.\n"),
        ("CHANGES.md", "# 1.0\n\nThe default became 0.25.\n")]);
    let finished = json!({"lines": [{"started": true}, {"finished": "default timeout"}]});
    let read_plan = json!({"docs/how-to.rst": {"object": "\"0.25\"", "quote": "The lock waits 0.25 seconds by default."},
                           "docs/bench.md": {"why": "a measured median, not the default"}});

    let (r, sessions) = w.run(json!({"further": finished, "read": read_plan}), &["--no-controls", "--no-values"]);
    assert!(sessions.iter().all(|s| truthy(&getn(s, "job"))) && !r.stdout.contains("by value"), "{}", r.stdout);

    let (r, _) = w.run(json!({"further": finished, "read": read_plan}), &["--no-controls", "--apply"]);
    assert!(r.stdout.contains("nothing proposed by the search") && r.stdout.contains("the documentation writes the value of a fact in 2 part(s)"), "{}{}", r.stdout, r.stderr);
    assert!(r.stdout.contains("1 of 2 place(s) found by value kept, 1 dropped, 0 not checked") && r.code == 0, "{}", r.stdout);
    let written: Value = serde_json::from_str(&read(&repo.join("pw-facts.json"))).unwrap();
    let places: Vec<Value> = written[0]["places"].as_array().unwrap().clone();
    assert_eq!(places.len(), 3);
    assert_eq!(places[2], json!("docs/how-to.rst"));
}

#[test]
fn test_a_value_read_in_thousandths_is_looked_for_as_it_is_written() {
    // A fact its places read in thousandths holds 0.05 as 50: what the documentation writes is 0.05.
    let w = Runs::new();
    let facts = json!([{"name": "default poll interval", "type": "Nat", "gloss": "seconds between attempts to take a lock, in thousandths",
                        "places": [{"at": "app.py::POLL", "read": {"python": "value", "as": "permille"}},
                                   {"at": "config.json", "read": {"data": "poll", "as": "permille"}}]}]);
    let repo = w.files(Some(facts), &[("app.py", "POLL = 0.05\n"), ("config.json", "{\"poll\": 0.05}\n"),
                                      ("docs/how-to.rst", "Polling\n=======\n\nBy default it waits 0.05 seconds between attempts.\nIt never waits 50 seconds.\n")]);
    let plan = json!({"further": {"lines": [{"started": true}, {"finished": "default poll interval"}]},
                      "read": {"docs/how-to.rst": {"object": "50", "quote": "By default it waits 0.05 seconds between attempts."}}});
    let (r, _) = w.run(plan, &["--no-controls", "--apply"]);
    assert!(r.stdout.contains("   keep docs/how-to.rst  says \"0.05\"\n        By default it waits 0.05 seconds between attempts.\n"), "{}{}", r.stdout, r.stderr);
    assert!(r.stdout.contains("1 of 1 place(s) found by value kept") && r.code == 0);
    let written: Value = serde_json::from_str(&read(&repo.join("pw-facts.json"))).unwrap();
    assert_eq!(written[0]["places"][2], json!("docs/how-to.rst"));
}

#[test]
fn test_documentation_the_search_reported_nothing_from_is_read_by_one_more_session() {
    // The search for new facts reads what it chooses to. A documentation file that neither a
    // declared place nor anything it proposed is in is read by one more session, which reports
    // the places it states, of the facts known or of new ones. A licence, a changelog and a file
    // too short to state a rule are not given to it.
    let w = Runs::new();
    let words = "It is used by many people for many things. ".repeat(10);
    let repo = w.files(Some(json!([])), &[
        ("app.py", "POLL = 0.05\n"), ("README.md", "# Thing\n\nIt polls every 0.05 seconds.\n"),
        ("docs/guide.md", &format!("# Guide\n\n{}\n\n## Polling\n\nThe lock waits 0.05 seconds between attempts.\n", words)),
        ("LICENSE.md", &format!("# Licence\n\n{}\n", words)), ("CHANGES.md", &format!("# 1.0\n\n{}\n", words)), ("docs/short.md", "# Short\n\nHi.\n")]);
    let poll = json!({"name": "poll interval", "type": "String", "gloss": "seconds between attempts to take a lock", "places": [
        {"at": "app.py", "value": "\"0.05\"", "quote": "POLL = 0.05"}, {"at": "README.md", "value": "\"0.05\"", "quote": "It polls every 0.05 seconds."}]});
    let plan = json!({
        "new": {"calls": [["new_fact", poll], ["finished", {"searched": "the README and the code"}]]},
        "cover": {"calls": [["add_place", {"fact": "poll interval", "at": "docs/guide.md::Polling", "value": "\"0.05\"", "quote": "The lock waits 0.05 seconds between attempts."}],
                            ["finished", {"searched": "docs/guide.md"}]]},
        "follow": {"lines": [{"started": true}, {"finished": "poll interval"}]},
        "read": {"app.py": {"object": "\"0.05\"", "quote": "POLL = 0.05"}, "README.md": {"object": "\"0.05\"", "quote": "It polls every 0.05 seconds."},
                 "docs/guide.md::Polling": {"object": "\"0.05\"", "quote": "The lock waits 0.05 seconds between attempts."}}});
    let (r, sessions) = w.run(plan.clone(), &["--new", "--apply"]);
    let cover: Vec<&Value> = sessions.iter().filter(|s| s["job"] == "cover").collect();
    assert_eq!(cover.len(), 1, "{}", r.stdout);
    let prompt = st(cover[0], "prompt");
    assert!(prompt.contains("- docs/guide.md (") && !prompt.contains("LICENSE") && !prompt.contains("CHANGES") && !prompt.contains("short.md") && !prompt.contains("- README.md"), "{}", prompt);
    assert!(prompt.contains("\"poll interval\" (type String): seconds between attempts to take a lock"), "{}\n----\n{}", prompt, serde_json::to_string(&sessions.iter().map(|s| s.get("replies").cloned()).collect::<Vec<_>>()).unwrap());
    assert!(r.stdout.contains("the search reported nothing from 1 documentation file(s): docs/guide.md") && r.stdout.contains("1 of 1 place(s) proposed from those files kept"), "{}", r.stdout);
    let written: Value = serde_json::from_str(&read(&repo.join("pw-facts.json"))).unwrap();
    assert_eq!(written[0]["places"], json!(["app.py", "README.md", "docs/guide.md::Polling"]));

    // nothing left unread, or --no-cover: no such session
    write(&repo.join("pw-facts.json"), "[]");
    let (_, sessions) = w.run(plan, &["--new", "--no-cover"]);
    assert!(sessions.iter().all(|s| s["job"] != "cover"));
}

#[test]
fn a_new_fact_read_only_by_readers_is_given_a_place_a_way_of_reading_reads() {
    // What readers alone read stands only where a person confirms it or a second model reads the
    // same: for a new fact none of whose places has a way of reading, one more session looks for a
    // place a pattern or a structure reads, and only what has one is taken.
    let w = Runs::new();
    let repo = w.files(Some(json!([])), &[
        ("README.md", "# Thing\n\n## Modes\n\nIt runs in `fast` or `slow` mode.\n"), ("docs/guide.md", "# Guide\n\nPick a mode: slow, or fast.\n"),
        ("app.py", "MODES = [\"fast\", \"slow\"]\n")]);
    let modes = json!({"name": "modes", "type": "List String", "gloss": "the modes it runs in", "places": [
        {"at": "README.md::Modes", "value": ["fast", "slow"], "quote": "It runs in `fast` or `slow` mode."},
        {"at": "docs/guide.md", "value": ["slow", "fast"], "quote": "Pick a mode: slow, or fast."}]});
    let plan = json!({
        "new": {"calls": [["new_fact", modes], ["finished", {"searched": "the docs"}]]},
        "follow": {"lines": [{"started": true}, {"finished": "modes"}]},
        "reading": {"calls": [
            ["add_place", {"fact": "modes", "at": "app.py::MODES", "value": ["fast", "slow"], "quote": "MODES = [\"fast\", \"slow\"]", "structure": {"python": "strings"}}],
            ["finished", {"fact": "modes", "searched": "the code"}]]},
        "read": {"README.md::Modes": {"object": "[\"fast\", \"slow\"]", "quote": "It runs in `fast` or `slow` mode."},
                 "docs/guide.md": {"object": "[\"slow\", \"fast\"]", "quote": "Pick a mode: slow, or fast."},
                 "app.py::MODES": {"object": "[\"fast\", \"slow\"]", "quote": "MODES = [\"fast\", \"slow\"]"}}});
    let (r, sessions) = w.run(plan.clone(), &["--new", "--apply", "--no-cover"]);
    assert_eq!(sessions.iter().filter(|s| s["job"] == "reading").count(), 1, "{}", r.stdout);
    assert!(r.stdout.contains("the new fact(s) modes are read only by readers") && r.stdout.contains("1 of 1 place(s) with a way of reading kept"), "{}", serde_json::to_string(&sessions.iter().filter(|s| s["job"] == "reading").map(|s| s.get("replies").cloned()).collect::<Vec<_>>()).unwrap());
    let written: Value = serde_json::from_str(&read(&repo.join("pw-facts.json"))).unwrap();
    assert_eq!(written[0]["places"][2], json!({"at": "app.py::MODES", "read": {"python": "strings", "sort": true}}));

    // the readings of the documentation were taken before a way of reading sorted the list: they
    // are compared sorted all the same, and the fact holds
    let check = pw_args(&["check", "--repo", &repo.display().to_string(), "--unconfirmed", "warn"]);
    assert!(check.stdout.contains("fact: modes") && !check.stdout.contains("FAIL"), "{}{}", check.stdout, check.stderr);

    // a fact with a computed place already, or --no-patterns: no such session
    write(&repo.join("pw-facts.json"), "[]");
    let (_, sessions) = w.run(plan.clone(), &["--new", "--no-cover", "--no-patterns"]);
    assert!(sessions.iter().all(|s| s["job"] != "reading"));

    // a place that reads the names as the code spells them, not as users write them, would make
    // the fact fail: it is not kept, whichever step proposed it
    write(&repo.join("pw-facts.json"), "[]");
    write(&repo.join("app.py"), "MODES = [\"Fast\", \"Slow\"]\n");
    let mut other = plan;
    other["reading"]["calls"][0][1]["quote"] = json!("MODES = [\"Fast\", \"Slow\"]");
    other["reading"]["calls"][0][1]["value"] = json!(["Fast", "Slow"]);
    other["read"]["app.py::MODES"] = json!({"object": "[\"Fast\", \"Slow\"]", "quote": "MODES = [\"Fast\", \"Slow\"]"});
    let (r, _) = w.run(other, &["--new", "--apply", "--no-cover"]);
    assert!(r.stdout.contains("not kept: modes at app.py::MODES: it reads [\"Fast\", \"Slow\"], the other places write [\"fast\", \"slow\"]"), "{}", r.stdout);
    let written: Value = serde_json::from_str(&read(&repo.join("pw-facts.json"))).unwrap();
    assert!(list_has_no(&written[0]["places"], "app.py::MODES"), "{}", written);
}

#[test]
fn a_place_spelling_names_otherwise_is_taken_with_how_users_write_them() {
    // The code spells the modes Fast and Slow, the documentation fast and slow: a way of reading
    // that says so ("spell": "lower") reads them as users write them, the blind reader's reading
    // of the code (Fast, Slow) counts as the same, and the fact holds.
    let w = Runs::new();
    let repo = w.files(Some(json!([])), &[
        ("README.md", "# Thing\n\n## Modes\n\nIt runs in `fast` or `slow` mode.\n"), ("docs/guide.md", "# Guide\n\nPick a mode: fast, or slow.\n"),
        ("app.py", "MODES = [\"Fast\", \"Slow\"]\n")]);
    let modes = json!({"name": "modes", "type": "List String", "gloss": "the modes it runs in", "places": [
        {"at": "README.md::Modes", "value": ["fast", "slow"], "quote": "It runs in `fast` or `slow` mode."},
        {"at": "docs/guide.md", "value": ["fast", "slow"], "quote": "Pick a mode: fast, or slow."}]});
    let plan = json!({
        "new": {"calls": [["new_fact", modes], ["finished", {"searched": "the docs"}]]},
        "follow": {"lines": [{"started": true}, {"finished": "modes"}]},
        "reading": {"calls": [
            ["add_place", {"fact": "modes", "at": "app.py::MODES", "value": ["fast", "slow"], "quote": "MODES = [\"Fast\", \"Slow\"]",
                           "structure": {"python": "strings"}, "spell": "lower"}],
            ["finished", {"fact": "modes", "searched": "the code"}]]},
        "read": {"README.md::Modes": {"object": "[\"fast\", \"slow\"]", "quote": "It runs in `fast` or `slow` mode."},
                 "docs/guide.md": {"object": "[\"fast\", \"slow\"]", "quote": "Pick a mode: fast, or slow."},
                 "app.py::MODES": {"object": "[\"Fast\", \"Slow\"]", "quote": "MODES = [\"Fast\", \"Slow\"]"}}});
    let (r, _) = w.run(plan, &["--new", "--apply", "--no-cover"]);
    assert!(r.stdout.contains("1 of 1 place(s) with a way of reading kept") && !r.stdout.contains("not kept"), "{}", r.stdout);
    let written: Value = serde_json::from_str(&read(&repo.join("pw-facts.json"))).unwrap();
    assert_eq!(written[0]["places"][2], json!({"at": "app.py::MODES", "read": {"python": "strings", "spell": "lower", "sort": true}}));
    let check = pw_args(&["check", "--repo", &repo.display().to_string(), "--unconfirmed", "warn"]);
    assert!(check.stdout.contains("current         H:") && !check.stdout.contains("violated") && !check.stdout.contains("not what its way of reading computes"), "{}{}", check.stdout, check.stderr);
}

#[test]
fn a_place_writing_the_same_value_for_another_thing_is_not_kept() {
    // Read alone, a place that uses the same exit status for another condition reads as the fact.
    // Side by side with the others, one more session says so, and it is not kept; a new fact left
    // in one place is not kept either. A declared place it names is left for a person.
    let w = Runs::new();
    let repo = w.files(Some(json!([])), &[
        ("README.md", "# Thing\n\n## Fork\n\nA child forked while a lock is held exits with status 70.\n"),
        ("fork.py", "HELD_FORK_STATUS = 70\n"), ("db.py", "TRANSACTION_FORK_STATUS = 70\n"),
        ("docs/limits.md", "# Limits\n\nAt most 1024 claims.\n"), ("claims.py", "RECORD_LIMIT = 1024  # bytes read of a record\n")]);
    let status = json!({"name": "exit status", "type": "Nat", "gloss": "the exit status of a child forked while a lock is held", "places": [
        {"at": "README.md::Fork", "value": 70, "quote": "A child forked while a lock is held exits with status 70."},
        {"at": "fork.py::HELD_FORK_STATUS", "value": 70, "quote": "HELD_FORK_STATUS = 70", "structure": {"python": "value", "as": "nat"}},
        {"at": "db.py::TRANSACTION_FORK_STATUS", "value": 70, "quote": "TRANSACTION_FORK_STATUS = 70", "structure": {"python": "value", "as": "nat"}}]});
    let claims = json!({"name": "claim limit", "type": "Nat", "gloss": "the most claims held at once", "places": [
        {"at": "docs/limits.md", "value": 1024, "quote": "At most 1024 claims."},
        {"at": "claims.py::RECORD_LIMIT", "value": 1024, "quote": "RECORD_LIMIT = 1024", "structure": {"python": "value", "as": "nat"}}]});
    let plan = json!({
        "new": {"calls": [["new_fact", status], ["new_fact", claims], ["finished", {"searched": "all"}]]},
        "follow": {"lines": [{"started": true}, {"finished": "exit status"}, {"finished": "claim limit"}]},
        "same": {"calls": [
            ["not_this_rule", {"fact": "exit status", "at": "db.py::TRANSACTION_FORK_STATUS", "why": "70 is the exit status when the child forks inside a database transaction"}],
            ["not_this_rule", {"fact": "claim limit", "at": "claims.py::RECORD_LIMIT", "why": "1024 is how many bytes of a record are read"}],
            ["finished", {"fact": "exit status", "searched": "both"}], ["finished", {"fact": "claim limit", "searched": "both"}]]},
        "read": {"README.md::Fork": {"object": "70", "quote": "A child forked while a lock is held exits with status 70."},
                 "fork.py::HELD_FORK_STATUS": {"object": "70", "quote": "HELD_FORK_STATUS = 70"}, "db.py::TRANSACTION_FORK_STATUS": {"object": "70", "quote": "TRANSACTION_FORK_STATUS = 70"},
                 "docs/limits.md": {"object": "1024", "quote": "At most 1024 claims."}, "claims.py::RECORD_LIMIT": {"object": "1024", "quote": "RECORD_LIMIT = 1024"}}});
    let (r, sessions) = w.run(plan.clone(), &["--new", "--apply", "--no-cover", "--no-values"]);
    let same = sessions.iter().find(|s| s["job"] == "same").unwrap_or_else(|| panic!("{}", serde_json::to_string(&sessions.iter().map(|s| s.get("replies").cloned()).collect::<Vec<_>>()).unwrap()));
    assert_eq!(same["told"].as_array().unwrap().len(), 2);
    assert!(r.stdout.contains("not kept: exit status at db.py::TRANSACTION_FORK_STATUS: it writes the value for another thing: 70 is the exit status when the child forks inside a database transaction"), "{}", r.stdout);
    assert!(r.stdout.contains("not kept: the new fact claim limit: what is left of it is not stated in two places") && r.stdout.contains("2 place(s) dropped"), "{}", r.stdout);
    let written: Value = serde_json::from_str(&read(&repo.join("pw-facts.json"))).unwrap();
    assert_eq!(written.as_array().unwrap().len(), 1);
    assert_eq!(written[0]["places"].as_array().unwrap().iter().map(|p| p.get("at").cloned().unwrap_or(p.clone())).collect::<Vec<_>>(), [json!("README.md::Fork"), json!("fork.py::HELD_FORK_STATUS")]);

    // a declared place it names is for a person; --no-same leaves the session out
    let (r, _) = w.run(with(&plan, json!({"new": {"calls": [["finished", {"searched": "all"}]]},
        "further": {"calls": [["add_place", {"fact": "exit status", "at": "db.py::TRANSACTION_FORK_STATUS", "value": 70, "quote": "TRANSACTION_FORK_STATUS = 70", "structure": {"python": "value", "as": "nat"}}],
                              ["finished", {"fact": "exit status", "searched": "all"}]]},
        "same": {"calls": [["not_this_rule", {"fact": "exit status", "at": "fork.py::HELD_FORK_STATUS", "why": "another path"}], ["finished", {"fact": "exit status", "searched": "all"}]]}})),
        &["--new", "--no-cover", "--no-values", "--no-controls"]);
    assert!(r.stdout.contains("a declared place of exit status may write the same value for another thing: fork.py::HELD_FORK_STATUS (another path)"), "{}", r.stdout);
    let (_, sessions) = w.run(plan.clone(), &["--new", "--no-cover", "--no-values", "--no-same"]);
    assert!(sessions.iter().all(|s| s["job"] != "same"));

    // --only same: the declared facts' places side by side, said and nothing written
    let w = Runs::new();
    let declared = json!([{"name": "exit status", "type": "Nat", "places": ["README.md::Fork",
                              {"at": "fork.py::HELD_FORK_STATUS", "structure": {"python": "value", "as": "nat"}},
                              {"at": "db.py::TRANSACTION_FORK_STATUS", "structure": {"python": "value", "as": "nat"}}]},
                          {"name": "one place", "type": "Nat", "places": ["docs/limits.md"]}]);
    let repo = w.files(Some(declared.clone()), &[
        ("README.md", "# Thing\n\n## Fork\n\nA child forked while a lock is held exits with status 70.\n"),
        ("fork.py", "HELD_FORK_STATUS = 70\n"), ("db.py", "TRANSACTION_FORK_STATUS = 70\n"), ("docs/limits.md", "# Limits\n\nAt most 1024 claims.\n")]);
    let before = read(&repo.join("pw-facts.json"));
    let (r, sessions) = w.run(plan, &["--only", "same"]);
    assert_eq!(sessions.len(), 1);
    assert_eq!(sessions[0]["job"], "same");
    assert_eq!(sessions[0]["told"].as_array().unwrap().iter().map(|f| f["name"].clone()).collect::<Vec<_>>(), [json!("exit status")]);
    assert!(r.stdout.contains("exit status at db.py::TRANSACTION_FORK_STATUS: it may write the value for another thing: 70 is the exit status when the child forks inside a database transaction")
            && r.stdout.contains("1 place(s) named: the agent said it looked at every one of the 1 fact(s) and their 3 place(s)"), "{}", r.stdout);
    let (r, _) = w.run(with(&json!({}), json!({"same": {"lines": [{"started": true}, {"finished": "exit status"}]}})), &["--only", "same"]);
    assert!(r.stdout.contains("0 place(s) named: the agent said it looked at every one of the 1 fact(s) and their 3 place(s), and found none"), "{}", r.stdout);
    let (r, _) = w.run(with(&json!({}), json!({"same": {"lines": [{"started": true}]}})), &["--only", "same"]);
    assert!(r.stdout.contains("INCOMPLETE") && r.stdout.contains("0 place(s) named: NOT every fact was looked at"), "{}", r.stdout);
    assert_eq!(read(&repo.join("pw-facts.json")), before);
}

fn list_has_no(places: &Value, at: &str) -> bool {
    places.as_array().unwrap().iter().all(|p| p.as_str() != Some(at) && p.get("at").and_then(Value::as_str) != Some(at))
}
