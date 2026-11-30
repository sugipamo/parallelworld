//! The executable is the kernel: it judges, it keeps the record, it runs Lean. These tests are
//! about what it shows from outside: the check, the readers' tools over MCP, a person's
//! confirmation, what it does with a place's text, what it says when a check cannot be made.
mod common;
use common::*;
use serde_json::{json, Value};
use std::path::Path;

fn declare(dir: &Path, facts: &Value, files: &[(&str, &str)]) -> String {
    for (name, text) in files {
        write(&dir.join(name), text);
    }
    write(&dir.join("pw-facts.json"), &dumps(facts));
    dir.display().to_string()
}

fn check(repo: &str, args: &[&str], env: &Env) -> Out {
    let mut all = vec!["check", "--repo", repo];
    all.extend_from_slice(args);
    pw_run(&all, env, None)
}

fn limit() -> Value {
    json!({"name": "limit", "type": "Nat", "places": [{"at": "k.py::LIMIT", "read": {"python": "value", "as": "nat"}},
                                                      {"at": "doc.md::Limits", "read": {"find": r"most (\d+)", "as": "nat"}}]})
}

fn modes() -> Value {
    json!({"name": "modes", "type": "List String", "places": [{"at": "k.py::MODES", "read": {"python": "keys", "sort": true}},
                                                             {"at": "cfg.toml", "read": {"data": "mode.*.name", "sort": true}},
                                                             {"at": "doc.md::Modes", "read": {"find_all": "`(\\w+)`", "sort": true}, "some": true}]})
}

const FILES: [(&str, &str); 3] = [("k.py", "LIMIT = 14\nMODES = {'fast': 1,\n         \"safe\": 2}\n"), ("doc.md", "## Limits\n\nAt most 14.\n\n## Modes\n\n`fast`\n"),
                                  ("cfg.toml", "[[mode]]\nname = \"fast\"\n\n[[mode]]\nname = \"safe\"\n")];

fn root_s() -> String {
    root().display().to_string()
}

// ---- reading a place, and what is done with its text ----------------------------------------------

#[test]
fn test_this_repositorys_places_are_read() {
    let facts: Value = serde_json::from_str(&read(&root().join("pw-facts.json"))).unwrap();
    let places: Vec<Value> = facts.as_array().unwrap().iter().flat_map(|f| f["places"].as_array().unwrap().clone())
        .filter(|p| p.is_object() && p.get("read").is_some()).collect();
    assert!(places.len() >= 10);
    for p in places {
        let at = st(&p, "at");
        let v = compute(&reader(&p["read"], at).unwrap(), &locate(at, &root_s()).unwrap()).unwrap();
        assert!(truthy(&v), "{}", at);
    }
}

#[test]
fn test_a_value_is_written_back_only_where_it_reads_back() {
    let rd = pat().find(r"LIMIT = (\d+)").kind("nat").build();
    assert_eq!(write_pattern(&rd, "LIMIT = 14\nOTHER = 14\n", "15").unwrap(), "LIMIT = 15\nOTHER = 14\n");
    assert_eq!(write_pattern(&pat().find(r"ratio: ([0-9.]+)").kind("permille").build(), "ratio: 0.85\n", "900").unwrap(), "ratio: 0.9\n");
    for (text, term) in [("LIMIT = 14\nLIMIT = 3\n", "15"), ("LIMIT = 14\n", "\"x\"")] {
        kerr(write_pattern(&rd, text, term));
    }
    kerr_m(write_pattern(&pat().find_all(r"(\d+)").build(), "1 2", "[3]"), "only a single value");
}

#[test]
fn test_what_a_reader_is_shown() {
    // A long place: the lines its way of reading looks at. A small one: what surrounds it, in
    // characters, whatever the script (Python's version cut after it by bytes).
    let t = Tmp::new();
    let text = format!("{}MODES = [\"a\", \"b\"]\n{}", "x\n".repeat(2000), "y\n".repeat(2000));
    let rd = pat().find_all(r#""(\w+)""#).within(json!(r"MODES = \[([^\]]*)\]")).build();
    assert!(excerpt(&rd, &text).as_deref() == Some("MODES = [\"a\", \"b\"]\n") && excerpt(&rd, "short").is_none());
    t.write("doc.md", "# 設定\n\n## 上限 🚀\n\n最大 14。\n\n## 次\n\n説明。\n");
    let around = context("doc.md::上限 🚀", &t.s());
    assert_eq!(around.as_deref(), Some("# 設定\n\n## 上限 🚀\n\n最大 14。\n\n## 次\n\n説明。\n"), "{:?}", around);
}

#[test]
fn test_measured_bounds_are_exact() {
    // The bounds a reader's measurement allows decide whether its readings count: to machine precision.
    let (lo, hi) = interval(27, 27);
    assert!((lo - 0.025f64.powf(1.0 / 27.0)).abs() < 1e-12 && hi == 1.0);          // Beta(27, 1): the bound has a closed form
    let (lo, hi) = interval(0, 40);
    assert!(lo == 0.0 && (hi - (1.0 - 0.025f64.powf(1.0 / 40.0))).abs() < 1e-12);
}

// ---- the check -------------------------------------------------------------------------------------

#[test]
fn test_this_repository() {
    let _turn = lean_turn();
    let r = check(&root_s(), &["--json"], &vec![]);
    let out: Value = serde_json::from_str(&r.stdout).unwrap_or_else(|_| panic!("{}", r.stdout));
    let tail: String = r.stdout.chars().rev().take(500).collect::<Vec<_>>().into_iter().rev().collect();
    assert!(r.code == 0 && out["decisions"].as_array().unwrap().iter().all(|d| d["state"] == "current"), "{}", tail);
    assert_eq!(check(&root_s(), &["--needs-lean"], &vec![]).stdout, "yes\n");          // (it declares a definition)
    if lake().is_some() {
        let r = check(&root_s(), &["--verify"], &vec![]);
        assert!(r.code == 0 && r.stdout.contains(" refused") && r.stdout.trim().ends_with("0 refused"), "{}", r.stdout);
    } else {
        println!("test_this_repository: --verify skipped, Lean not installed (set PW_LAKE)");
    }
}

#[test]
fn test_a_declaration_that_cannot_be_used() {
    let t = Tmp::new();
    let twice = dumps(&json!([{"name": "x", "type": "Nat", "places": ["a"]}, {"name": "x", "type": "Nat", "places": ["a"]}]));
    let valued = dumps(&json!([{"name": "x", "type": "Nat", "places": ["a"], "value": 1}]));
    for text in ["[{", r#"{"name": "x"}"#, r#"[{"name": "x", "places": ["a"]}]"#, r#"[{"name": "x", "type": "Nat", "place": ["a"]}]"#,
                 twice.as_str(), r#"[{"name": "x", "type": "Nat", "places": [{"at": "a", "reader": 1}]}]"#, valued.as_str()] {
        t.write("pw-facts.json", text);
        let r = check(&t.s(), &[], &vec![]);
        assert!(r.code == 2 && r.stderr.starts_with("pw: ") && r.stdout.is_empty(), "{} {}", text, r.stderr);
    }
    std::fs::remove_file(t.join("pw-facts.json")).unwrap();
    let r = check(&t.s(), &[], &vec![]);
    assert!(r.code == 2 && r.stderr.contains("nothing is declared here"));
}

#[test]
fn test_what_is_wrong_is_said_in_a_line() {
    // A key nobody reads, and a record cut off in the middle of a line: said in a line, naming the project's record.
    let t = Tmp::new();
    let r = check(&declare(t.path(), &json!([with(&limit(), json!({"glos": "x"}))]), &FILES), &[], &vec![]);
    assert!(r.code == 2 && r.stderr.contains("unknown keys ['glos']"));
    let repo = declare(t.path(), &json!([limit()]), &FILES);
    t.write("pw-log.jsonl", "{\"type\": \"withdraw\", \"h\": \"H:1\", \"justification\": \"x\"}\n{\"type\": \"rea");
    let r = check(&repo, &[], &vec![]);
    assert!(r.code == 2 && r.stderr.starts_with(&format!("pw: {}/pw-log.jsonl, line 2: not a readable event", t.s())), "{}", r.stderr);
}

#[test]
fn test_without_lean_what_needs_it_is_not_checked() {
    // Where Lean is needed and is not there, nothing is judged; what is written out is still compared as written.
    let t = Tmp::new();
    let no = env(&[("PW_LAKE", &t.j("no-lake"))]);
    let count = json!({"name": "count", "type": "Nat", "defined": {"from": ["limit"], "as": "fun n => n"}, "places": [limit()["places"][1]]});
    let r = check(&declare(t.path(), &json!([limit(), count]), &FILES), &[], &no);
    assert!(r.code == 2 && r.stderr.contains("Lean") && r.stdout.is_empty());
    let r = check(&declare(t.path(), &json!([limit()]), &FILES), &["--verify", "--unconfirmed", "warn"], &no);
    assert!(r.code == 0 && r.stdout.contains("not run again: Lean (lake) is not installed") && r.stdout.contains("nothing declared needs Lean"), "{}", r.stdout);
}

#[test]
fn test_checking_writes_nothing_and_recording_writes_once() {
    let t = Tmp::new();
    let repo = declare(t.path(), &json!([limit(), modes()]), &FILES);
    let log = t.join("pw-log.jsonl");
    check(&repo, &["--unconfirmed", "warn"], &vec![]);
    assert!(!log.exists());
    check(&repo, &["--record", "--unconfirmed", "warn"], &vec![]);
    let text = read(&log);
    let lines: Vec<&str> = text.lines().collect();
    let events: Vec<Value> = lines.iter().map(|l| serde_json::from_str(l).unwrap()).collect();
    assert!(events.iter().filter(|e| e["type"] == "claim").count() == 2 && events.iter().all(|e| e["actor"] == "check"));
    for (line, e) in lines.iter().zip(&events) {
        assert_eq!(*line, dumps_raw(e));                                                 // written as JSON lines, Python's spacing
    }
    check(&repo, &["--record", "--unconfirmed", "warn"], &vec![]);
    assert_eq!(read(&log), text);                                                        // nothing new to say
}

// ---- a person's confirmation --------------------------------------------------------------------

#[test]
fn test_confirming() {
    // A person confirms and rejects readings; the same person cannot say both; listing writes nothing.
    let t = Tmp::new();
    let repo = declare(t.path(), &json!([with(&limit(), json!({"places": [limit()["places"][0], "doc.md::Limits"]}))]), &FILES);
    let k = Kernel::new(&t.j("pw-log.jsonl")).by("reader");
    k.sync_facts(&t.j("pw-facts.json")).unwrap();
    let m = k.read_place(&k.first_fact(), "doc.md::Limits", Some("14"), &repo, Some("At most 14.")).unwrap()["m"].as_str().unwrap().to_string();
    let confirm = |a: &[&str]| { let mut all = vec!["confirm", "--repo", repo.as_str()]; all.extend_from_slice(a); pw_args(&all) };
    let before = t.read("pw-log.jsonl");
    let r = confirm(&[]);
    assert!(r.code == 0 && r.stdout.contains(&m) && r.stdout.contains("because it says: At most 14."));
    assert_eq!(t.read("pw-log.jsonl"), before);
    assert_eq!(confirm(&["--who", "ann", &m]).stdout, format!("confirmed {}\n", m));
    let e: Value = serde_json::from_str(t.read("pw-log.jsonl").lines().last().unwrap()).unwrap();
    assert!(e["type"] == "observe" && e["actor"] == "ann" && e["target"] == json!(m) && e["outcome"] == "confirmed");
    assert!(confirm(&["--who", "ann", &m]).code == 0 && t.read("pw-log.jsonl").matches("\"observe\"").count() == 1);   // said again: nothing new
    let r = confirm(&["--who", "ann", "--reject", &m]);
    assert!(r.code == 2 && r.stderr.contains("already recorded this reading as confirmed"));
    assert_eq!(confirm(&["--who", "ann", "M:nothing"]).code, 2);
    assert!(confirm(&[]).stdout.contains("0 reading(s) nobody has confirmed"));
}

// ---- what a reader can say, through the MCP server -----------------------------------------------

/// Start `pw mcp`, initialize, make the calls; what each said back.
fn mcp_session(env: &Env, calls: &[(&str, Value)]) -> Vec<Value> {
    let replies = mcp(env, calls);
    assert_eq!(replies["0"]["result"]["serverInfo"]["name"], "pw");
    let tools: Vec<Value> = replies["1"]["result"]["tools"].as_array().unwrap().iter().map(|t| t["name"].clone()).collect();
    assert_eq!(tools, [json!("read_place"), json!("not_stated")]);
    said(&replies, calls.len())
}

#[test]
fn test_what_a_reader_says() {
    // read_place and not_stated over MCP: what is taken, what is refused and why, and what is recorded.
    let t = Tmp::new();
    let facts = json!([{"name": "limit", "type": "Nat", "places": ["doc.md::Limits", limit()["places"][0]]},
                       {"name": "modes", "type": "List String", "places": ["doc.md::Modes", {"at": "notes.md", "some": true}]}]);
    let mut files = FILES.to_vec();
    files.push(("notes.md", "Try `fast`.\n"));
    let repo = declare(t.path(), &facts, &files);
    let k = Kernel::new(&t.j("pw-log.jsonl"));
    k.sync_facts(&t.j("pw-facts.json")).unwrap();
    let (l, m) = (k.fact_named("limit"), k.fact_named("modes"));
    let calls = [("read_place", json!({"h": l, "place": "doc.md::Limits", "object": "14", "quote": "At most 14."})),
                 ("read_place", json!({"h": l, "place": "doc.md::Limits", "object": "14", "quote": "At most 14."})),         // the same again: nothing new
                 ("read_place", json!({"h": l, "place": "doc.md::Limits", "object": "15", "quote": "At most 15."})),         // not in the place
                 ("read_place", json!({"h": l, "place": "doc.md::Limits", "object": "7 + 7", "quote": "At most 14."})),      // not written out
                 ("read_place", json!({"h": l, "place": "doc.md::Limits", "object": "14 #", "quote": "At most 14."})),       // not Lean we take
                 ("read_place", json!({"h": l, "place": "doc.md::Nothing", "object": "14", "quote": "x"})),                  // not a place of the fact
                 ("read_place", json!({"h": "H:nothing", "place": "doc.md::Limits", "object": "14", "quote": "x"})),
                 ("read_place", json!({"h": m, "place": "notes.md", "object": "[\"fast\"]", "quote": "Try `fast`."})),
                 ("not_stated", json!({"h": l, "place": "k.py::LIMIT", "why": "  it is   the code  "})),
                 ("not_stated", json!({"h": l, "place": "k.py::LIMIT", "why": " "}))];
    let db = t.j("pw-log.jsonl");
    let said = mcp_session(&env(&[("PW_DB", &db), ("PW_AGENT", "reader"), ("PW_WORKDIR", &repo), ("PW_BLIND", "1"),
                                  ("PW_MODEL", "claude-opus-5-5"), ("PW_INSTRUCTIONS", "given-these")]), &calls);
    assert!(said[0] == said[1] && said[0]["read as"] == "14" && st(&said[0], "m").starts_with("M:"));
    let kinds: Vec<String> = said[2..7].iter().map(|x| x.get("error").and_then(Value::as_str).unwrap_or("").split(':').next().unwrap().to_string()).collect();
    assert_eq!(kinds, ["KernelError", "KernelError", "GateError", "KernelError", "KernelError"]);
    assert!(st(&said[2], "error").contains("the quote is not in the place") && st(&said[3], "error").contains("state the value itself")
            && st(&said[4], "error").contains("forbidden token"));
    assert!(said[8] == json!({"declined": "k.py::LIMIT"}) && st(&said[9], "error").contains("say what the place is about"));
    let events: Vec<Value> = t.read("pw-log.jsonl").lines().filter(|x| !x.contains("\"claim\"")).map(|x| serde_json::from_str(x).unwrap()).collect();
    assert_eq!(events.iter().map(|e| e["type"].clone()).collect::<Vec<_>>(), [json!("reading"), json!("reading"), json!("decline")]);
    let (first, part, no) = (&events[0], &events[1], &events[2]);
    assert!(first["actor"] == "reader" && first["blind"] == true && first["model"] == "claude-opus-5-5" && first["instructions"] == "given-these"
            && first["literal"] == true && first["anchor"] == true, "{}", first);
    assert!(part["anchor"] == false && part["asked"] != first["asked"]);                 // a place that states some entries is asked another question
    assert_eq!(no["why"], "it is the code");
    // without being told, the server records the instructions this build has: pw/reader.txt
    mcp_session(&env(&[("PW_DB", &db), ("PW_AGENT", "reader-2"), ("PW_WORKDIR", &repo), ("PW_BLIND", "1"), ("PW_MODEL", "claude-opus-5-5")]), &calls[..1]);
    let last: Value = serde_json::from_str(t.read("pw-log.jsonl").lines().last().unwrap()).unwrap();
    assert_eq!(last["instructions"], json!(instructions()));
}

// ---- ways of reading by structure: Markdown tables, YAML, Rust ------------------------------------

#[test]
fn test_a_markdown_table_is_read_by_its_columns() {
    let text = "## Modes\n\nSome prose with `fast` in it.\n\n| Mode | Limit | Notes |\n|:-----|------:|-------|\n\
                | `fast` | 14 | the default \\| quick |\n|  safe  |  3 |  |\n\n```\n| Mode |\n|---|\n| fake |\n```\n";
    let rd = |r: &str, kw: Value| read_off(with(&json!({"table": r}), kw), "doc.md::Modes", text);
    assert!(rd("Mode", json!({})).unwrap() == r#"["fast", "safe"]"# && rd("Mode", json!({"sort": true})).unwrap() == r#"["fast", "safe"]"#);
    assert!(rd("Limit", json!({"row": "safe", "as": "nat"})).unwrap() == "3" && rd("Notes", json!({"row": "fast"})).unwrap() == r#""the default | quick""#);
    let realigned = text.replace("| `fast` | 14 |", "|`fast`|14|").replace("|:-----|------:|", "|---|---|");
    assert_eq!(read_off(json!({"table": "Mode"}), "doc.md", &realigned).unwrap(), r#"["fast", "safe"]"#);   // spacing and alignment do not matter
    for bad in [json!({"table": "Nothing"}), json!({"table": "Limit", "row": "turbo"})] {
        kerr(read_off(bad, "doc.md", text));
    }
    kerr_m(reader(&json!({"table": "Mode"}), "doc.txt"), "Markdown");
}

#[test]
fn test_a_yaml_file_is_read_by_a_path() {
    let text = "jobs:\n  test:\n    strategy:\n      matrix:\n        python: ['3.12', \"3.13\"]\n    runs-on: ubuntu-24.04\nlimit: 14\n";
    let at = ".github/workflows/ci.yml";
    assert_eq!(read_off(json!({"data": "jobs.test.strategy.matrix.python"}), at, text).unwrap(), r#"["3.12", "3.13"]"#);
    assert_eq!(read_off(json!({"data": "jobs.*.runs-on"}), at, text).unwrap(), r#"["ubuntu-24.04"]"#);
    assert_eq!(read_off(json!({"data": "limit", "as": "nat"}), at, text).unwrap(), "14");
    assert_eq!(read_off(json!({"data": "jobs", "keys": true}), at, text).unwrap(), r#"["test"]"#);
}

#[test]
fn test_a_rust_file_is_read_by_its_items() {
    let text = "pub const LIMIT: u32 = 14;\nconst NAMES: [&str; 2] = [\"b\", \"a\"];\nstatic NEG: i64 = -3;\n\
                pub enum Mode { Fast, Safe }\nstruct Config { limit: u32, mode: Mode }\n\
                mod tools { pub fn read() {} pub fn not_stated() {} pub const X: u8 = 1; }\n\
                impl Config { fn new() -> Self { todo!() } fn check(&self) {} }\n\
                fn names() -> Vec<String> { vec![\"x\".into(), format!(\"{}\", \"y\")] }\n";
    let rd = |r: Value| read_off(with(&json!({"as": "string"}), r), "src/lib.rs", text);
    assert!(rd(json!({"rust": "value", "item": "LIMIT", "as": "nat"})).unwrap() == "14" && rd(json!({"rust": "value", "item": "NEG", "as": "int"})).unwrap() == "(-3)");
    assert_eq!(rd(json!({"rust": "value", "item": "NAMES", "sort": true})).unwrap(), r#"["a", "b"]"#);
    assert!(rd(json!({"rust": "names", "item": "Mode"})).unwrap() == r#"["Fast", "Safe"]"# && rd(json!({"rust": "names", "item": "Config"})).unwrap() == r#"["limit", "mode"]"#);
    assert_eq!(rd(json!({"rust": "names", "item": "impl Config"})).unwrap(), r#"["new", "check"]"#);                 // a type, and its impl blocks, apart
    assert!(rd(json!({"rust": "names", "item": "tools"})).unwrap() == r#"["read", "not_stated", "X"]"# && rd(json!({"rust": "value", "item": "tools::X", "as": "nat"})).unwrap() == "1");
    assert_eq!(rd(json!({"rust": "strings", "item": "names"})).unwrap(), r#"["x", "{}", "y"]"#);
    let reformatted = text.replace("pub const LIMIT: u32 = 14;", "pub const LIMIT: u32 =\n    14; // the most");
    assert_eq!(read_off(json!({"rust": "value", "item": "LIMIT", "as": "nat"}), "src/lib.rs", &reformatted).unwrap(), "14");
    for bad in [json!({"rust": "value", "item": "Mode"}), json!({"rust": "value", "item": "nothing"}), json!({"rust": "value", "item": "names"})] {
        kerr(read_off(bad, "src/lib.rs", text));
    }
    kerr_m(reader(&json!({"rust": "value"}), "src/lib.rs"), "item");
}

#[test]
fn test_a_first_step_writes_what_is_missing_and_keeps_the_rest() {
    let t = Tmp::new();
    let pin = "0123456789abcdef0123456789abcdef01234567";
    t.write(".gitattributes", "*.png binary");
    let init = |a: &[&str]| { let s = t.s(); let mut all = vec!["init", "--repo", s.as_str()]; all.extend_from_slice(a); pw_args(&all) };
    let r = init(&["--pin", pin]);
    assert!(r.code == 0 && r.stdout.contains("wrote    pw-facts.json"));
    assert_eq!(t.read("pw-facts.json"), "[]\n");
    assert_eq!(t.read(".gitattributes"), "*.png binary\npw-log.jsonl merge=union\n");
    let flow = t.read(".github/workflows/facts.yml");
    assert!(flow.contains(&format!("uses: sugipamo/parallelworld@{}", pin)) && flow.contains("permissions:\n  contents: read"));
    t.write("pw-facts.json", &dumps(&json!([limit()])));
    let r = init(&["--pin", pin]);                                        // again: nothing is changed
    assert!(r.stdout.lines().filter(|l| l.starts_with("kept ")).count() == 3 && serde_json::from_str::<Value>(&t.read("pw-facts.json")).unwrap() == json!([limit()]));
    assert_eq!(init(&["--pin", "main"]).code, 2);                         // a name can be moved: a commit id only
    std::fs::create_dir(t.join("fresh")).unwrap();
    assert!(init(&["--pin", pin]).code == 0 && check(&declare(&t.join("fresh"), &json!([]), &[]), &[], &vec![]).code == 0);   // an empty declaration passes
}

#[test]
fn test_what_was_read_blind_is_the_way_of_reading() {
    // A computed place stands by a blind reading of an earlier text: said as such, not as a reading of this value (#15).
    let t = Tmp::new();
    t.write("k.py", "LIMIT = 14\n");
    t.write("pw-calibration.json", &dumps(&json!([{"model": "opus", "instructions": instructions(), "planted": {"n": 27, "read": 27, "stuck": 0},
                                                   "decoys": {"n": 27, "accepted": 0}}])));
    let k = Kernel::new(&t.j("pw-log.jsonl")).by("reader");
    let h = st(&k.claim_with("limit", "Nat", json!([{"at": "k.py", "reader": pat().find(r"LIMIT = (\d+)").kind("nat").build()}]), json!({"gloss": "the limit"})).unwrap(), "h").to_string();
    k.read_place(&h, "k.py", None, &t.s(), None).unwrap();
    k.read_blind(&h, "k.py", "14", &t.s(), Some("LIMIT = 14"), "opus").unwrap();
    let place = || k.recheck(&t.s()).unwrap()["decisions"][0]["places"][0].clone();
    assert!(truthy(&place()["stands"]) && place()["read the same blind on"] == "this text");
    t.write("k.py", "LIMIT = 15\n");
    let p = place();
    assert!(truthy(&p["stands"]) && p["has"] == json!({"read the same blind": true}) && p["read the same blind on"] == "an earlier text", "{}", p);
}

#[test]
fn test_help_is_asked_for_not_an_error() {
    // pw, pw --help, pw help check: the usage, exit 0, every command a user types named (#16).
    let args: [&[&str]; 4] = [&[], &["--help"], &["-h"], &["help"]];
    for a in args {
        let r = pw_args(a);
        assert!(r.code == 0 && ["start", "check", "confirm", "init", "version", "maintain", "calibrate", "discover", "propagate"].iter().all(|c| r.stdout.contains(&format!("pw {}", c))), "{:?}", a);
    }
    assert!(pw_args(&["help", "facts"]).stdout.starts_with("pw help facts:"));      // (#26)
    for c in ["check", "confirm", "init", "start", "maintain", "calibrate", "propagate", "discover"] {
        assert!(pw_args(&[c, "--help"]).stdout.starts_with(&format!("pw {}:", c)));
        assert!(pw_args(&["help", c]).stdout.starts_with(&format!("pw {}:", c)));
    }
}

#[test]
fn test_rust_struct_fields_as_serde_has_them_and_the_strings_a_match_takes() {
    let text = "#[derive(Deserialize)]\npub struct TaskConfig {\n    #[serde(rename = \"task_name\")]\n    pub name: String,\n\
                \x20   #[serde(default)]\n    pub view: bool,\n    // not in the file\n    #[serde(skip)]\n    pub internal: bool,\n}\n\
                impl std::fmt::Display for Status {\n    fn fmt(&self, f: &mut F) -> R { match self { Status::A => write!(f, \"ok\"), Status::B => write!(f, \"error\") } }\n}\n\
                pub enum Status { A, B }\n\
                fn route(key: &str) -> u8 {\n    match key {\n        \"system.status\" => 1,\n        \"system.stop\" | \"system.halt\" => 2,\n\
                \x20       _ if key.starts_with(\"system.\") => 3,\n        _ => 0,\n    }\n}\n";
    let rd = |r: Value| read_off(with(&json!({"sort": true}), r), "src/lib.rs", text);
    assert_eq!(rd(json!({"rust": "fields", "item": "TaskConfig"})).unwrap(), r#"["task_name", "view"]"#);
    assert_eq!(rd(json!({"rust": "strings", "item": "impl Status"})).unwrap(), r#"["error", "ok"]"#);
    assert_eq!(rd(json!({"rust": "arms", "item": "route"})).unwrap(), r#"["system.halt", "system.status", "system.stop"]"#);    // (a guard is not a string it matches)
}

#[test]
fn test_entries_in_another_order_are_said_to_be_that() {
    // Two lists with the same entries in another order differ; what to do about it is said (#18).
    let t = Tmp::new();
    let facts = json!([{"name": "modes", "type": "List String", "places": [{"at": "a.py", "read": {"find_all": "\"(\\w+)\""}},
                                                                         {"at": "b.py", "read": {"find_all": "\"(\\w+)\""}}]}]);
    let r = check(&declare(t.path(), &facts, &[("a.py", "M = [\"fast\", \"safe\"]\n"), ("b.py", "M = [\"safe\", \"fast\"]\n")]), &["--unconfirmed", "warn"], &vec![]);
    assert!(r.code == 1 && r.stdout.contains("the same entries in another order: give the ways of reading \"sort\": true"));
}

#[test]
fn test_the_version_says_what_it_was_built_from() {
    let r = pw_args(&["version"]);
    let out: Vec<&str> = r.stdout.lines().collect();
    assert!(out[0].starts_with("parallelworld ") && (out.len() == 1 || (out[1].starts_with("built from ") && out[1].split_whitespace().last().unwrap().len() == 40)));
}

#[test]
fn test_the_lean_project_is_built_in() {
    // An executable with no lean/ next to it (published, or installed on its own) still runs the
    // record's proofs again: the Lean project is built into it (#17).
    if no_lean("test_the_lean_project_is_built_in") {
        return;
    }
    let _turn = lean_turn();
    let r = check(&root_s(), &["--verify"], &env(&[("PW_LEAN_DIR", "")]));           // (the empty path: no project on disk)
    let tail: String = r.stdout.chars().rev().take(300).collect::<Vec<_>>().into_iter().rev().collect();
    assert!(r.code == 0 && r.stdout.trim().ends_with("0 refused") && r.stdout.contains("verified again"), "{}", tail);
}

#[test]
fn test_a_place_whose_text_is_unchanged_is_not_sent_to_be_searched_for() {
    // The text is as it was read, but the way of reading no longer reads it (a declaration, or this
    // tool's version): the way of reading is what to fix, not the place to look for; and "impl NAME" is
    // said where that is what was meant (#19).
    let t = Tmp::new();
    let text = "pub enum S { A, B }\nimpl std::fmt::Display for S {\n    fn fmt(&self, f: &mut F) -> R { match self { S::A => write!(f, \"ok\"), S::B => write!(f, \"no\") } }\n}\n";
    let fact = |item: &str| json!([{"name": "words", "type": "List String", "places": [{"at": "s.rs", "read": {"rust": "strings", "item": item, "sort": true}}]}]);
    let repo = declare(t.path(), &fact("impl S"), &[("s.rs", text)]);
    assert_eq!(check(&repo, &["--record", "--unconfirmed", "warn"], &vec![]).code, 0);
    declare(t.path(), &fact("S"), &[]);
    let r = check(&repo, &["--unconfirmed", "warn"], &vec![]);
    assert!(r.code == 1 && r.stdout.contains("\"item\": \"impl S\" reads them"), "{}", r.stdout);
    assert!(r.stdout.contains("its text is as it was when last read") && !r.stdout.contains("pw discover"));
    assert!(r.stdout.contains("a type's name alone does not)"));                                      // the reason is not cut (#20)
    t.write("s.rs", &format!("{}// touched\n", text));                                                // the text changed, the fix is known: that first (#20)
    let out = check(&repo, &["--unconfirmed", "warn"], &vec![]).stdout;
    assert!(out.contains("says how to fix its way of reading: fix that first; if it still cannot be read, pw discover"));
    t.write("s.rs", &text.replace("pub enum S", "pub enum T").replace("for S", "for T"));            // nothing to say how: look for it
    let out = check(&repo, &["--unconfirmed", "warn"], &vec![]).stdout;
    assert!(out.contains("pw discover (it looks for where the statement went)") && !out.contains("fix that first"));
}

// ---- the agent tools, with a stand-in for claude (rust/examples/fake_claude.rs) ---------------------

/// The environment for a command whose sessions are the stand-in, told what to answer; and where it logs its sessions.
fn agents(t: &Tmp, told: Value) -> (Env, std::path::PathBuf) {
    let log = t.parent().join("t-sessions.jsonl");
    write(&log, "");
    let spec = t.parent().join("t-told.json");
    write(&spec, &dumps(&with(&with(&json!({"result": plain_result()}), told), json!({"log": log.display().to_string()}))));
    (env(&[("PW_CLAUDE", &fake_claude()), ("FAKE_PLAN", &spec.display().to_string())]), log)
}

#[test]
fn test_maintain_has_each_place_read_once_for_what_it_is_now() {
    // pw maintain has a blind reader read what nobody has read, and look at what a pattern reads.
    // What it has read, as it is now, is not paid for again; a place that changed is read again.
    let t = Tmp::new();
    let repo = declare(t.path(), &json!([{"name": "limit", "type": "Nat", "gloss": "the most atoms", "places": [
                           "doc.md::Limits", {"at": "k.py", "read": {"find": r"LIMIT = (\d+)", "as": "nat"}}]}]),
                       &[("k.py", "LIMIT = 14\n"), ("doc.md", "## Limits\n\nAt most 14 atoms.\n")]);
    let maintain = |env: &Env| pw_run(&["maintain", "--repo", &repo, "--model", "opus", "--second-model", ""], env, None);
    let r = maintain(&env(&[("PW_CLAUDE", &t.j("no-claude"))]));
    assert!(r.code == 2 && r.stderr.contains("Nothing was read") && r.stderr.contains("claude"), "{}", r.stderr);
    assert!(!t.read("pw-log.jsonl").contains("\"blind\": true"));                 // nobody was asked

    let (env, log) = agents(&t, json!({"read": {"doc.md::Limits": {"object": "14", "quote": "At most 14 atoms."},
                                                "k.py": {"object": "14", "quote": "LIMIT = 14"}}}));
    let r = maintain(&env);
    let said = sessions(&log);
    assert!(said.len() == 2 && said.iter().all(|s| s["env"]["PW_MODEL"] == "opus" && s["env"]["PW_BLIND"] == "1"), "{}", r.stdout);
    assert!(st(&said[0], "prompt").contains("place: doc.md::Limits") && st(&said[1], "prompt").contains("place: k.py"));
    assert!(r.stdout.contains("not measured") || r.stdout.contains("unmeasured"), "{}", r.stdout);     // read, but by a reader nobody measured here

    let r = maintain(&env);
    assert!(sessions(&log).is_empty(), "{}", r.stdout);                           // nothing new to read: no session at all
    t.write("k.py", "# the limit\nLIMIT = 14\n");
    maintain(&env);
    let again: Vec<bool> = sessions(&log).iter().map(|s| st(s, "prompt").contains("place: k.py")).collect();
    assert_eq!(again, [true]);                                                    // the pattern's place changed: looked at again
}

#[test]
fn test_start_takes_each_step_not_done_yet_and_goes_on_from_where_it_stopped() {
    // pw start: set up, then (facts being declared here) measure, read, check. Without --yes and
    // with nobody to answer, it stops before the first step that spends money, having spent nothing.
    let t = Tmp::new();
    t.write("k.py", "LIMIT = 14\n");
    t.write("doc.md", "## Limits\n\nAt most 14 atoms.\n");
    let (env, log) = agents(&t, json!({"read": {"doc.md::Limits": {"object": "14", "quote": "At most 14 atoms."},
                                                "k.py": {"object": "14", "quote": "LIMIT = 14"}}}));
    let start = |a: &[&str]| { let s = t.s(); let mut all = vec!["start", "--repo", s.as_str(), "--model", "opus"]; all.extend_from_slice(a); pw_run(&all, &env, None) };
    let r = start(&[]);
    assert!(r.stdout.contains("1. Setting up") && t.read("pw-facts.json").trim() == "[]" && t.exists(".gitattributes"));
    assert!(r.stdout.contains("propose facts") && r.stdout.contains("Stopped before it") && r.code == 1 && sessions(&log).is_empty());

    t.write("pw-facts.json", &dumps(&json!([{"name": "limit", "type": "Nat", "gloss": "the most atoms", "places": [
        "doc.md::Limits", {"at": "k.py", "read": {"find": r"LIMIT = (\d+)", "as": "nat"}}]}])));
    let r = start(&[]);
    assert!(r.stdout.contains("Set up already") && r.stdout.contains("Facts declared already: 1"));
    assert!(r.stdout.contains("opus is not measured here") && r.stdout.contains("Stopped before it") && sessions(&log).is_empty());

    t.write("pw-calibration.json", &dumps(&json!([{"model": "opus", "instructions": instructions(),      // (as if measured)
        "planted": {"n": 27, "read": 27, "stuck": 0}, "decoys": {"n": 27, "accepted": 0}}])));
    let r = start(&[]);
    assert!(r.stdout.contains("Reader measured already") && r.stdout.contains("blind reader read") && r.stdout.contains("Stopped before it") && sessions(&log).is_empty());
    let r = start(&["--yes"]);
    assert!(!sessions(&log).is_empty() && r.stdout.contains("5. The check"), "{}{}", r.stdout, r.stderr);
    assert!(!r.stdout.contains("FAIL") && r.code == 0 && r.stdout.contains("Done."), "{}", r.stdout);
    assert!(r.stdout.contains("Commit what changed: pw-log.jsonl."), "{}", r.stdout);
    let r = start(&[]);
    assert!(r.stdout.contains("Every place is read as it is now") && r.code == 0 && sessions(&log).is_empty());
    assert!(r.stdout.contains("Done. Nothing changed: there is nothing to commit.") && !r.stdout.contains("Commit"));       // (#23)

    // a second reader, asked for: measured too, before anything is read by it
    let r = start(&["--second-model", "sonnet"]);
    assert!(r.stdout.contains("Reader measured already: opus") && r.stdout.contains("sonnet is not measured here as a reader: the second reader"), "{}", r.stdout);
    assert!(r.stdout.contains("pw calibrate --repo") && r.stdout.contains("--model sonnet") && r.stdout.contains("Stopped before it") && sessions(&log).is_empty());
}

#[test]
fn test_install_takes_a_published_executable_only_if_it_is_the_one_named() {
    // install.sh: the latest release (or the one named), held against its SHA-256 before it is put in place.
    let t = Tmp::new();
    let version = pw_args(&["version"]).stdout.split_whitespace().nth(1).unwrap().to_string();
    let releases = t.join("releases");
    let publish = |place: &str, binary: &Path| {
        let d = releases.join(place);
        std::fs::create_dir_all(&d).unwrap();
        write(&d.join("release.txt"), &format!("version={}\nsha256={}\n", version, sha_hex(&std::fs::read(binary).unwrap())));
    };
    let asset = releases.join("download").join(format!("v{}", version)).join(format!("pw-{}-linux-x86_64", version));
    std::fs::create_dir_all(asset.parent().unwrap()).unwrap();
    std::fs::copy(pw(), &asset).unwrap();
    publish(&format!("download/v{}", version), &asset);
    publish("latest/download", &asset);
    let bin = t.join("bin");
    let install = |a: &[&str], extra: &[(&str, &str)]| {
        let mut cmd = std::process::Command::new("sh");
        cmd.arg(root().join("install.sh")).args(a).env("PW_RELEASES", format!("file://{}", releases.display())).env("PW_INSTALL_DIR", &bin);
        for (k, v) in extra {
            cmd.env(k, v);
        }
        output(&mut cmd, None)
    };
    let r = install(&[], &[("PATH", "/usr/bin:/bin")]);
    assert!(r.code == 0 && r.stdout.contains(&format!("installed pw {} at {}", version, bin.join("pw").display())) && r.stdout.contains("is not on PATH"), "{}", r.stderr);
    assert!(pw_cmd_version(&bin.join("pw")).starts_with(&format!("parallelworld {}\n", version)));
    std::fs::remove_file(bin.join("pw")).unwrap();
    let path = format!("{}:/usr/bin:/bin", bin.display());
    let r = install(&[&version], &[("PATH", &path)]);
    assert!(r.code == 0 && !r.stdout.contains("is not on PATH") && r.stdout.contains("Next, in the repository to look after: pw start"));

    std::fs::remove_file(bin.join("pw")).unwrap();
    append(&asset, "\0");                                                // not the executable the release names
    let r = install(&[], &[]);
    assert!(r.code == 1 && r.stderr.contains("SHA-256 differs") && !bin.join("pw").exists());
    let r = install(&["v0.0.0"], &[]);
    assert!(r.code == 1 && r.stderr.contains("no release at"));
}

fn pw_cmd_version(exe: &Path) -> String {
    output(std::process::Command::new(exe).arg("version"), None).stdout
}

/// pw propagate edits a bracketed list where it stands: what the way of reading does not read
/// (the classes in __all__) stays, the entry no longer laid down goes with its comma, the new one
/// comes after the last entry; several to a line, or one a line, as the list was (#27).
#[test]
fn test_a_list_is_edited_where_it_stands_and_what_is_not_read_stays() {
    let t = Tmp::new();
    let all = "__all__ = [\n    \"Client\", \"get_client\", \"send\",\n    \"get_status\",\n    \"call\", \"MessageType\"\n]\n";
    t.write("lib.py", all);
    t.write("pyproject.toml", "[project]\nclassifiers = [\n    'A',\n    'B'\n]\n");
    let facts = json!([
        {"name": "functions", "type": "List String", "instructions": [{"is": ["call", "get_client", "send", "zz_extra"], "by": "alice"}],
         "places": [{"at": "lib.py::__all__", "read": {"find_all": "\"([a-z][a-z_]*)\"", "sort": true}}]},
        {"name": "classifiers", "type": "List String", "instructions": [{"is": ["A"], "by": "alice"}],
         "places": [{"at": "pyproject.toml", "read": {"data": "project.classifiers", "sort": true}}]}]);
    t.write("pw-facts.json", &dumps(&facts));
    let r = pw_args(&["propagate", "--repo", &t.s(), "--json"]);
    let got: Value = serde_json::from_str(&r.stdout).unwrap_or_else(|_| panic!("{}{}", r.stdout, r.stderr));
    assert_eq!(got["files"]["lib.py"][1].as_str().unwrap(),
               "__all__ = [\n    \"Client\", \"get_client\", \"send\",\n    \"call\", \"MessageType\", \"zz_extra\"\n]\n", "{}", got);
    assert_eq!(got["files"]["pyproject.toml"][1].as_str().unwrap(), "[project]\nclassifiers = [\n    'A'\n]\n");
    assert!(got["by hand"].as_array().unwrap().is_empty(), "{}", got);
}

/// pw init --hook: a pre-commit hook that runs pw check; a fact whose places disagree stops the commit.
#[test]
fn test_init_hook_stops_a_commit_that_leaves_a_fact_disagreeing() {
    let t = Tmp::new();
    let git = |args: &[&str]| std::process::Command::new("git").args(args).current_dir(t.path()).output().unwrap();
    git(&["init", "-q"]);
    git(&["config", "user.email", "t@t"]);
    git(&["config", "user.name", "t"]);
    t.write("k.py", "LIMIT = 14\n");
    t.write("doc.md", "## Limits\n\nAt most 14.\n");
    let r = pw_args(&["init", "--repo", &t.s(), "--pin", &"0".repeat(40), "--hook"]);
    assert!(r.code == 0 && r.stdout.contains("pre-commit (pw check before each commit"), "{}{}", r.stdout, r.stderr);
    t.write("pw-facts.json", &dumps(&json!([{"name": "limit", "type": "Nat", "places": [
        {"at": "k.py", "read": {"find": r"LIMIT = (\d+)", "as": "nat"}}, {"at": "doc.md::Limits", "read": {"find": r"most (\d+)", "as": "nat"}}]}])));
    let bin = Path::new(pw()).parent().unwrap().display().to_string();
    let path = format!("{}:{}", bin, std::env::var("PATH").unwrap_or_default());
    let commit = |msg: &str| std::process::Command::new("git").args(["commit", "-q", "-m", msg]).env("PATH", &path).current_dir(t.path()).output().unwrap();
    git(&["add", "-A"]);
    let ok = commit("first");
    assert!(ok.status.success(), "{}", String::from_utf8_lossy(&ok.stderr));
    t.write("k.py", "LIMIT = 15\n");                       // the code moves on, the document does not
    git(&["add", "-A"]);
    let stopped = commit("second");
    assert!(!stopped.status.success() && String::from_utf8_lossy(&stopped.stderr).contains("the declared facts do not hold"));
    let again = pw_args(&["init", "--repo", &t.s(), "--pin", &"0".repeat(40), "--hook"]);
    assert!(again.stdout.contains("there is a pre-commit hook already"));
}

/// pw init on a repository set up already: the job is said as the kept workflow has it, and the
/// first steps are not offered again (#28).
#[test]
fn test_init_on_a_repository_set_up_already_says_what_is_there() {
    let t = Tmp::new();
    std::process::Command::new("git").args(["init", "-q"]).current_dir(t.path()).output().unwrap();
    let old = "a".repeat(40);
    t.write(".github/workflows/facts.yml", &format!("jobs:\n  facts:\n    steps:\n      - uses: sugipamo/parallelworld@{}\n", old));
    t.write("pw-facts.json", &dumps(&json!([{"name": "limit", "type": "Nat", "places": ["a.md", "b.md"]}])));
    let r = pw_args(&["init", "--repo", &t.s(), "--pin", &"b".repeat(40), "--hook"]);
    assert!(r.stdout.contains(&format!("The CI job uses sugipamo/parallelworld@{}, kept as it is.", &old[..12])), "{}", r.stdout);
    assert!(r.stdout.contains("to move up, change the commit on its uses: line") && r.stdout.contains(&"b".repeat(12)));
    assert!(r.stdout.contains("1 fact(s) are declared here already") && !r.stdout.contains("Next:"), "{}", r.stdout);
    // a repository with nothing yet: the job written now, and the first steps
    let u = Tmp::new();
    let r = pw_args(&["init", "--repo", &u.s(), "--pin", &"c".repeat(40)]);
    assert!(r.stdout.contains(&format!("The CI job uses sugipamo/parallelworld@{}", &"c".repeat(12))) && r.stdout.contains("Next:"), "{}", r.stdout);
}

/// "each": a value a file states at several places of its own (the same version in each CI job):
/// every match has to give it; one left behind is said, and propagate writes them all.
#[test]
fn test_a_value_stated_at_each_of_several_places_of_one_file() {
    let t = Tmp::new();
    let ci = "jobs:\n  test:\n    steps:\n      - uses: astral-sh/setup-uv@v10.3.3\n  lint:\n    steps:\n      - uses: astral-sh/setup-uv@v10.3.3\n";
    t.write("ci.yml", ci);
    t.write("doc.md", "## Tools\n\nWe use setup-uv 10.3.3.\n");
    let facts = json!([{"name": "setup-uv", "type": "String", "places": [
        {"at": "ci.yml", "read": {"find": "setup-uv@v([0-9.]+)", "each": true}},
        {"at": "doc.md::Tools", "read": {"find": "setup-uv ([0-9.]+[0-9])"}}]}]);
    t.write("pw-facts.json", &dumps(&facts));
    let r = pw_args(&["check", "--repo", &t.s(), "--unconfirmed", "warn"]);
    assert!(r.code == 0 && r.stdout.contains("ci.yml reads as \"10.3.3\""), "{}", r.stdout);
    t.write("ci.yml", &ci.replacen("v10.3.3", "v10.4.0", 1));          // one job moved up, the other not
    let r = pw_args(&["check", "--repo", &t.s(), "--unconfirmed", "warn"]);
    assert!(r.code == 1 && r.stdout.contains("its 2 matches give '10.4.0' (1 time), '10.3.3' (1 time)"), "{}", r.stdout);
    // laid down: every match is written
    t.write("ci.yml", ci);
    let facts = json!([{"name": "setup-uv", "type": "String", "instructions": [{"is": "10.4.0", "by": "alice"}], "places": [
        {"at": "ci.yml", "read": {"find": "setup-uv@v([0-9.]+)", "each": true}}]}]);
    t.write("pw-facts.json", &dumps(&facts));
    let r = pw_args(&["propagate", "--repo", &t.s(), "--json"]);
    let got: Value = serde_json::from_str(&r.stdout).unwrap_or_else(|_| panic!("{}{}", r.stdout, r.stderr));
    assert_eq!(got["files"]["ci.yml"][1].as_str().unwrap(), ci.replace("v10.3.3", "v10.4.0"));
    // "each" goes with find only
    t.write("pw-facts.json", &dumps(&json!([{"name": "x", "type": "List String", "places": [{"at": "ci.yml", "read": {"find_all": "@v([0-9.]+)", "each": true}}, "doc.md"]}])));
    assert!(pw_args(&["check", "--repo", &t.s()]).stderr.contains("\"each\" goes with find"));
}
