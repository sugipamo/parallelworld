//! The kernel and the Lean gate, asked one operation at a time (`pw kernel`, `pw lean`), and the
//! repository's own documents and action.
mod common;
use common::*;
use regex::Regex;
use serde_json::{json, Value};

#[test]
fn test_gate_is_the_only_way_in() {
    // Where every comparison is put to Lean: without it nothing is accepted as agreeing or
    // differing, and only what Lean settled is recorded.
    let _turn = lean_turn();
    let t = Tmp::new();
    t.write("a.txt", "v = 1\n");
    t.write("b.txt", "v = 1\n");
    let places: Vec<Value> = ["a.txt", "b.txt"].iter().map(|name| json!({ "at": name, "reader": pat().find(r"v = (\d+)").kind("nat").build() })).collect();
    let mut k = Kernel::new(&t.j("e.db")).always();
    k.claim("v", "Nat", json!(places)).unwrap();
    k.env = env(&[("PW_LAKE", &t.j("no-lake"))]);
    kerr_m(k.recheck(&t.s()), "Lean");                                 // no Lean: the equation cannot be settled
    assert!(!truthy(&k.state().unwrap()["proofs"]));
    k.env = vec![("PW_LAKE".into(), None)];
    if no_lean("test_gate_is_the_only_way_in (the rest)") {
        return;
    }
    assert_eq!(k.recheck(&t.s()).unwrap()["decisions"][0]["state"], "current");
    let props = k.state().unwrap()["props"].as_object().unwrap().clone();
    assert_eq!(props.len(), 1);
    let f = props.keys().next().unwrap().clone();
    kerr(k.prove("iff", &f, "rfl"));                                   // a proposition holds, or does not
    kerr(k.prove("holds", "F:unknown", "rfl"));
    append(&t.join("e.db"), "{\"type\": \"ground\", \"h\": \"H:x\"}\n");     // a line of a kind the kernel does not know is not skipped
    kerr(k.state());
}

#[test]
fn test_gate_screening_and_axiom_judgement() {
    let gate = Gate::new();
    for bad in ["sorry", "exact foo\naxiom cheat : False", "simp\n#eval 1", "native_decide"] {
        gerr(gate.render("holds", &props(&["True"]), bad));
    }
    // a string is data: the name of a tool is not a command. But nothing may pose as a string.
    gate.render("holds", &props(&[r#"x = ["declare_independent", "open", "theorem"]"#]), "rfl").unwrap();
    for bad in [r#""a\" axiom cheat : False ""#, r#"'"' axiom cheat : False '"'"#, r#""unterminated axiom cheat : False"#] {
        gerr(gate.render("holds", &props(&[bad]), "rfl"));
    }
    let src = gate.render("not", &props(&["1 = 2"]), "simp").unwrap();
    let src = src.as_str().unwrap();
    assert!(src.contains("theorem pw_goal : _root_.Not PWStmt.S0") && !src.contains("#print"));
    err_of(gate.render("iff", &props(&["1 = 1", "2 = 2"]), "simp"), &["GateError", "KeyError"], "");
    assert!(truthy(&Gate::judge(0, "'pw_goal' depends on axioms: [propext, Quot.sound]", "g")["ok"]));
    assert_eq!(Gate::judge(0, "'pw_goal' does not depend on any axioms", "g")["axioms"], json!([]));
    assert!(!truthy(&Gate::judge(0, "'pw_goal' depends on axioms: [sorryAx]", "g")["ok"]));
    assert!(!truthy(&Gate::judge(1, "error: unsolved goals", "g")["ok"]));
    let forged = "'pw_goal' does not depend on any axioms\n'pw_goal' depends on axioms: [sorryAx]";
    assert!(!truthy(&Gate::judge(0, forged, "g")["ok"]));
    assert!(!truthy(&Gate::judge(0, "", "g")["ok"]));
}

#[test]
fn test_a_subject_is_a_file_or_a_part_of_one() {
    // A reading is tied to the content it is about, not to the rest of the file.
    let t = Tmp::new();
    let cwd = t.s();
    let cwd = cwd.as_str();
    let md = "# Title\n\nintro\n\n## Rules\n\n- one\n\n```\n# not a heading\n```\n\n### Detail\n\nmore\n\n## Other\n\ntext\n";
    t.write("doc.md", md);
    assert_eq!(locate("doc.md::Rules", cwd).unwrap(), "## Rules\n\n- one\n\n```\n# not a heading\n```\n\n### Detail\n\nmore\n\n");
    let before = subject_id("doc.md::Rules", cwd);
    t.write("doc.md", &md.replace("text", "changed elsewhere"));
    assert!(subject_id("doc.md::Rules", cwd) == before && before != subject_id("doc.md::Other", cwd));
    t.write("doc.md", &md.replace("- one", "- two"));
    assert_ne!(subject_id("doc.md::Rules", cwd), before);

    t.write("c.json", r#"{"a": {"x": [1, 2]}, "b": 3}"#);
    let v = subject_id("c.json::a.x", cwd);
    t.write("c.json", r#"{"b": 4,   "a": {"x": [1, 2]}}"#);            // other key, order, spacing
    assert!(subject_id("c.json::a.x", cwd) == v && locate("c.json::a.x.1", cwd).as_deref() == Some("2"));

    let py = "LIMIT = 3\n\nclass K:\n    def f(self, n):\n        return n + LIMIT\n\ndef g():\n    return 1\n";
    t.write("m.py", py);
    let (f, lim) = (subject_id("m.py::K.f", cwd), subject_id("m.py::LIMIT", cwd));
    t.write("m.py", &py.replace("return 1", "return 2").replace("LIMIT = 3", "LIMIT = 4"));
    assert!(subject_id("m.py::K.f", cwd) == f && subject_id("m.py::LIMIT", cwd) != lim);

    std::fs::write(t.join("blob.bin"), b"\x00\xff\x10").unwrap();                // any file at all
    assert!(subject_id("blob.bin", cwd).starts_with("blob.bin@") && subject_id("blob.bin::x", cwd).starts_with("blob.bin::x@"));
    assert_eq!(subject_id("doc.md::No such heading", cwd), format!("doc.md::No such heading@{}", subject_id("doc.md", cwd).split('@').nth(1).unwrap()));
    assert_eq!(subject_id("missing.txt::a", cwd), "missing.txt::a");
}

#[test]
fn test_a_place_is_read_by_a_description_not_by_code() {
    let text = "def __init__(self, max_atoms=14, dependence=\"pqd\"):\nALLOWED = {\"propext\", \"Quot.sound\", \"propext\", \"Classical.choice\"}\nthreshold 0.9 and -3\n";
    let c = |p: Pat, text: &str| compute(&p.build(), text);
    assert_eq!(c(pat().find(r#"dependence="(\w+)""#), text).unwrap(), r#""pqd""#);
    assert_eq!(c(pat().find(r"max_atoms=(\d+)").kind("nat"), text).unwrap(), "14");
    assert_eq!(c(pat().find(r"threshold ([0-9.]+)").kind("permille"), text).unwrap(), "900");
    assert_eq!(c(pat().find(r"and (-?\d+)").kind("int"), text).unwrap(), "(-3)");
    let names = r#""([^"]+)""#;
    let part = text.lines().nth(1).unwrap();
    assert_eq!(c(pat().find_all(names), part).unwrap(), r#"["propext", "Quot.sound", "propext", "Classical.choice"]"#);
    assert_eq!(c(pat().find_all(names).sort().unique(), part).unwrap(), r#"["Classical.choice", "Quot.sound", "propext"]"#);
    assert_eq!(c(pat().find_all(r"(\d+)").kind("nat").sort(), "9 10 2").unwrap(), "[2, 9, 10]");      // by size, not as text
    kerr(c(pat().find_all(r"zzz(\d)").kind("nat"), text));          // nothing found is not "an empty list": the pattern may no longer fit the text
    assert_eq!(c(pat().find(r"^ALLOWED = (.)"), text).unwrap(), r#""{""#);                          // ^ is a line start
    for (found, why) in [(r#""(\w+)""#, "matches 3 times"), (r"nothing (here)", "matches 0 times")] {
        kerr_m(c(pat().find(found), text), why);
    }
    kerr(c(pat().find(r"threshold ([0-9.]+)").kind("nat"), text));                                 // 0.9 is not a natural number
    kerr(c(pat().find(r"(0\.[0-9]+)").kind("permille"), "0.9005"));                                // not a whole number of thousandths
    for bad in [pat().find("no group"), pat().find("(a)(b)"), pat().find("(a)").find_all("(b)"), pat(), pat().find("(a)").kind("float"),
                pat().find(r"(?<=x)(a)"), pat().find(r"(a)\1"), pat().find(r"(?P<n>a)"), pat().find("(a")] {
        kerr(bad.try_build());
    }
}

#[test]
fn test_a_measured_rate_is_held_by_its_bounds() {
    // (How the planted changes are made, and the decoys: rust/src/calibrate.rs, cargo test.)
    let (lo, hi) = interval(30, 30);
    assert!(0.88 < lo && lo < 0.89 && hi == 1.0);                                   // thirty out of thirty: at least 0.88
    let (lo, hi) = interval(0, 30);
    assert!(lo == 0.0 && 0.11 < hi && hi < 0.12);
}

#[test]
fn test_a_pattern_reads_the_same_whatever_the_line_ends() {
    let text = "@tool()\ndef read(x):\n    pass\n\n@tool()\ndef decline(x):\n    pass\n";
    let rd = pat().find_all(r"@tool\(\)\ndef (\w+)\(").sort().build();
    let a = compute(&rd, text).unwrap();
    assert!(a == compute(&rd, &text.replace('\n', "\r\n")).unwrap() && a == r#"["decline", "read"]"#);
}

#[test]
fn test_a_reader_states_a_value_not_a_computation() {
    // What a reader says a place states goes into a Lean file. For the types a value is written
    // out in (numbers, strings, lists of them) nothing but a written-out value is taken.
    let t = Tmp::new();
    t.write("doc.md", "## Limits\n\nAt most 15 atoms.\n");
    t.write("k.py", "LIMIT = 14\n");
    let cwd = t.s();
    let k = Kernel::new(&t.j("pw-log.jsonl")).by("reader");
    let says = |typ: &str, value: &str| -> Res {
        let h = k.h(&format!("thing {}", typ), typ, json!(["doc.md::Limits"]));
        k.read_place(&h, "doc.md::Limits", Some(value), &cwd, Some("At most 15 atoms.")).map(|r| r["read as"].clone())
    };
    assert!(says("Nat", "15").unwrap() == "15" && says("Int", "-3").unwrap() == "-3" && says("Int", "(-3)").unwrap() == "(-3)");
    assert!(says("String", r#""fast""#).unwrap() == r#""fast""# && says("List String", r#"["a", "b"]"#).unwrap() == r#"["a", "b"]"#
            && says("List Nat", "[]").unwrap() == "[]");
    for (typ, value) in [("Nat", "15 - 1"), ("Nat", "Nat.pred 15"), ("Nat", "by exact 14"), ("Nat", "14 /- x -/"), ("Nat", "-1"), ("Nat", "14.0"),
                         ("Nat", "true"), ("Nat", r#""14""#), ("String", r#""fa" ++ "st""#), ("String", "fast"), ("List String", r#"["a" ++ "b"]"#),
                         ("List String", r#""a""#), ("List Nat", r#"[1, "2"]"#), ("Int", "(-3) + 1")] {
        kerr(says(typ, value));
    }
}

#[test]
fn test_a_place_can_be_read_by_its_structure() {
    // By the syntax of Python or a path into TOML or JSON: spelling does not matter, an entry
    // added in another style is seen, and what is not written out as a literal is not guessed.
    let py = |read: Value, text: &str| read_off(read, "m.py", text);
    let a = py(json!({"python": "value"}), r#"MODE = "fast""#).unwrap();
    assert!(a == py(json!({"python": "value"}), "MODE='fast'  # x").unwrap() && a == r#""fast""#);
    assert_eq!(py(json!({"python": "value", "as": "nat"}), "LIMIT: int = 14").unwrap(), "14");
    assert_eq!(py(json!({"python": "strings", "sort": true}), "A = frozenset({\"b\",\n  'a'})").unwrap(), r#"["a", "b"]"#);
    assert_eq!(py(json!({"python": "keys", "sort": true}), "D = {\"b\": 1,\n     'a':2, \"c\" : 3}").unwrap(), r#"["a", "b", "c"]"#);
    let src = "@mcp.tool()\ndef read(x): pass\n\n\n@mcp.tool()\nasync def decline(x): pass\n\ndef _helper(): pass\ndef other(): pass\n";
    assert_eq!(py(json!({"python": "names", "decorator": "mcp.tool", "sort": true}), src).unwrap(), r#"["decline", "read"]"#);
    assert_eq!(py(json!({"python": "names", "public": true, "sort": true}), src).unwrap(), r#"["decline", "other", "read"]"#);
    assert_eq!(py(json!({"python": "names", "public": true}), "class C:\n    def a(self): pass\n    def _b(self): pass\n").unwrap(), r#"["a"]"#);
    let call = json!({"python": "keyword", "call": "add_argument", "with": "--model", "keyword": "default"});
    assert_eq!(py(call.clone(), "ap.add_argument(\"--n\", default=3)\nap.add_argument(\n  \"--model\",\n  default = 'opus')").unwrap(), r#""opus""#);
    for (read, text) in [(json!({"python": "value"}), "MODE = DEFAULT"), (json!({"python": "value"}), "A = 1\nB = 2"), (call.clone(), r#"ap.add_argument("--model", default=M)"#),
                         (call.clone(), r#"ap.add_argument("--model")"#), (json!({"python": "strings"}), "A = frozenset()"), (json!({"python": "keys"}), "D = dict(a=1)"),
                         (json!({"python": "value"}), "def f(:")] {
        kerr(py(read, text));
    }

    let toml = "[package]\nname = \"x\"\nversion = \"0.1.0\"\n\n[[tasks]]\nname = \"a\"\ncommand = \"c\"\n\n[[tasks]]\nname = \"b\"\nargs = []\n";
    let data = |read: Value, text: &str, at: &str| read_off(read, at, text);
    assert_eq!(data(json!({"data": "package.version"}), toml, "f.toml").unwrap(), r#""0.1.0""#);
    assert_eq!(data(json!({"data": "tasks.*", "keys": true, "sort": true, "unique": true}), toml, "f.toml").unwrap(), r#"["args", "command", "name"]"#);
    assert!(data(json!({"data": "tasks[name=b].name"}), toml, "f.toml").unwrap() == r#""b""# && data(json!({"data": "tasks.*.name"}), toml, "f.toml").unwrap() == r#"["a", "b"]"#);
    let js = r#"{"bar": {"read at least": 0.85}, "rules": [["a", "b"], ["b"]]}"#;
    assert_eq!(data(json!({"data": "bar.read at least", "as": "permille"}), js, "r.json").unwrap(), "850");
    assert_eq!(data(json!({"data": "rules.*", "sort": true, "unique": true}), js, "r.json").unwrap(), r#"["a", "b"]"#);
    for (read, text) in [(json!({"data": "package.license"}), toml), (json!({"data": "tasks.name"}), toml), (json!({"data": "package", "keys": true}), "x = ["),
                         (json!({"data": "package.version", "as": "nat"}), toml)] {
        kerr(data(read, text, "f.toml"));
    }
    for (read, at) in [(json!({"data": "a.b"}), "f.ini"), (json!({"python": "value"}), "f.toml"), (json!({"data": "a"}), "f.json::a"), (json!({"python": "nope"}), "f.py"),
                       (json!({"python": "value", "find": "x"}), "f.py"), (json!({"data": "a..b"}), "f.toml"), (json!({"python": "value", "public": true}), "f.py")] {
        kerr(reader(&read, at));
    }
}

#[test]
fn test_what_differs_between_lists_is_named() {
    // Where lists do not agree, the check names the entries that are not everywhere, and where they are.
    let t = Tmp::new();
    let read = json!({"find_all": "\"(\\w+)\"", "sort": true});
    for (name, text) in [("README.md", r#""a" "b" "z""#), ("m.py", r#""a" "b" "c" "z""#), ("all.py", r#""a" "b" "c" "z""#), ("start.md", r#""a""#)] {
        t.write(name, &format!("{}\n", text));
    }
    let output = |fact: Value| -> String {
        t.write("pw-facts.json", &dumps(&json!([fact])));
        check_run(&t.s(), &t.j("pw-log.jsonl"), warn()).unwrap().1
    };
    let mut places: Vec<Value> = ["README.md", "m.py", "all.py"].iter().map(|n| json!({"at": n, "read": read})).collect();
    places.push(json!({"at": "start.md", "read": read, "some": true}));
    assert!(output(json!({"name": "modes", "type": "List String", "places": places})).contains("       only in all.py, m.py: c\n"));
    let laid = json!({"name": "modes", "type": "List String", "places": places[..2], "instructions": [{"is": ["a", "b", "c", "z"], "by": "ann"}]});
    t.write("README.md", "\"a\" \"x\" \"c\" \"z\"\n");
    let got = output(laid);
    assert!(got.contains("README.md has, beyond what was laid down: x") && got.contains("README.md lacks, of what was laid down: b"), "{}", got);
}

#[test]
fn test_the_documents_are_there_and_point_at_things_that_exist() {
    // The files a reader is sent to are not empty, and what they link to is in the repository.
    let root = root();
    let link = Regex::new(r"\]\(([^)#\s]+)(?:#[^)]*)?\)").unwrap();
    for name in ["README.md", "CHANGES.md", "docs/spec.md", "experiments/README.md"] {
        let path = root.join(name);
        let text = read(&path);
        assert!(text.chars().count() > 200, "{} is all but empty", name);
        for c in link.captures_iter(&text) {
            let target = &c[1];
            if !target.contains("://") {
                let there = path.parent().unwrap().join(target);
                assert!(there.exists() && (there.is_dir() || std::fs::metadata(&there).unwrap().len() > 0), "{} links to {}, which is not there", name, target);
            }
        }
    }
}

#[test]
fn test_the_action_has_its_parts() {
    // action.yml is read by GitHub, not by anything here: a slip in it shows only in another
    // repository's CI. Its top level has to be these keys, and its steps the ones the README names.
    let text = read(&root().join("action.yml"));
    let all = |rx: &str, text: &str| -> Vec<String> { Regex::new(rx).unwrap().captures_iter(text).map(|c| c[1].to_string()).collect() };
    assert_eq!(all(r"(?m)^([a-z]+):", &text), ["name", "description", "inputs", "runs"]);
    let inputs = text.split_once("\ninputs:").unwrap().1.split_once("\nruns:").unwrap().0;
    assert_eq!(all(r"(?m)^  ([a-z]+):", inputs), ["repo", "args", "build"]);
    let runs = text.split_once("\nruns:").unwrap().1;
    assert!(runs.contains("\n  using: composite\n  steps:\n") && Regex::new(r"(?m)^    - name: ").unwrap().find_iter(runs).count() == 3);
    assert!(runs.contains("ci/pw.sh") && runs.contains("\"$PW_BIN\" check"));
}

#[test]
fn test_a_declaration_that_cannot_be_used_is_said_in_a_line() {
    let t = Tmp::new();
    let k = Kernel::new(&t.j("pw-log.jsonl"));
    let path = t.j("pw-facts.json");
    kerr_m(k.sync_facts(&path), "there is no pw-facts.json");
    let twice = dumps(&json!([{"name": "x", "type": "Nat", "places": ["a"]}, {"name": "x", "type": "Nat", "places": ["a"]}]));
    for (text, said) in [("[{", "is not JSON"), (r#"{"name": "x"}"#, "is a list of facts"), (r#"[{"type": "Nat", "places": ["a"]}]"#, r#"object with a "name""#),
                         (r#"[{"name": "x", "places": ["a"]}]"#, r#"needs a "type""#), (r#"[{"name": "x", "type": "Nat", "place": ["a"]}]"#, r#"needs "places""#),
                         (r#"[{"name": "x", "type": "Nat", "places": ["a"], "glos": "y"}]"#, "unknown keys"),
                         (twice.as_str(), "declared more than once")] {
        t.write("pw-facts.json", text);
        kerr_m(k.sync_facts(&path), said);
    }
    t.write("pw-facts.json", "[]");
    assert_eq!(k.sync_facts(&path).unwrap(), json!([]));
}

#[test]
fn test_a_long_place_read_by_structure_is_shown_in_part() {
    let mut lock = String::from("version = 4\n\n");
    for i in 0..40 {
        lock += &format!("[[package]]\nname = \"dep{}\"\nversion = \"1.{}.0\"\ndependencies = [\n \"a\",\n]\n\n", i, i);
    }
    lock += "[[package]]\nname = \"mine\"\nversion = \"0.1.0\"\n";
    let mine = reader(&json!({"data": "package[name=mine].version"}), "Cargo.lock").unwrap();
    let shown = excerpt(&mine, &lock).unwrap();
    assert!(shown == "[[package]]\nname = \"mine\"\nversion = \"0.1.0\"\n" && lock.contains(&shown));
    assert_eq!(excerpt(&mine, &shown), None);                                                            // short: shown whole
    assert_eq!(excerpt(&reader(&json!({"data": "package.*.version"}), "Cargo.lock").unwrap(), &lock), None);     // needs every table: nothing to leave out
    let mut src = String::from("import os\n\n");
    for i in 0..30 {
        src += &format!("@route('/{i}')\ndef page{i}(request,\n          flag=False):\n    return {i} * [\n        os.sep,\n        os.linesep,\n        os.pathsep,\n        os.curdir,\n    ]\n\n\n");
    }
    let shown = excerpt(&reader(&json!({"python": "names"}), "app.py").unwrap(), &src).unwrap();
    assert!(shown.starts_with("@route('/0')\ndef page0(request,\n          flag=False):\n@route('/1')") && !shown.contains("return"));
    let big = format!("X = [{}]", (0..900).map(|i| i.to_string()).collect::<Vec<_>>().join(", "));
    assert_eq!(excerpt(&reader(&json!({"python": "value"}), "app.py").unwrap(), &big), None);              // no smaller part can be told
    assert_eq!(excerpt(&json!({"language": "pattern", "find": "(x)", "as": "string"}), &"x".repeat(5000)), None);
}

#[test]
fn test_the_published_executable_is_named_for_its_source() {
    // rust/release.txt names one executable by version, source digest, place and SHA-256; ci/pw.sh
    // computes the digest the same way the release did (it is the release's own definition).
    let root = root();
    let text = read(&root.join("rust").join("release.txt"));
    let said: std::collections::BTreeMap<String, String> = text.split('\n').filter(|l| !l.is_empty())
        .map(|l| { let (k, v) = l.split_once('=').unwrap(); (k.to_string(), v.to_string()) }).collect();
    assert_eq!(said.keys().cloned().collect::<Vec<_>>(), ["sha256", "source", "url", "version"]);
    let hex = Regex::new(r"^[0-9a-f]{64}$").unwrap();
    assert!(hex.is_match(&said["source"]) && hex.is_match(&said["sha256"]));
    assert_eq!(said["url"], format!("https://github.com/sugipamo/parallelworld/releases/download/v{0}/pw-{0}-linux-x86_64", said["version"]));
    let r = output(std::process::Command::new(root.join("ci").join("pw.sh")).arg("--source-digest"), None);
    assert_eq!(r.code, 0, "{}", r.stderr);
    assert!(hex.is_match(r.stdout.trim()));          // (equal to said["source"] only while the source is what was released)
}
