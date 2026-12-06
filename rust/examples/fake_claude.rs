//! A stand-in for `claude -p`, for the tests (it is not part of the pw executable). Started as
//! PW_CLAUDE, it reads the prompt from stdin, starts the MCP server the command line configured
//! (--mcp-config: `pw mcp`, with that server's environment), and calls its tools as the JSON plan
//! that FAKE_PLAN names says:
//!
//!   {"read":  {"<place>": {"object": "...", "quote": "..."} | {"why": "..."}
//!                         | {"by type": {"<type>": {...}}}},          a blind reader (PW_TOOLS unset or read)
//!    "edit":  {"<place>": "<new text>" | {"cannot": "why"}},          an editing agent (PW_TOOLS=edit)
//!    "repair" | "further" | "new" | "follow" | "cover" | "reading" | "same":   a searching agent (PW_TOOLS=find), by its job
//!             {"lines": [...], "calls": [["<tool>", {arguments}], ...], "result": ...},
//!    "find":  [["<tool>", {arguments}], ...],                          the calls of a search whose job has no entry
//!    "result": {...} | null,                                           what it prints at the end (null: not JSON)
//!    "log":   "<file>"}                                                where each session is appended
//!
//! A searching session's job is read off its prompt: "repair" if it lists places that CANNOT BE
//! READ, "new" if it is asked to find things, "cover" if it is asked to read documentation files the
//! search for new facts reported nothing from, "reading" if it is asked for places a way of reading
//! reads, "same" if it is asked whether the places of each rule state that rule (where the plan has
//! no "same", every place does), else "further", or "follow" where none of the facts
//! it was told about is in pw-facts.json yet (further places of new facts). Its "lines" are written
//! to PW_OUT as they are (the reporting tools never start); its "calls" go to the tools. In a step,
//! "HIDDEN-FILE" stands for the file of the first declared place the session was not told about.
//!
//! Each session is logged as one line: {"started", "argv", "cwd", "env", "prompt", "replies", and for
//! a search "job", "told"}. At the end it prints what `claude -p --output-format json` prints.
use regex::Regex;
use serde_json::{json, Value};
use std::io::{Read, Write};
use std::process::{Command, Stdio};

fn load(path: &str) -> Value {
    serde_json::from_str(&std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {}", path, e))).unwrap()
}

fn s<'a>(v: &'a Value, key: &str) -> &'a str {
    v.get(key).and_then(Value::as_str).unwrap_or("")
}

/// A place as a declaration lists it: "path" or {"at": ...}.
fn at(p: &Value) -> String {
    p.as_str().map(String::from).unwrap_or_else(|| s(p, "at").to_string())
}

/// Start the server, initialize, make the calls; what each call said (structuredContent).
fn serve(cfg: &Value, calls: &[(String, Value)]) -> Vec<Value> {
    let mut msgs = vec![
        json!({ "jsonrpc": "2.0", "id": 0, "method": "initialize", "params": { "protocolVersion": "2025-06-18", "capabilities": {},
                                                                                "clientInfo": { "name": "fake", "version": "0" } } }),
        json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }),
    ];
    for (n, (name, args)) in calls.iter().enumerate() {
        msgs.push(json!({ "jsonrpc": "2.0", "id": n + 1, "method": "tools/call", "params": { "name": name, "arguments": args } }));
    }
    let input: String = msgs.iter().map(|m| format!("{}\n", m)).collect();
    let mut cmd = Command::new(s(cfg, "command"));
    cmd.args(cfg["args"].as_array().into_iter().flatten().map(|a| a.as_str().unwrap_or("")));
    for (k, v) in cfg["env"].as_object().into_iter().flatten() {
        cmd.env(k, v.as_str().unwrap_or(""));
    }
    let mut child = cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::inherit()).spawn().expect("the MCP server starts");
    let mut stdin = child.stdin.take().unwrap();
    let feed = std::thread::spawn(move || { let _ = stdin.write_all(input.as_bytes()); });
    let out = child.wait_with_output().expect("the MCP server ends");
    let _ = feed.join();
    let replies: Vec<Value> = String::from_utf8_lossy(&out.stdout).lines().filter_map(|l| serde_json::from_str(l).ok()).collect();
    (1..=calls.len()).map(|n| {
        replies.iter().find(|m| m["id"] == json!(n)).map(|m| m["result"]["structuredContent"].clone()).unwrap_or(Value::Null)
    }).collect()
}

fn calls_of(v: &Value) -> Vec<(String, Value)> {
    v.as_array().into_iter().flatten().map(|c| (c[0].as_str().unwrap_or("").to_string(), c[1].clone())).collect()
}

fn main() {
    let started = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos() as u64;
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut prompt = String::new();
    std::io::stdin().read_to_string(&mut prompt).unwrap();            // (pw hands the prompt over on stdin)
    let cfg_path = &args[args.iter().position(|a| a == "--mcp-config").expect("--mcp-config") + 1];
    let cfg = load(cfg_path)["mcpServers"]["pw"].clone();
    let env = cfg.get("env").cloned().unwrap_or(json!({}));
    let plan = load(&std::env::var("FAKE_PLAN").expect("FAKE_PLAN names the plan"));
    let cwd = std::env::current_dir().map(|d| d.display().to_string()).unwrap_or_default();
    let mut entry = json!({ "started": started, "argv": args, "cwd": cwd, "env": env, "prompt": prompt });
    let mut result = plan.get("result").cloned().unwrap_or_else(|| json!({
        "num_turns": 3, "total_cost_usd": 0.1, "result": "done", "subtype": "success", "is_error": false }));

    match s(&env, "PW_TOOLS") {
        "find" => {
            let mut job = if prompt.contains("CANNOT BE READ") { "repair" } else if prompt.contains("Task. Find the rules") { "new" }
                          else if prompt.contains("Task. A search for the rules") { "cover" }
                          else if prompt.contains("Task. Each rule below is stated in the places listed") { "reading" }
                          else if prompt.contains("Task. Each rule below is listed with the places reported") { "same" } else { "further" };
            let told = load(s(&env, "PW_DISCOVER_FACTS"));
            let declared = std::fs::read_to_string("pw-facts.json").ok().and_then(|t| serde_json::from_str::<Value>(&t).ok()).unwrap_or(json!([]));
            let facts = |v: &Value| v.as_array().cloned().unwrap_or_default();
            let on_file: Vec<String> = facts(&declared).iter().map(|f| s(f, "name").to_string()).collect();
            if job == "further" && !facts(&told).iter().any(|f| on_file.iter().any(|n| n == s(f, "name"))) {
                job = "follow";                                // (further places of new facts, in the same run)
            }
            entry["job"] = json!(job);
            entry["told"] = told.clone();
            // the place left out of what the session was told, as a control: the file it is in
            let shown: Vec<String> = facts(&told).iter().flat_map(|f| facts(&f["places"])).map(|p| at(&p)).collect();
            let hidden: Vec<String> = facts(&declared).iter().flat_map(|f| facts(&f["places"])).map(|p| at(&p)).filter(|a| !shown.contains(a)).collect();
            let file = hidden.first().map(|h| h.split("::").next().unwrap_or("").to_string()).unwrap_or_else(|| "?".into());
            let mut step = plan.get(job).cloned().unwrap_or(json!({}));
            if job == "same" && plan.get("same").is_none() {
                // (where the plan says nothing of it, every place states the rule)
                let mut lines = vec![json!({"started": true})];
                lines.extend(facts(&told).iter().map(|f| json!({"finished": s(f, "name")})));
                step = json!({ "lines": lines });
            }
            step = serde_json::from_str(&step.to_string().replace("HIDDEN-FILE", &file)).unwrap();
            if let Some(lines) = step.get("lines").and_then(Value::as_array) {
                let text: String = lines.iter().map(|l| format!("{}\n", l)).collect();
                std::fs::write(s(&env, "PW_OUT"), text).unwrap();
            }
            let calls = step.get("calls").or_else(|| if step.get("lines").is_none() { plan.get("find") } else { None });
            if let Some(calls) = calls {
                entry["replies"] = json!(serve(&cfg, &calls_of(calls)));
            }
            if let Some(r) = step.get("result") {
                result = r.clone();
            }
        }
        "edit" => {
            let rx = Regex::new(r"(?m)^=== id: (\d+)   (.+)$").unwrap();
            let mut calls = vec![];
            for c in rx.captures_iter(&prompt) {
                let id: u64 = c[1].parse().unwrap();
                match plan["edit"].get(&c[2]) {
                    Some(Value::Object(said)) => calls.push(("cannot".to_string(), json!({ "id": id, "why": said.get("cannot").cloned().unwrap_or(json!("")) }))),
                    Some(Value::Null) | None => {}
                    Some(text) => calls.push(("rewrite".to_string(), json!({ "id": id, "text": text }))),
                }
            }
            entry["replies"] = json!(serve(&cfg, &calls));
        }
        _ => {
            let rx = Regex::new(r"(?m)^=== h: (\S+)   place: (.+)$").unwrap();
            let asked = Regex::new(r"^Asked: .*\(type (.+)\)$").unwrap();
            let mut calls = vec![];
            for c in rx.captures_iter(&prompt) {
                let (h, place) = (c[1].to_string(), c[2].to_string());
                let next = prompt[c.get(0).unwrap().end()..].trim_start_matches('\n').lines().next().unwrap_or("");
                let typ = asked.captures(next).map(|t| t[1].to_string());
                let mut said = plan["read"].get(&place).cloned().unwrap_or(Value::Null);
                if let Some(by) = said.get("by type") {             // (a place of two facts)
                    said = typ.and_then(|t| by.get(&t).cloned()).unwrap_or(Value::Null);
                }
                let Some(said) = said.as_object() else { continue };
                let mut args = json!({ "h": h, "place": place });
                if let Some(why) = said.get("why") {
                    args["why"] = why.clone();
                    calls.push(("not_stated".to_string(), args));
                } else {
                    for (k, v) in said {
                        args[k] = v.clone();
                    }
                    calls.push(("read_place".to_string(), args));
                }
            }
            entry["replies"] = json!(serve(&cfg, &calls));
        }
    }
    if let Some(log) = plan.get("log").and_then(Value::as_str) {
        let mut fh = std::fs::OpenOptions::new().append(true).create(true).open(log).unwrap();
        fh.write_all(format!("{}\n", entry).as_bytes()).unwrap();
    }
    println!("{}", if result.is_null() { "boom".to_string() } else { result.to_string() });
}
