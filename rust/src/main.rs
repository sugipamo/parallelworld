//! pw check: hold every declared fact against the files as they are now.
mod agent;
mod calibrate;
mod discover;
mod kernel;
mod lean;
mod mcp;
mod ops;
mod propagate;
mod structured;
mod text;
mod read;
mod start;
mod util;

use serde_json::Value;
use std::path::{Path, PathBuf};
use util::R;

/// At most n characters; where more were there, the cut is marked (the whole of it is in --json).
fn cut(s: &str, n: usize) -> String {
    if s.chars().count() <= n { s.to_string() } else { s.chars().take(n).collect::<String>() + "…" }
}

fn s<'a>(v: &'a Value, key: &str) -> &'a str {
    v.get(key).and_then(Value::as_str).unwrap_or("")
}

fn list(v: &Value, key: &str) -> Vec<Value> {
    v.get(key).and_then(Value::as_array).cloned().unwrap_or_default()
}

fn show_str(v: &Value) -> String {
    v.as_str().map(String::from).unwrap_or_else(|| v.to_string())
}

/// For a list whose places do not agree: which entries are not everywhere, and where they are.
fn differences(d: &Value) -> Vec<String> {
    let entries = |text: &str| serde_json::from_str::<Value>(text).ok().and_then(|v| v.as_array().cloned());
    let mut whole = vec![];
    for p in list(d, "places").iter().filter(|p| p.get("some").is_none()) {
        match entries(s(p, "reads as")) {
            Some(v) => whole.push((s(p, "at").to_string(), v)),
            None => return vec![],
        }
    }
    let show = |xs: &[Value]| {
        let mut names: Vec<String> = xs.iter().map(show_str).collect();
        names.sort();
        cut(&names.join(", "), 300)
    };
    let laid = list(d, "instructions").iter().find(|i| i.get("set aside").is_none()).and_then(|i| entries(s(i, "is")));
    let what = if laid.is_some() { "what was laid down" } else { "what the definition gives" };
    if let Some(target) = laid.or_else(|| entries(s(d, "gives"))) {
        let mut out = vec![];
        for (at, v) in &whole {
            let more: Vec<Value> = v.iter().filter(|x| !target.contains(x)).cloned().collect();
            let less: Vec<Value> = target.iter().filter(|x| !v.contains(x)).cloned().collect();
            if !more.is_empty() {
                out.push(format!("{} has, beyond {}: {}", at, what, show(&more)));
            }
            if !less.is_empty() {
                out.push(format!("{} lacks, of {}: {}", at, what, show(&less)));
            }
        }
        return out;
    }
    let mut seen: Vec<(Value, Vec<String>)> = vec![];
    for (at, v) in &whole {
        for x in v {
            match seen.iter_mut().find(|(y, _)| y == x) {
                Some(e) => e.1.push(at.clone()),
                None => seen.push((x.clone(), vec![at.clone()])),
            }
        }
    }
    let mut groups: std::collections::BTreeMap<Vec<String>, Vec<Value>> = Default::default();
    for (x, mut places) in seen {
        places.sort();
        places.dedup();
        if places.len() < whole.len() {
            groups.entry(places).or_default().push(x);
        }
    }
    let out: Vec<String> = groups.into_iter().map(|(places, xs)| format!("only in {}: {}", places.join(", "), show(&xs))).collect();
    if out.is_empty() && whole.len() > 1 && whole.windows(2).any(|w| w[0].1 != w[1].1) {
        // the same entries, as many of each, listed in another order
        return vec!["the places list the same entries in another order: give the ways of reading \"sort\": true".into()];
    }
    out
}

/// Print where every fact stands. Returns true if anything needs attention.
fn show(report: &Value, warn: bool) -> bool {
    let mut bad = false;
    let declined = |by: &[Value]| {
        for x in by {
            let who = if s(x, "model").is_empty() { s(x, "actor") } else { s(x, "model") };
            println!("          a blind reader ({}) says the place does not state this: {}", who, cut(s(x, "why"), 200));
            println!("          if it is about something else, take the place out of pw-facts.json; if it says two things, make it say one");
        }
    };
    let decisions = list(report, "decisions");
    for d in &decisions {
        let state = s(d, "state");
        let agree = state == "current" || state == "re-established";
        let places = list(d, "places");
        let loose = places.iter().any(|p| !p["stands"].as_bool().unwrap_or(false));
        let ok = agree && !loose;
        bad |= !ok && !(agree && warn);
        let mark = if ok { "ok  " } else if agree && warn { "WARN" } else { "FAIL" };
        println!("{} {:<15} {} fact: {}", mark, state, s(d, "h"), s(d, "fact"));
        let aside: Vec<Value> = list(d, "instructions").into_iter().filter(|i| i.get("set aside").is_some()).collect();
        if !aside.is_empty() {
            let up = aside.iter().flat_map(|i| list(i, "set aside")).map(|b| show_str(&b)).find(|b| b.starts_with("not within "));
            match up {
                Some(why) => println!("       what was laid down for it is {}. It is set aside until one is withdrawn:", why),
                None => println!("       people's instructions about this cannot both hold. They are set aside until one is withdrawn:"),
            }
            for i in &aside {
                let on = if s(i, "on").is_empty() { String::new() } else { format!(" ({})", s(i, "on")) };
                let words = if s(i, "said").is_empty() { String::new() } else { format!("  \"{}\"", cut(s(i, "said"), 120)) };
                println!("          {}{}: {}{}", s(i, "by"), on, cut(s(i, "is"), 100), words);
            }
            if let Some(w) = d.get("without the instructions set aside") {
                println!("       judged without them, the fact is: {}", show_str(w));
            }
        }
        if let (Some(how), false) = (d.get("defined"), ok) {
            let from: Vec<String> = list(how, "from").iter().map(show_str).collect();
            let gives = if s(d, "gives").is_empty() { String::new() } else { format!("; that gives {}", cut(s(d, "gives"), 100)) };
            println!("       defined from {} as {}{}", from.join(", "), cut(s(how, "as"), 100), gives);
        }
        if !ok {
            for i in list(d, "instructions").iter().filter(|i| i.get("set aside").is_none()) {
                println!("       laid down by {}: {}", s(i, "by"), cut(s(i, "is"), 100));
            }
            for p in &places {
                let part = if p.get("some").is_some() { "lists (in part) " } else { "reads as " };
                if p.get("whole undecided").is_some() {
                    println!("       {} {}{}   (not judged: the places that state the whole of it do not agree)", s(p, "at"), part, cut(s(p, "reads as"), 100));
                    continue;
                }
                let stands = p["stands"].as_bool().unwrap_or(false);
                let earlier = stands && s(p, "why").contains("read the same blind") && s(p, "read the same blind on") == "an earlier text";
                let why = if !stands { "does not stand".to_string() } else if earlier {
                    format!("{}: on an earlier text of the place; the way of reading was confirmed, not this value", s(p, "why"))
                } else { s(p, "why").to_string() };
                println!("       {} {}{}   ({})", s(p, "at"), part, cut(s(p, "reads as"), 100), why);
                if let Some(a) = p.get("against").and_then(Value::as_array) {
                    println!("          against the instruction of {}", a.iter().map(show_str).collect::<Vec<_>>().join(", "));
                }
                if p.get("differs from the definition").is_some() {
                    println!("          not what the definition gives");
                }
                let out = list(p, "not in the whole");
                if !out.is_empty() {
                    println!("          not among the entries the other places state: {}", cut(&out.iter().map(show_str).collect::<Vec<_>>().join(", "), 200));
                }
                if !stands {
                    let has = p["has"].as_object().cloned().unwrap_or_default();
                    println!("          {}", has.iter().map(|(c, v)| format!("{}: {}", c, if v.as_bool().unwrap_or(false) { "yes" } else { "no" })).collect::<Vec<_>>().join(", "));
                    let un = list(p, "unmeasured readers");
                    if !un.is_empty() {
                        println!("          read blind by {}: not a measured reader here, with the instructions it read this under (pw calibrate --model ...)", un.iter().map(show_str).collect::<Vec<_>>().join(", "));
                    }
                    for other in list(p, "read blind as") {
                        let sorted = |t: &str| serde_json::from_str::<Vec<Value>>(t).ok().map(|mut v| { v.sort_by_key(|x| x.to_string()); v });
                        let order = sorted(&show_str(&other)).is_some() && sorted(&show_str(&other)) == sorted(s(p, "reads as"));
                        println!("          a blind reader reads {} off it, not what its way of reading computes{}", cut(&show_str(&other), 100),
                                 if order { " (the same entries in another order: \"sort\": true in the way of reading?)" } else { "" });
                    }
                    declined(&list(p, "declined"));
                }
            }
        }
        if let Some(not) = d.get("not within") {
            let out = list(not, "outside");
            if d.get("value").map_or(false, |v| show_str(v).starts_with('[')) {
                println!("       its value is not within {} ({}){}", s(not, "fact"), cut(s(not, "value"), 100),
                         if out.is_empty() { String::new() } else { format!(": {} is not in it", out.iter().map(show_str).collect::<Vec<_>>().join(", ")) });
            } else {
                println!("       its value, {}, is more than {} ({}): it has to be at most that", cut(s(d, "value"), 60), s(not, "fact"), cut(s(not, "value"), 100));
            }
        }
        if state == "violated" && d.get("not within").is_none() {
            for line in differences(d) {
                println!("       {}", line);
            }
        }
        let unread = list(d, "unread");
        for u in &unread {
            println!("       {}: {}", s(u, "at"), cut(s(u, "why"), 600));
            declined(&list(u, "declined"));
        }
        let any = |key: &str| places.iter().any(|p| p.get(key).map_or(false, |v| !v.is_null() && v.as_array().map_or(true, |a| !a.is_empty())));
        match state {
            "waits" => println!("       nothing to hold its places against yet: {}", cut(&list(d, "waits for").iter().map(show_str).collect::<Vec<_>>().join("; "), 200)),
            "violated" if any("differs from the definition") => println!("       a place does not say what the definition gives (verified by Lean): the place, or one of the facts it is defined from, has to change"),
            "conflict" if list(d, "instructions").iter().any(|i| list(i, "set aside").iter().any(|b| show_str(b).starts_with("not within "))) =>
                println!("       it, or what {} is held to, has to change: for the people who laid them down", s(d, "within")),
            "conflict" => println!("       which instruction holds is for the people who gave them: take the other out of pw-facts.json"),
            "violated" if d.get("not within").is_some() => println!("       it goes beyond {}: change its places, or {}", s(d, "within"), s(d, "within")),
            "violated" if any("against") => println!("       a place does not say what was laid down: change the place, or have the instruction withdrawn"),
            "violated" if any("not in the whole") => println!("       a place lists something the others do not have; which one is right is for a person to say"),
            "violated" => println!("       the places do not say the same thing; which one is right is for a person to say"),
            "stale" if unread.iter().filter(|u| u.get("broken").is_some()).all(|u| u.get("text as last read").is_some()) && unread.iter().any(|u| u.get("broken").is_some()) =>
                println!("       a declared place cannot be read as declared any more, though its text is as it was when last read: what changed is how it is read (the declaration, or this tool's version: CHANGES.md); fix the way of reading"),
            "stale" if unread.iter().filter(|u| u.get("broken").is_some()).all(|u| u.get("text as last read").is_some() || u.get("how to fix the way of reading").is_some())
                       && unread.iter().any(|u| u.get("broken").is_some()) =>
                println!("       a declared place cannot be read as declared any more, and the reason above says how to fix its way of reading: fix that first; if it still cannot be read, pw discover looks for where the statement went"),
            "stale" if unread.iter().any(|u| u.get("broken").is_some()) => println!("       a declared place cannot be read as declared any more: pw discover (it looks for where the statement went)"),
            "stale" => println!("       read the place(s) again: pw maintain"),
            "disputed" => println!("       a person has to say which reading is right: pw confirm --who NAME M:... and --reject M:..."),
            "contested" => println!("       the record holds proofs both that the values agree and that they differ; one is not Lean's: pw check --verify"),
            "uncovered" => println!("       Lean could settle neither that the values are the same nor that they differ"),
            _ if !ok => {
                // where every loose reading was read blind by readers not measured here, reading again does not help: measuring does
                let loose: Vec<&Value> = places.iter().filter(|p| !p["stands"].as_bool().unwrap_or(false)).collect();
                let mut unmeasured: Vec<String> = loose.iter().flat_map(|p| list(p, "unmeasured readers")).filter_map(|m| m.as_str().map(String::from))
                    .filter(|m| !m.starts_with("a reader whose")).collect();
                unmeasured.sort();
                unmeasured.dedup();
                println!("       the places agree, but a reading does not stand by the rules (pw-rules.json):");
                if !unmeasured.is_empty() && loose.iter().all(|p| !list(p, "unmeasured readers").is_empty()) {
                    println!("       it was read blind, by a reader not measured here: measure it first, reading again would not count either");
                    println!("       {}", unmeasured.iter().map(|m| format!("pw calibrate --model {}", m)).collect::<Vec<_>>().join("; "));
                } else if loose.iter().all(|p| p.get("has").and_then(|h| h.get("blind")).and_then(Value::as_bool).unwrap_or(false)) {
                    // every loose reading is by a measured reader already: another reading by the same one adds nothing
                    println!("       each was read blind by a measured reader; what the rules ask for besides is a person, or a second model:");
                    println!("       pw confirm --who NAME M:... (a person who looked at the place), or measure another model (pw calibrate --model M) and read with it (pw maintain --second-model M)");
                } else {
                    println!("       pw maintain (a blind reading) or pw confirm (a person)");
                }
            }
            _ => {}
        }
    }
    if decisions.is_empty() {
        println!("no facts declared");
    }
    bad
}

fn run(args: &[String]) -> R<i32> {
    let mut repo = ".".to_string();
    let (mut verify, mut warn, mut as_json, mut needs, mut always, mut keep) = (false, false, false, false, false, false);
    let mut lean_dir = lean::lean_dir();
    let (mut db, mut facts_at, mut actor): (Option<String>, Option<String>, String) = (None, None, "check".into());
    let usage = "pw check [--repo DIR] [--facts PATH] [--db PATH] [--lean-dir DIR] [--verify] [--unconfirmed fail|warn] [--lean needed|always] [--json] [--needs-lean] [--record [--actor NAME]]";
    let mut i = 0;
    while i < args.len() {
        let flag = args[i].clone();
        let mut value = |what: &str| { i += 1; args.get(i).cloned().ok_or(format!("{} needs {}", flag, what)) };
        match flag.as_str() {
            "--repo" => repo = value("a directory")?,
            "--lean-dir" => lean_dir = value("a directory")?.into(),
            "--verify" => verify = true,
            "--record" => keep = true,
            "--db" => db = Some(value("a path")?),
            "--facts" => facts_at = Some(value("a path")?),
            "--actor" => actor = value("a name")?,
            "--json" => as_json = true,
            "--needs-lean" => needs = true,
            "--unconfirmed" => warn = match value("fail or warn")?.as_str() { "warn" => true, "fail" => false, x => return Err(format!("--unconfirmed is fail or warn, not {}", x)) },
            "--lean" => always = match value("needed or always")?.as_str() { "always" => true, "needed" => false, x => return Err(format!("--lean is needed or always, not {}", x)) },
            other => return Err(format!("unknown argument {}; {}", other, usage)),
        }
        i += 1;
    }
    let cwd = Path::new(&repo);
    let facts_path = facts_at.map(PathBuf::from).unwrap_or_else(|| cwd.join("pw-facts.json"));
    let file = facts_path.file_name().and_then(|n| n.to_str()).unwrap_or("pw-facts.json").to_string();
    let facts = kernel::declared(&facts_path)?;
    if needs {
        println!("{}", if kernel::needs_lean(&facts, always) { "yes" } else { "no" });
        return Ok(0);
    }
    let judge = kernel::Judge { always, gate: lean::Gate::new(lean_dir) };
    // (named as the Python check names it: the directory made absolute)
    let record = db.map(PathBuf::from).unwrap_or_else(|| std::fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf()).join("pw-log.jsonl"));
    let with_lean = kernel::needs_lean(&facts, always);
    // Checking only looks: what it works out is kept in memory, unless --record asks for it to be appended.
    let work = |st: &mut kernel::State| -> R<(Value, Vec<Value>, std::collections::HashSet<(String, String, String)>, std::collections::HashMap<String, String>)> {
        let recorded = st.proofs.clone();       // what the project's record claims Lean proved, before this check adds anything
        let ways = st.ways.clone();
        kernel::premises(&facts, &judge, &file)?;
        kernel::sync(st, &facts, &file);
        if with_lean {
            judge.gate.usable()?;
        }
        let report = kernel::recheck(st, &judge, &facts, cwd)?;
        Ok((report, recorded, ways, st.props()))
    };
    let (report, recorded, ways, props) = if keep {
        kernel::with_record(&record, &actor, work)?
    } else {
        let mut st = kernel::replay(&record)?;
        st.actor = "check".into();
        work(&mut st)?
    };
    if as_json {
        let quiet = report["decisions"].as_array().unwrap().iter().any(|d| {
            let agree = ["current", "re-established"].contains(&s(d, "state"));
            let loose = list(d, "places").iter().any(|p| !p["stands"].as_bool().unwrap_or(false));
            !(agree && !loose) && !(agree && warn)
        });
        // printed as the Python check prints it (indent 1), so that the two can be compared as text
        let mut out = Vec::new();
        let mut ser = serde_json::Serializer::with_formatter(&mut out, serde_json::ser::PrettyFormatter::with_indent(b" "));
        serde::Serialize::serialize(&report, &mut ser).map_err(|e| e.to_string())?;
        println!("{}", String::from_utf8_lossy(&out));
        return Ok(if quiet { 1 } else { 0 });
    }
    let mut bad = show(&report, warn);
    let mut fresh: Vec<String> = vec![];
    for (d, f) in report["decisions"].as_array().unwrap().iter().filter_map(|d| facts.iter().find(|f| f.h == s(d, "h")).map(|f| (d, f))) {
        for p in list(d, "places") {
            let decl = f.places.iter().find(|x| x.at == s(&p, "at"));
            if let Some(Some(how)) = decl.map(|x| &x.reader) {
                if p["stands"].as_bool().unwrap_or(false) && !ways.contains(&(f.h.clone(), s(&p, "at").to_string(), util::pyjson(how, true))) {
                    fresh.push(s(&p, "at").to_string());
                }
            }
        }
    }
    fresh.sort();
    fresh.dedup();
    if !fresh.is_empty() && !keep {
        println!("note: the way {} {} read is not in the record yet. It stands for the text as it is; to have it stand when the text changes, run `pw maintain` (or `pw check --record`) now and commit pw-log.jsonl. No reader is called for that.",
                 cut(&fresh.join(", "), 300), if fresh.len() == 1 { "is" } else { "are" });
    }
    if verify && !with_lean && !judge.gate.available() {
        // Nothing here is judged by a proof: the values are written out and compared as they stand.
        let why = judge.gate.usable().err().unwrap_or_default();
        let why = why.split(". Whether places agree").next().unwrap_or("Lean cannot be run here").to_string();
        println!("{} recorded proof(s) not run again: {}; nothing declared needs Lean", recorded.len(), why);
    } else if verify {
        let jobs: Vec<(String, Vec<(String, String)>, String)> = recorded.iter().map(|p| {
            let f = p["args"][0].as_str().unwrap_or("");
            (s(p, "relation").to_string(), vec![("Prop".to_string(), props.get(f).cloned().unwrap_or_default())], s(p, "proof").to_string())
        }).collect();
        let verdicts = judge.gate.check_many(&jobs, 50);
        let mut refused = 0;
        for (p, v) in recorded.iter().zip(&verdicts).filter(|(_, v)| !v.ok) {
            let args: Vec<String> = list(p, "args").iter().map(|a| format!("'{}'", show_str(a))).collect();
            let reason: String = v.reason.chars().rev().take(300).collect::<Vec<_>>().into_iter().rev().collect();
            println!("FAIL the record contains a proof Lean does not accept: {} [{}]\n       {}", s(p, "relation"), args.join(", "), cut(&reason, 200));
            refused += 1;
        }
        println!("{} recorded proof(s) verified again, {} refused", recorded.len() - refused, refused);
        bad |= refused > 0;
    }
    Ok(if bad { 1 } else { 0 })
}

/// Let a person confirm what an agent said a place says (pw/confirm.py).
fn confirm(args: &[String]) -> R<i32> {
    let (mut repo, mut who, mut reject, mut lean_dir, mut readings, mut ask) = (".".to_string(), None, false, lean::lean_dir(), vec![], false);
    let mut i = 0;
    while i < args.len() {
        let flag = args[i].clone();
        let mut value = |what: &str| { i += 1; args.get(i).cloned().ok_or(format!("{} needs {}", flag, what)) };
        match flag.as_str() {
            "--repo" => repo = value("a directory")?,
            "--lean-dir" => lean_dir = value("a directory")?.into(),
            "--who" => who = Some(value("a name")?),
            "--reject" => reject = true,
            "--ask" => ask = true,
            x if x.starts_with("--") => return Err(format!("unknown argument {}; pw confirm [--repo DIR] [--ask] [--who NAME [--reject] M:...]", x)),
            m => readings.push(m.to_string()),
        }
        i += 1;
    }
    let cwd = Path::new(&repo);
    let record = std::fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf()).join("pw-log.jsonl");
    if !readings.is_empty() {
        let who = who.ok_or("say who is confirming: --who NAME")?;
        for m in &readings {
            kernel::with_record(&record, &who, |st| kernel::sign_off(st, m, &who, !reject).map(|_| ()))?;
            println!("{}{}", if reject { "rejected " } else { "confirmed " }, m);
        }
        return Ok(0);
    }
    // the readings stated by an agent that hold for the files as they are and that no person has confirmed or rejected
    let facts = kernel::declared(&cwd.join("pw-facts.json"))?;
    let judge = kernel::Judge { always: false, gate: lean::Gate::new(lean_dir) };
    let mut st = kernel::replay(&record)?;
    st.actor = "confirm".into();
    kernel::premises(&facts, &judge, "pw-facts.json")?;
    kernel::sync(&mut st, &facts, "pw-facts.json");
    let report = kernel::recheck(&mut st, &judge, &facts, cwd)?;
    let signed = st.signed();
    let mut todo = vec![];
    // --ask: the readings a fact waits on a person for, one by one, each answered as it is shown
    let (mut said, mut asker): (Vec<(String, bool)>, Option<String>) = (vec![], None);
    let stdin = std::io::stdin();
    let answer = |prompt: &str| -> Option<String> {
        use std::io::{BufRead, Write};
        print!("{}", prompt);
        let _ = std::io::stdout().flush();
        let mut line = String::new();
        (stdin.lock().read_line(&mut line).ok()? > 0).then(|| line.trim().to_string())
    };
    if ask {
        asker = who.clone().or_else(|| std::process::Command::new("git").args(["config", "user.name"]).current_dir(cwd).output().ok()
            .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string()).filter(|n| !n.is_empty()));
    }
    'facts: for d in list(&report, "decisions") {
        for p in list(&d, "places") {
            if ask && p["stands"].as_bool().unwrap_or(true) {
                continue;
            }
            if s(&p, "by") == "stated" && !signed.contains(s(&p, "m")) {
                todo.push(s(&p, "m").to_string());
                let (quote, anchor) = st.quote(s(&p, "m"));
                let at = s(&p, "at");
                let shown = match quote {
                    Some(q) if anchor => format!("because it says: {}", util::norm(&q)),
                    Some(q) => format!("for example it says: {}\n   (a list is read off the whole place: compare it with {})", util::norm(&q), at),
                    None => {
                        let passage = String::from_utf8_lossy(&read::locate(at, cwd).unwrap_or_default()).trim().to_string();
                        let more = if passage.chars().count() > 600 { "\n             …" } else { "" };
                        format!("passage:  {}{}", cut(&passage, 600).replace('\n', "\n             "), more)
                    }
                };
                if !ask {
                    println!("{}  {}\n   reads as: {}\n   {}\n", s(&p, "m"), at, s(&p, "reads as"), shown);
                    continue;
                }
                println!("{}: {}\n   {}  ({})\n   a blind reader read it as: {}\n   {}", s(&d, "fact"), s(&d, "text"), at, s(&p, "m"), s(&p, "reads as"), shown);
                let reply = loop {
                    match answer("   Does the place say that? [y]es / [n]o / [s]kip / [q]uit: ").as_deref().map(str::to_lowercase).as_deref() {
                        Some("y" | "yes") => break "y",
                        Some("n" | "no") => break "n",
                        Some("s" | "skip" | "") => break "s",
                        Some("q" | "quit") | None => break "q",
                        _ => continue,
                    }
                };
                println!();
                match reply {
                    "q" => break 'facts,
                    "s" => continue,
                    yes => said.push((s(&p, "m").to_string(), yes == "y")),
                }
            }
        }
    }
    if ask {
        if said.is_empty() {
            println!("nothing was confirmed or rejected");
            return Ok(0);
        }
        let who = match asker {
            Some(w) => w,
            None => answer("Your name, as the record is to keep it: ").filter(|n| !n.is_empty()).ok_or("a confirmation is by someone: give a name (or --who NAME)")?,
        };
        for (m, yes) in &said {
            kernel::with_record(&record, &who, |st| kernel::sign_off(st, m, &who, *yes).map(|_| ()))?;
            println!("{} {} (by {})", if *yes { "confirmed" } else { "rejected " }, m, who);
        }
        println!("Commit pw-log.jsonl: the confirmations are in it.");
        return Ok(0);
    }
    let how = if todo.is_empty() { String::new() } else { format!("; confirm with: pw confirm --who NAME {}", todo.join(" ")) };
    println!("{} reading(s) nobody has confirmed{}", todo.len(), how);
    Ok(0)
}

/// The commands the agent tools use to act on the record without judging anything themselves:
/// `pw state --db PATH` prints the record as replayed; `pw sync --facts PATH --db PATH` claims
/// and withdraws as declared; `pw adopt --db PATH` takes over readings given as JSON lines on stdin.
fn record_tool(name: &str, args: &[String]) -> R<i32> {
    let (mut db, mut facts_at, mut actor, mut lean_dir) = (None, None, "anon".to_string(), lean::lean_dir());
    let mut i = 0;
    while i < args.len() {
        let flag = args[i].clone();
        let mut value = |what: &str| { i += 1; args.get(i).cloned().ok_or(format!("{} needs {}", flag, what)) };
        match flag.as_str() {
            "--db" => db = Some(PathBuf::from(value("a path")?)),
            "--facts" => facts_at = Some(PathBuf::from(value("a path")?)),
            "--actor" => actor = value("a name")?,
            "--lean-dir" => lean_dir = value("a directory")?.into(),
            other => return Err(format!("unknown argument {}; pw {} --db PATH [--facts PATH] [--actor NAME]", other, name)),
        }
        i += 1;
    }
    let db = db.ok_or(format!("pw {} needs --db PATH", name))?;
    match name {
        "state" => {
            let st = kernel::replay(&db)?;
            println!("{}", serde_json::to_string(&st.dump()).unwrap());
        }
        "sync" => {
            let path = facts_at.ok_or("pw sync needs --facts PATH")?;
            let file = path.file_name().and_then(|n| n.to_str()).unwrap_or("pw-facts.json").to_string();
            let facts = kernel::declared(&path)?;
            let judge = kernel::Judge { always: false, gate: lean::Gate::new(lean_dir) };
            kernel::premises(&facts, &judge, &file)?;
            kernel::with_record(&db, &actor, |st| { kernel::sync(st, &facts, &file); Ok(()) })?;
            println!("{}", serde_json::to_string(&facts.iter().map(|f| f.h.clone()).collect::<Vec<_>>()).unwrap());
        }
        _ => {
            let mut text = String::new();
            std::io::Read::read_to_string(&mut std::io::stdin(), &mut text).map_err(|e| e.to_string())?;
            let events: Vec<Value> = text.lines().filter(|l| !l.trim().is_empty()).map(serde_json::from_str).collect::<Result<_, _>>().map_err(|e| e.to_string())?;
            kernel::with_record(&db, &actor, |st| st.adopt(&events))?;
        }
    }
    Ok(0)
}

const WORKFLOW: &str = "name: facts

# Hold the facts declared in pw-facts.json against the files, at every push and pull request.
# The checker is {action}, used as an action at a fixed commit: that one commit fixes the
# checker, its crates and Lean. No agent is used; the job only reads the repository.

on:
  push:
  pull_request:

permissions:
  contents: read

jobs:
  facts:
    runs-on: ubuntu-24.04
    steps:
      - uses: actions/checkout@3d3c42e5aac5ba805825da76410c181273ba90b1        # v7.0.1
        with:
          persist-credentials: false
      - uses: {action}@{pin}
";

/// A first step for a repository that does not use this yet: an empty declaration, the line that
/// keeps both sides of the record when branches merge, and a CI job that runs the check. Nothing
/// that is there already is changed.
/// The commit of this tool that names this executable's release (the release's pin.txt), if it
/// can be asked: the release workflow publishes it once that commit is on main.
fn released_at() -> Option<String> {
    let base = std::env::var("PW_RELEASES").unwrap_or_else(|_| "https://github.com/sugipamo/parallelworld/releases".into());
    let url = format!("{}/download/v{}/pin.txt", base, env!("CARGO_PKG_VERSION"));
    let out = std::process::Command::new("curl").args(["-fsSL", "--max-time", "10", &url]).output().ok().filter(|o| o.status.success())?;
    let text = String::from_utf8_lossy(&out.stdout).to_string();
    let commit = text.lines().find_map(|l| l.strip_prefix("commit="))?.trim().to_string();
    regex::Regex::new(r"^[0-9a-f]{40}$").unwrap().is_match(&commit).then_some(commit)
}

fn init(args: &[String]) -> R<i32> {
    let (mut repo, mut pin, mut action, mut hook) = (".".to_string(), None, "sugipamo/parallelworld".to_string(), false);
    let mut i = 0;
    while i < args.len() {
        let flag = args[i].clone();
        let mut value = |what: &str| { i += 1; args.get(i).cloned().ok_or(format!("{} needs {}", flag, what)) };
        match flag.as_str() {
            "--repo" => repo = value("a directory")?,
            "--pin" => pin = Some(value("a commit")?),
            "--action" => action = value("OWNER/REPO")?,
            "--hook" => hook = true,
            other => return Err(format!("unknown argument {}; pw init [--repo DIR] [--pin COMMIT] [--action OWNER/REPO] [--hook]", other)),
        }
        i += 1;
    }
    let cwd = Path::new(&repo);
    if !cwd.is_dir() {
        return Err(format!("{} is not a directory", repo));
    }
    // the commit to pin the action at: given; or the one this tool's own checkout is at; or the
    // one this executable was built from (a published one, or one installed on its own)
    let (mut built_from, mut named) = (false, false);
    let pin = match pin {
        Some(p) => p,
        None => {
            let here = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
            let head = std::process::Command::new("git").arg("-C").arg(&here).args(["rev-parse", "HEAD"]).output().ok()
                .filter(|o| o.status.success() && here.join("rust").join("Cargo.toml").exists())
                .map(|o| String::from_utf8_lossy(&o.stdout).trim().to_string());
            match head {
                Some(h) => h,
                None if !env!("PW_COMMIT").is_empty() => match released_at() {
                    // the commit whose rust/release.txt names this executable: the job takes it, and builds nothing
                    Some(c) => { named = true; c }
                    None => { built_from = true; env!("PW_COMMIT").to_string() }
                },
                None => return Err("say which commit of this tool the CI job is to use: --pin COMMIT (this build is not in a checkout to take it from)".into()),
            }
        }
    };
    if !regex::Regex::new(r"^[0-9a-f]{40}$").unwrap().is_match(&pin) {
        return Err(format!("--pin is a whole commit id (40 hex digits), not {}: a name such as a branch or tag can be moved", pin));
    }
    let mut said = vec![];
    let mut put = |path: &str, text: &str| -> R<()> {
        let full = cwd.join(path);
        if full.exists() {
            said.push(format!("kept     {} (it is there already)", path));
            return Ok(());
        }
        if let Some(dir) = full.parent() {
            std::fs::create_dir_all(dir).map_err(|e| format!("{}: {}", dir.display(), e))?;
        }
        std::fs::write(&full, text).map_err(|e| format!("{}: {}", full.display(), e))?;
        said.push(format!("wrote    {}", path));
        Ok(())
    };
    put("pw-facts.json", "[]\n")?;
    put(".github/workflows/facts.yml", &WORKFLOW.replace("{action}", &action).replace("{pin}", &pin))?;
    // both branches' readings are kept when they merge: the record is appended to, never rewritten
    let attrs = cwd.join(".gitattributes");
    let now = std::fs::read_to_string(&attrs).unwrap_or_default();
    if now.lines().any(|l| l.split_whitespace().collect::<Vec<_>>() == ["pw-log.jsonl", "merge=union"]) {
        said.push("kept     .gitattributes (pw-log.jsonl merge=union is there already)".into());
    } else {
        let sep = if now.is_empty() || now.ends_with('\n') { "" } else { "\n" };
        std::fs::write(&attrs, format!("{}{}pw-log.jsonl merge=union\n", now, sep)).map_err(|e| format!("{}: {}", attrs.display(), e))?;
        said.push(format!("{} .gitattributes (pw-log.jsonl merge=union)", if now.is_empty() { "wrote   " } else { "added to" }));
    }
    if hook {
        said.push(pre_commit(cwd)?);
    }
    for line in &said {
        println!("{}", line);
    }
    // the job as it is: the one written now, or the one kept, whose pin this run did not change (#28)
    let workflow = std::fs::read_to_string(cwd.join(".github/workflows/facts.yml")).unwrap_or_default();
    let kept_pin = regex::Regex::new(&format!(r"uses:\s*{}@([0-9a-f]{{7,40}})", regex::escape(&action))).unwrap()
        .captures(&workflow).map(|c| c[1].to_string());
    let wrote_workflow = said.iter().any(|l| l.starts_with("wrote") && l.contains("facts.yml"));
    match kept_pin {
        Some(p) if !wrote_workflow && !pin.starts_with(&p) && !p.starts_with(&pin) => {
            println!("\nThe CI job uses {}@{}, kept as it is. {} {}: to move up, change the commit on its uses: line.",
                     action, &p[..p.len().min(12)],
                     if named { "This executable's release is named by" } else if built_from { "This executable was built from" } else { "This tool's checkout is at" }, &pin[..12]);
        }
        Some(_) if !wrote_workflow => println!("\nThe CI job uses {}@{}, kept as it is.", action, &pin[..12]),
        None if !wrote_workflow => {}
        _ => {
            println!("\nThe CI job uses {}@{}{}.", action, &pin[..12],
                     if named { " (the commit that names this executable's release: the job takes the published executable)" }
                     else if built_from { " (the commit this executable was built from)" } else { "" });
            if built_from {
                println!("A later commit whose rust/release.txt names this version lets the job take the published executable instead of building it (about a minute and a half).");
            }
        }
    }
    if std::env::var_os("PW_START").is_some() {
        return Ok(0);                       // (pw start takes the next steps itself)
    }
    // a repository that has facts already is past the first steps: what is left to say is how it stands
    let declared = std::fs::read_to_string(cwd.join("pw-facts.json")).ok().and_then(|x| serde_json::from_str::<Value>(&x).ok())
        .and_then(|v| v.as_array().map(|a| a.len())).unwrap_or(0);
    if declared > 0 {
        println!("{} fact(s) are declared here already: pw check --repo {} says how they stand.", declared, repo);
        return Ok(0);
    }
    println!("Next:");
    println!("  1. declare what this repository states in more than one place, in pw-facts.json (pw help facts),");
    println!("     or have an agent propose facts: pw discover --repo {} --new --apply", repo);
    println!("  2. have the places read: pw maintain --repo {}   (a blind reader reads what no pattern can)", repo);
    println!("  3. commit pw-facts.json, pw-log.jsonl, .gitattributes and .github/workflows/facts.yml");
    println!("pw start --repo {} takes these steps in turn, saying first what each may cost.", repo);
    Ok(0)
}

const USAGE: &str = "pw: keep what a repository states in several places saying the same thing (parallelworld)

  pw start   [--repo DIR] [--yes]             the way in: set up, propose facts, measure, read, check
  pw check   [--repo DIR]                     hold the declared facts (pw-facts.json) against the files
  pw confirm [--repo DIR] [--who NAME [--reject] M:...]
                                              the readings nobody has confirmed; confirm or reject them
  pw init    [--repo DIR] [--pin COMMIT]      a first step for a repository that does not use this yet
  pw version
  pw help [COMMAND]                           (pw help facts: how pw-facts.json is written)

With agents (the `claude` command; they cost money, and say what they spent):
  pw maintain  [--repo DIR]                   have a blind reader read what is not read yet
  pw calibrate [--repo DIR] [--model M]       measure a reader on planted changes, with known answers
  pw discover  [--repo DIR] [--new] [--apply] look for places a fact is stated that are not declared
  pw propagate [--repo DIR] [--apply]         write what was laid down into the places that say otherwise

Not for typing by hand: mcp, kernel, lean, state, sync, adopt.
";

const CHECK_USAGE: &str = "pw check: hold the declared facts against the files as they are now

  --repo DIR             the repository (default: .); its pw-facts.json and pw-log.jsonl
  --facts PATH           another declaration;  --db PATH  another record
  --verify               run the record's proofs through Lean again instead of believing them
  --unconfirmed warn     a fact whose places agree but rest on a reading no rule lets stand: a warning
  --lean always          put every comparison to Lean (by default only what has to be worked out)
  --json                 what was found, as JSON
  --needs-lean           only say yes or no: does anything declared need Lean?
  --record [--actor NAME]  append what was computed to the record (a check only reads it otherwise)
  --lean-dir DIR         the Lean project (default: the one next to this tool, or PW_LEAN_DIR)

Exit status: 0 every fact holds; 1 something needs attention; 2 the check could not be made.
";

const CONFIRM_USAGE: &str = "pw confirm: let a person confirm what an agent said a place says

  pw confirm [--repo DIR]                         the readings nobody has confirmed, each beside its passage
  pw confirm [--repo DIR] --who NAME M:... M:...  confirm these readings (they hold for the text as it is)
  pw confirm [--repo DIR] --who NAME --reject M:...
  pw confirm [--repo DIR] --ask [--who NAME]      the readings a fact waits on a person for, one by one:
                                                  each shown with its passage, answered y / n / s(kip) / q(uit)
";

const FACTS_USAGE: &str = r#"pw help facts: how pw-facts.json declares what a repository states in several places

pw-facts.json, at the root of the repository, is a list of facts. A fact is one thing (a default, a
version, a limit, a list of names) and the places that state it:

  [{"name": "default port", "type": "Nat",
    "gloss": "the port the server listens on unless told otherwise",
    "places": ["README.md::Running",
               {"at": "src/config.py::PORT", "read": {"python": "value", "as": "nat"}}]}]

  name      what the fact is called (a person reads it; keep it once chosen: the record is by name and type)
  type      String, Nat, Int, List String or List Nat (a Lean type)
  gloss     the question a blind reader of each place is asked: say what the value is, how it is
            written (units, prefixes) and what it covers; changing it asks the readers again
  places    each a path ("CHANGES.md"), or a part of a file: path::Heading (Markdown, reStructuredText), path::NAME or
            path::Class.method (Python), path::key.sub (JSON). A place without "read" is read by an
            agent (pw maintain) or a person; one with "read" is computed
  "some": true          the place lists only some entries of a list (each has to be in the whole)
  "instructions": [{"is": VALUE, "by": "alice"}]   a value a person laid down; places are held against it
  "defined": {"from": ["other fact"], "as": "fun xs => xs.length"}   a value that follows from other facts (needs Lean)

Ways of reading ("read"):
  {"find": "PORT = (\d+)", "as": "nat"}     a regular expression with one group, matching exactly once
                                            ("each": true: matching at every place the file states it, all the same)
  {"find_all": "`(\w+)`", "sort": true}     every match, as a list; "within": "...(...)..." narrows where to look
  {"python": "value" | "strings" | "keys" | "names"}   a literal, its strings, a dict's keys, the functions defined
  {"data": "package.version"}               a dotted path into a TOML, JSON or YAML file ("keys": true for the keys)
  {"rust": "value" | "strings" | "names" | "fields" | "arms", "item": "NAME"}
                                            "item": "Config" is the type itself; "impl Config" its impl blocks
                                            (since 0.16: the functions of a type are in "impl Config")
  {"table": "Column"}                       a column of the one Markdown table in the place that has it
  "as": string, nat, int or permille (0.9 read as 900); "sort": true compares a list sorted

pw discover --new --apply has an agent propose facts, each place checked against its file; pw start does that
for a repository with none. The whole account (in Japanese): docs/spec.md, section 2, in
https://github.com/sugipamo/parallelworld
"#;

const MAINTAIN_USAGE: &str = "pw maintain: have the places read that are not read as they are now

  pw maintain [--repo DIR] [--model M] [--second-model M] [--budget DOLLARS]

A blind reader (a `claude` session whose only tools are pw mcp's) is shown each place nobody has
read and asked what it says, not what it should say; and each place a pattern reads that no blind
reader has looked at, as it is now. Where the model is measured here (pw-calibration.json), places
read only by readers not measured are read by it too. With a second model (--second-model M,
default claude-sonnet-5-5, \"\" for none), what rests on one reader is read by another. What
was read, as it is now, is not paid for again. Then the facts are held against the files.

  --model M          the reader (default claude-opus-5-5)
  --budget DOLLARS   the most one session may spend (default 3)
";

const CALIBRATE_USAGE: &str = "pw calibrate: measure a reader on passages whose answers are known

  pw calibrate [--repo DIR] [--model M] [--per-place 5] [--decoys 30] [--twice 2] [--seed 0]
               [--budget 2] [--parallel 4] [--passages auto|repo|bundled]

Changes are planted in the passages readers have read (a value replaced, an entry renamed, a row
taken out), and each changed passage is shown to a blind reader: does it read what is there now?
Decoys (a place asked about a fact it does not state) should be declined. The counts go into
pw-calibration.json, which pw-rules.json holds against its bar. Where the repository gives fewer
than 27 planted changes, passages that come with this tool make up the rest (--passages auto).
";

const PROPAGATE_USAGE: &str = "pw propagate: write what was laid down into the places that say otherwise

  pw propagate [--repo DIR] [--suppose 'FACT NAME=VALUE' ...] [--apply]
               [--agent [--model M] [--reader-model M] [--budget DOLLARS]] [--json]

For a fact with an instruction (or a definition), each place against it gets the value: a place a
simple pattern reads is written mechanically and read back by the pattern; any other is left to
change by hand or, with --agent, an agent proposes the new text, taken only if it is an edit, no
other declared place reads differently afterwards, and the place read back gives the value.
Nothing is written without --apply. --suppose tries a value nobody laid down.
";

const START_USAGE: &str = "pw start: the way in, one step at a time

  pw start [--repo DIR] [--yes] [--model M] [--second-model M] [--budget DOLLARS]

Does what is not done yet, and says what each step costs before it is taken: pw init; facts
proposed by an agent (pw discover --new), if none are declared; pw calibrate, if the reader is not
measured here; pw maintain; and pw check. Where a fact then waits on a person (a reading no rule
lets stand), each such reading is shown with its passage to be confirmed or rejected (pw confirm
--ask), if there is a terminal to answer at. With --second-model, that model is measured too and
reads what rests on one reader, so that such a reading can stand without a person. Run it again to go on from where it stopped. Without
--yes, it stops before each step that calls an agent and says how to go on.
";

const INIT_USAGE: &str = "pw init: a first step for a repository

  pw init [--repo DIR] [--pin COMMIT] [--action OWNER/REPO] [--hook]

Writes what is missing of: an empty pw-facts.json, the .gitattributes line that keeps both sides
of the record when branches merge, and .github/workflows/facts.yml, a CI job that runs this tool
as an action pinned to a commit (by default the commit of this tool's checkout). Changes nothing
that is there. With --hook, also a git pre-commit hook that runs pw check before each commit: a
fact whose places disagree stops the commit (git commit --no-verify skips it once).
";

/// The git hook that holds the declared facts against the files before each commit (pw init --hook).
const PRE_COMMIT: &str = r#"#!/bin/sh
# parallelworld: hold the declared facts against the files before a commit (written by pw init --hook).
# A fact whose places say different things stops the commit; a reading no rule lets stand yet is
# only warned about (the CI job holds those). What is checked is the files as they are in the
# working tree, staged or not. To commit regardless, once: git commit --no-verify
command -v pw >/dev/null 2>&1 || { echo "pre-commit: pw is not on PATH; the facts are not checked" >&2; exit 0; }
pw check --repo "$(git rev-parse --show-toplevel)" --unconfirmed warn
code=$?
if [ "$code" -eq 2 ]; then
    echo "pre-commit: the facts could not be checked (see above); committing anyway" >&2
    exit 0
fi
[ "$code" -eq 0 ] || echo "pre-commit: the declared facts do not hold (see above). Fix the places, or commit with --no-verify" >&2
exit "$code"
"#;

fn pre_commit(repo: &Path) -> R<String> {
    let dir = std::process::Command::new("git").args(["rev-parse", "--git-path", "hooks"]).current_dir(repo).output().ok()
        .filter(|o| o.status.success()).map(|o| repo.join(String::from_utf8_lossy(&o.stdout).trim()))
        .ok_or("--hook: this is not a git repository")?;
    let path = dir.join("pre-commit");
    if path.exists() {
        return Ok(format!("kept     {} (there is a pre-commit hook already; add `pw check --repo . --unconfirmed warn` to it)", path.display()));
    }
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {}", dir.display(), e))?;
    std::fs::write(&path, PRE_COMMIT).map_err(|e| format!("{}: {}", path.display(), e))?;
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).map_err(|e| format!("{}: {}", path.display(), e))?;
    Ok(format!("wrote    {} (pw check before each commit; git commit --no-verify skips it once)", path.display()))
}

/// Options the agent commands share, from the command line.
fn agent_opts(args: &[String], usage: &str) -> R<(agent::Opts, Vec<(String, String)>)> {
    let mut o = agent::Opts { repo: PathBuf::from("."), lean_dir: lean::lean_dir(), model: agent::MODEL.into(), second: agent::SECOND.into(), budget: 3.0 };
    let mut rest = vec![];
    let mut i = 0;
    while i < args.len() {
        let flag = args[i].clone();
        let mut value = |what: &str| { i += 1; args.get(i).cloned().ok_or(format!("{} needs {}", flag, what)) };
        match flag.as_str() {
            "--repo" => o.repo = PathBuf::from(value("a directory")?),
            "--lean-dir" => o.lean_dir = PathBuf::from(value("a directory")?),
            "--model" => o.model = value("a model")?,
            "--second-model" | "--confirm-model" => o.second = value("a model, or \"\" for none")?,
            "--budget" => o.budget = value("an amount in dollars")?.parse().map_err(|_| "--budget is an amount in dollars".to_string())?,
            x if x.starts_with("--") => {
                // the command's own options: --flag or --flag VALUE
                let v = args.get(i + 1).filter(|v| !v.starts_with("--")).cloned();
                if v.is_some() { i += 1; }
                rest.push((x.to_string(), v.unwrap_or_default()));
            }
            other => return Err(format!("unknown argument {}; {}", other, usage)),
        }
        i += 1;
    }
    o.repo = std::fs::canonicalize(&o.repo).map_err(|e| format!("{}: {}", o.repo.display(), e))?;
    Ok((o, rest))
}

fn maintain(args: &[String]) -> R<i32> {
    let usage = "pw maintain [--repo DIR] [--model M] [--second-model M] [--budget DOLLARS]";
    let (o, rest) = agent_opts(args, usage)?;
    if let Some((x, _)) = rest.first() {
        return Err(format!("unknown argument {}; {}", x, usage));
    }
    agent::maintain(&o)
}

fn calibrate(args: &[String]) -> R<i32> {
    let usage = "pw calibrate [--repo DIR] [--model M] [--per-place 5] [--decoys 30] [--twice 2] [--seed 0] [--budget 2] [--parallel 4] [--passages auto|repo|bundled]";
    let (o, rest) = agent_opts(args, usage)?;
    let mut c = calibrate::CalOpts { repo: o.repo, lean_dir: o.lean_dir, model: o.model, per_place: 5, decoys: 30, twice: 2, seed: 0,
                                     budget: if args.iter().any(|a| a == "--budget") { o.budget } else { 2.0 }, parallel: 4, passages: "auto".into() };
    for (k, v) in rest {
        let num = |v: &str| v.parse::<u64>().map_err(|_| format!("{} is a number", k));
        match k.as_str() {
            "--per-place" => c.per_place = num(&v)? as usize,
            "--decoys" => c.decoys = num(&v)? as usize,
            "--twice" => c.twice = num(&v)? as usize,
            "--seed" => c.seed = num(&v)?,
            "--parallel" => c.parallel = num(&v)? as usize,
            "--passages" if ["auto", "repo", "bundled"].contains(&v.as_str()) => c.passages = v,
            _ => return Err(format!("unknown argument {}; {}", k, usage)),
        }
    }
    calibrate::calibrate(&c)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let help = |a: &[String]| a.iter().any(|x| x == "--help" || x == "-h");
    let usage = |which: Option<&str>| {
        print!("{}", match which { Some("check") => CHECK_USAGE, Some("confirm") => CONFIRM_USAGE, Some("init") => INIT_USAGE,
                                   Some("maintain") => MAINTAIN_USAGE, Some("calibrate") => CALIBRATE_USAGE, Some("propagate") => PROPAGATE_USAGE,
                                   Some("start") => START_USAGE, Some("discover") => discover::HELP,
                                   Some("facts") => FACTS_USAGE, _ => USAGE });
        std::process::exit(0)
    };
    match args.first().map(String::as_str) {
        None => usage(None),
        Some("help" | "--help" | "-h") => usage(args.get(1).map(String::as_str)),
        Some(c @ ("check" | "confirm" | "init" | "maintain" | "calibrate" | "propagate" | "start")) if help(&args[1..]) => usage(Some(c)),
        Some(x) if x.starts_with("--") && help(&args) => usage(Some("check")),
        _ => {}
    }
    let result = match args.first().map(String::as_str) {
        Some("confirm") => confirm(&args[1..]),
        Some("mcp") => Ok(mcp::serve()),
        Some("maintain") => maintain(&args[1..]),
        Some("calibrate") => calibrate(&args[1..]),
        Some("discover") => discover::command(&args[1..]),
        Some("propagate") => propagate::command(&args[1..]),
        Some("start") => start::command(&args[1..]),
        Some("init") => init(&args[1..]),
        Some("version") => {
            println!("parallelworld {}", env!("CARGO_PKG_VERSION"));
            if !env!("PW_COMMIT").is_empty() {
                println!("built from {}", env!("PW_COMMIT"));
            }
            Ok(0)
        }
        Some("kernel") => Ok(ops::kernel()),
        Some("lean") => Ok(ops::lean()),
        Some(x @ ("state" | "sync" | "adopt")) => record_tool(x, &args[1..]),
        Some("check") => run(&args[1..]),
        _ => run(&args[..]),
    };
    match result {
        Ok(code) => std::process::exit(code),
        Err(e) => {
            eprintln!("pw: {}", e.replace(kernel::GATE, ""));
            std::process::exit(2);
        }
    }
}
