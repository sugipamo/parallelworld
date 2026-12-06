//! Finding the place a declaration names, and reading a value off it.
use crate::util::*;
use regex::RegexBuilder;
use rustpython_parser::ast::{self, Constant, Expr, Ranged, Stmt};
use serde_json::{json, Map, Value};
use std::path::Path;

pub fn rx(pattern: &str) -> R<regex::Regex> {
    RegexBuilder::new(pattern).multi_line(true).build().map_err(|e| format!("a pattern is not a regular expression: {}", e))
}

// ---- places ---------------------------------------------------------------------------------

/// The section headings of a reStructuredText text: (first line of the heading, its title, its
/// level). A title is underlined (and maybe overlined) with one punctuation character repeated at
/// least as long as the title; levels follow the order in which the styles first appear.
pub fn rst_headings(text: &str) -> Vec<(usize, String, usize)> {
    let lines: Vec<&str> = text.lines().collect();
    let adorn = |l: &str| -> Option<char> {
        let l = l.trim_end();
        let c = l.chars().next()?;
        ("=-`:'\"~^_*+#<>.".contains(c) && l.chars().all(|x| x == c) && l.chars().count() >= 2).then_some(c)
    };
    let (mut styles, mut out): (Vec<(char, bool)>, Vec<(usize, String, usize)>) = (vec![], vec![]);
    let mut i = 0;
    while i + 1 < lines.len() {
        let (title, under) = (lines[i].trim_end(), lines[i + 1]);
        let fits = |_: char| under.trim_end().chars().count() >= title.chars().count();
        match adorn(under) {
            // (a title under an overline may be inset: " Title " between two lines of stars)
            Some(c) if !title.trim().is_empty() && adorn(title.trim()).is_none() && fits(c)
                && (!title.starts_with(char::is_whitespace) || (i > 0 && adorn(lines[i - 1]) == Some(c))) => {
                let over = i > 0 && adorn(lines[i - 1]) == Some(c);
                let style = (c, over);
                let level = styles.iter().position(|s| *s == style).unwrap_or_else(|| { styles.push(style); styles.len() - 1 });
                out.push((if over { i - 1 } else { i }, title.trim().to_string(), level));
                i += 2;
            }
            _ => i += 1,
        }
    }
    out
}

/// The section of a reStructuredText text with this title, down to the next heading of its level or above.
pub fn rst_section(text: &str, title: &str) -> Option<String> {
    let heads = rst_headings(text);
    let k = heads.iter().position(|(_, t, _)| t == title.trim())?;
    let (start, _, level) = heads[k];
    let end = heads[k + 1..].iter().find(|(_, _, l)| *l <= level).map(|(i, _, _)| *i);
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    Some(lines[start..end.unwrap_or(lines.len())].concat())
}

/// The headings of a Markdown text: (the line it starts on, its title, its level). Both kinds: a
/// line starting with `#`s, and a line of text underlined with `=` (level 1) or `-` (level 2).
/// Not inside a fenced block (``` or ~~~) or front matter (between `---` lines at the top).
pub fn md_headings(text: &str) -> Vec<(usize, String, usize)> {
    let atx = regex::Regex::new(r"^ {0,3}(#{1,6})(?:\s+(.*?))?\s*$").unwrap();
    let lines: Vec<&str> = text.lines().collect();
    let mut out = vec![];
    let mut fence: Option<&str> = None;
    let mut i = 0;
    if lines.first().map_or(false, |l| l.trim_end() == "---") {
        i = 1 + lines.iter().skip(1).position(|l| matches!(l.trim_end(), "---" | "...")).map_or(lines.len(), |k| k + 1);
    }
    let underline = |l: &str| -> Option<usize> {
        let t = l.trim();
        if l.starts_with("    ") || t.is_empty() {
            None
        } else if t.chars().all(|c| c == '=') {
            Some(1)
        } else if t.chars().all(|c| c == '-') && t.len() >= 2 {
            Some(2)
        } else {
            None
        }
    };
    while i < lines.len() {
        let line = lines[i];
        let t = line.trim_start();
        if let Some(f) = fence {
            if t.starts_with(f) {
                fence = None;
            }
            i += 1;
            continue;
        }
        if t.starts_with("```") || t.starts_with("~~~") {
            fence = Some(&t[..3]);
            i += 1;
            continue;
        }
        if let Some(m) = atx.captures(line) {
            let title = m.get(2).map_or("", |x| x.as_str());
            let title = regex::Regex::new(r"\s+#+$").unwrap().replace(title, "").trim().to_string();
            out.push((i, title, m[1].len()));
            i += 1;
            continue;
        }
        // a line of text right under a blank line (or the top), underlined
        let text_line = !t.is_empty() && !line.starts_with("    ") && !["> ", "- ", "* ", "+ ", "|"].iter().any(|p| t.starts_with(p));
        let after_blank = i == 0 || lines[i - 1].trim().is_empty();
        if text_line && after_blank && i + 1 < lines.len() {
            if let Some(level) = underline(lines[i + 1]) {
                out.push((i, t.trim_end().to_string(), level));
                i += 2;
                continue;
            }
        }
        i += 1;
    }
    out
}

/// The section of a Markdown text with this title, down to the next heading of its level or above.
pub fn md_section(text: &str, title: &str) -> Option<String> {
    let heads = md_headings(text);
    let k = heads.iter().position(|(_, t, _)| t == title.trim())?;
    let (start, _, level) = heads[k];
    let end = heads[k + 1..].iter().find(|(_, _, l)| *l <= level).map(|h| h.0);
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    Some(lines[start..end.unwrap_or(lines.len())].concat())
}

pub fn json_part(text: &str, keys: &str) -> Option<String> {
    let mut part: Value = serde_json::from_str(text).ok()?;
    for key in keys.split('.') {
        part = match part {
            Value::Array(a) => a.get(key.parse::<usize>().ok()?)?.clone(),
            Value::Object(o) => o.get(key)?.clone(),
            _ => return None,
        };
    }
    Some(pyjson(&part, true))
}

pub fn parse_python(text: &str) -> Option<Vec<Stmt>> {
    match rustpython_parser::parse(text, rustpython_parser::Mode::Module, "<place>").ok()? {
        ast::Mod::Module(m) => Some(m.body),
        _ => None,
    }
}

fn stmt_name(s: &Stmt) -> Option<&str> {
    match s {
        Stmt::FunctionDef(f) => Some(f.name.as_str()),
        Stmt::AsyncFunctionDef(f) => Some(f.name.as_str()),
        Stmt::ClassDef(c) => Some(c.name.as_str()),
        _ => None,
    }
}

fn stmt_body(s: &Stmt) -> &[Stmt] {
    match s {
        Stmt::FunctionDef(f) => &f.body,
        Stmt::AsyncFunctionDef(f) => &f.body,
        Stmt::ClassDef(c) => &c.body,
        _ => &[],
    }
}

/// The source of a definition or assignment, by dotted name (Class.method).
pub fn py_part(text: &str, name: &str) -> Option<String> {
    let module = parse_python(text)?;
    let mut body: &[Stmt] = &module;
    let mut node: Option<&Stmt> = None;
    for part in name.split('.') {
        node = body.iter().find(|n| {
            stmt_name(n) == Some(part)
                || matches!(n, Stmt::Assign(a) if a.targets.iter().any(|t| matches!(t, Expr::Name(x) if x.id.as_str() == part)))
        });
        body = stmt_body(node?);
    }
    let r = node?.range();
    Some(text[usize::from(r.start())..usize::from(r.end())].to_string())
}

fn part_of(path: &str, part: &str, text: &str) -> Option<String> {
    if path.ends_with(".md") || path.ends_with(".markdown") {
        md_section(text, part)
    } else if path.ends_with(".rst") {
        rst_section(text, part)
    } else if path.ends_with(".json") {
        json_part(text, part)
    } else if path.ends_with(".py") {
        py_part(text, part)
    } else {
        None
    }
}

/// The content a subject names, as bytes; None if the file is not there.
pub fn locate(subject: &str, cwd: &Path) -> Option<Vec<u8>> {
    let (path, part) = subject.split_once("::").unwrap_or((subject, ""));
    let full = cwd.join(path);
    if !full.is_file() {
        return None;
    }
    let raw = std::fs::read(full).ok()?;
    if !part.is_empty() {
        if let Ok(text) = std::str::from_utf8(&raw) {
            if let Some(found) = part_of(path, part, text) {
                return Some(found.into_bytes());
            }
        }
    }
    Some(raw)
}

/// Why a declared place cannot be found as named, or None.
pub fn unreadable(subject: &str, cwd: &Path) -> Option<String> {
    let (path, part) = subject.split_once("::").unwrap_or((subject, ""));
    let full = cwd.join(path);
    if !full.is_file() {
        return Some(format!("{} is no longer there", path));
    }
    if part.is_empty() || !(path.ends_with(".md") || path.ends_with(".markdown") || path.ends_with(".rst") || path.ends_with(".json") || path.ends_with(".py")) {
        return None;
    }
    let found = std::fs::read(full).ok().and_then(|raw| String::from_utf8(raw).ok()).and_then(|text| part_of(path, part, &text));
    if found.is_some() { None } else { Some(format!("{} no longer has a part named '{}'", path, part)) }
}

pub fn subject_id(subject: &str, cwd: &Path) -> String {
    match locate(subject, cwd) {
        Some(content) => format!("{}@{}", subject, hex10(&content)),
        None => subject.to_string(),
    }
}

pub fn anchored(quote: &str, subject: &str, cwd: &Path) -> bool {
    locate(subject, cwd).map_or(false, |c| norm(&String::from_utf8_lossy(&c)).contains(&norm(quote)))
}

// ---- ways of reading ------------------------------------------------------------------------

const KINDS: [&str; 4] = ["string", "nat", "int", "permille"];

fn flag(r: &Map<String, Value>, key: &str) -> bool {
    r.get(key).and_then(Value::as_bool).unwrap_or(false)
}

/// The way of reading a place that its declaration describes ("read" in pw-facts.json), in
/// the form the record keeps it in. Any of them may say how the names it reads are spelled where
/// they are stated (`spell`, `names`): the place writes `TimeCpu` for what users write `time_cpu`.
pub fn reader(read: &Value, at: &str) -> R<Value> {
    let Some(r) = read.as_object() else { return reader_of(read, at) };
    let (spell, names) = (r.get("spell"), r.get("names"));
    if spell.is_none() && names.is_none() {
        return reader_of(read, at);
    }
    let mut rest = r.clone();
    rest.remove("spell");
    rest.remove("names");
    let mut out = reader_of(&Value::Object(rest), at)?;
    if out.get("as").and_then(Value::as_str).unwrap_or("string") != "string" {
        return Err(format!("{}: \"spell\" and \"names\" go with names, read \"as\": \"string\"", at));
    }
    if let Some(x) = spell {
        let how = x.as_str().filter(|h| SPELLINGS.contains(h)).ok_or_else(|| format!("{}: \"spell\" is one of {}", at, pylist(&SPELLINGS)))?;
        out["spell"] = json!(how);
    }
    if let Some(x) = names {
        let ok = x.as_object().map_or(false, |o| !o.is_empty() && o.iter().all(|(k, v)| !k.is_empty() && v.as_str().map_or(false, |v| !v.is_empty())));
        if !ok {
            return Err(format!("{}: \"names\" is an object from a name as the place writes it to the name as users write it, {{\"orgmode\": \"org-mode\"}}", at));
        }
        out["names"] = x.clone();
    }
    Ok(out)
}

/// How a name is written: in words joined by _ (snake), by - (kebab), or all in small or capital letters.
pub const SPELLINGS: [&str; 4] = ["snake", "kebab", "lower", "upper"];

/// The words of a name: split at what is not a letter or digit, and where a capital letter starts
/// a word (TimeCpu, HTTPServer: HTTP, Server).
pub fn words(name: &str) -> Vec<String> {
    let cs: Vec<char> = name.chars().collect();
    let (mut out, mut cur) = (vec![], String::new());
    for i in 0..cs.len() {
        let c = cs[i];
        if !c.is_alphanumeric() {
            if !cur.is_empty() { out.push(std::mem::take(&mut cur)); }
            continue;
        }
        let prev = if i > 0 { Some(cs[i - 1]) } else { None };
        let next = cs.get(i + 1).copied();
        let starts = c.is_uppercase() && prev.map_or(false, |p| p.is_lowercase() || p.is_ascii_digit()
            || (p.is_uppercase() && next.map_or(false, |n| n.is_lowercase())));
        if starts && !cur.is_empty() {
            out.push(std::mem::take(&mut cur));
        }
        cur.push(c);
    }
    if !cur.is_empty() { out.push(cur); }
    out
}

/// A name read off a place, as users write it: by `names` where it is listed there, else by `spell`.
pub fn spelled(rd: &Value, name: &str) -> String {
    if let Some(to) = rd.get("names").and_then(|n| n.get(name)).and_then(Value::as_str) {
        return to.to_string();
    }
    let lower = |w: &Vec<String>, sep: &str| w.iter().map(|x| x.to_lowercase()).collect::<Vec<_>>().join(sep);
    match rd.get("spell").and_then(Value::as_str) {
        Some("snake") => lower(&words(name), "_"),
        Some("kebab") => lower(&words(name), "-"),
        Some("lower") => name.to_lowercase(),
        Some("upper") => name.to_uppercase(),
        _ => name.to_string(),
    }
}

fn reader_of(read: &Value, at: &str) -> R<Value> {
    let r = read.as_object().ok_or_else(|| format!("{}: \"read\" is an object", at))?;
    let kind = r.get("as").and_then(Value::as_str).unwrap_or("string");
    if !KINDS.contains(&kind) {
        let mut kinds = KINDS.to_vec();
        kinds.sort();
        return Err(format!("a value is one of {}, not {}", pylist(&kinds), pyrepr(kind)));
    }
    let known = |allowed: &[&str]| -> R<()> {
        let mut extra: Vec<&String> = r.keys().filter(|k| !allowed.contains(&k.as_str())).collect();
        extra.sort();
        if extra.is_empty() { Ok(()) } else { Err(format!("{}: unknown keys in \"read\": {}", at, pylist(&extra))) }
    };
    let ext = Path::new(at.split("::").next().unwrap()).extension().and_then(|e| e.to_str()).unwrap_or("");
    if r.contains_key("table") {
        // a column of a Markdown table (every cell), or one cell of it: the row whose first cell is `row`
        known(&["table", "row", "as", "sort", "unique"])?;
        if !["md", "markdown"].contains(&ext) {
            return Err(format!("{}: \"table\" reads a Markdown file", at));
        }
        let column = r["table"].as_str().filter(|c| !c.trim().is_empty()).ok_or("\"table\" is the heading of a column")?;
        let mut out = Map::new();
        out.insert("language".into(), json!("table"));
        out.insert("column".into(), json!(column.trim()));
        if let Some(row) = r.get("row") {
            out.insert("row".into(), json!(row.as_str().ok_or("\"row\" is the first cell of a row")?.trim()));
        } else {
            out.insert("sort".into(), json!(flag(r, "sort")));
            out.insert("unique".into(), json!(flag(r, "unique")));
        }
        out.insert("as".into(), json!(kind));
        return Ok(Value::Object(out));
    }
    if r.contains_key("rust") {
        known(&["rust", "item", "as", "sort", "unique"])?;
        if ext != "rs" || at.contains("::") {
            return Err(format!("{}: \"rust\" reads a whole .rs file; name the item with \"item\"", at));
        }
        let take = r["rust"].as_str().unwrap_or("");
        if !["value", "strings", "names", "fields", "arms"].contains(&take) {
            return Err(format!("\"rust\" is one of value, strings, names, fields, arms; not {}", pyrepr(take)));
        }
        let item = r.get("item").and_then(Value::as_str).filter(|i| !i.is_empty()).ok_or("\"rust\" needs \"item\": the name of a const, static, fn, enum, struct, impl or mod (a::b inside mods)")?;
        return Ok(json!({ "language": "rust", "take": take, "item": item, "as": kind, "sort": flag(r, "sort"), "unique": flag(r, "unique") }));
    }
    if r.contains_key("python") || r.contains_key("data") {
        known(&["python", "data", "as", "sort", "unique", "keys", "public", "decorator", "call", "with", "keyword"])?;
        if r.contains_key("python") == r.contains_key("data") {
            return Err("give exactly one of python and data".into());
        }
        let mut out = Map::new();
        out.insert("as".into(), json!(kind));
        out.insert("sort".into(), json!(flag(r, "sort")));
        out.insert("unique".into(), json!(flag(r, "unique")));
        if let Some(take) = r.get("python") {
            if ext != "py" {
                return Err(format!("{}: \"python\" reads a .py file", at));
            }
            let take = take.as_str().unwrap_or("");
            if !["value", "strings", "keys", "names", "keyword"].contains(&take) {
                return Err(format!("\"python\" is one of value, strings, keys, names, keyword; not {}", pyrepr(take)));
            }
            out.insert("language".into(), json!("python"));
            out.insert("take".into(), json!(take));
            if take == "names" {
                out.insert("public".into(), json!(flag(r, "public")));
                if let Some(d) = r.get("decorator").and_then(Value::as_str) {
                    out.insert("decorator".into(), json!(d));
                }
            } else if flag(r, "public") || r.contains_key("decorator") {
                return Err("\"public\" and \"decorator\" go with \"python\": \"names\"".into());
            }
            if take == "keyword" {
                let (Some(call), Some(keyword)) = (r.get("call").and_then(Value::as_str), r.get("keyword").and_then(Value::as_str)) else {
                    return Err("\"python\": \"keyword\" needs \"call\" and \"keyword\" (and \"with\", to say which call)".into());
                };
                out.insert("call".into(), json!(call));
                out.insert("keyword".into(), json!(keyword));
                if let Some(w) = r.get("with") {
                    if !w.is_null() {
                        out.insert("with".into(), w.clone());
                    }
                }
            } else if r.contains_key("call") || r.contains_key("keyword") || r.contains_key("with") {
                return Err("\"call\", \"with\" and \"keyword\" go with \"python\": \"keyword\"".into());
            }
        } else {
            if at.contains("::") {
                return Err(format!("{}: \"data\" reads a whole file; put the path into \"data\", not after ::", at));
            }
            let fmt = match ext {
                "toml" | "lock" => "toml",
                "json" => "json",
                "yml" | "yaml" => "yaml",
                _ => return Err("\"data\" reads a .toml, .json or .yaml file (or a .lock file written as TOML)".into()),
            };
            let path = r["data"].as_str().unwrap_or("");
            let step = regex::Regex::new(r"^(\*|[^.\[\]=*]+(\[[^.\[\]=*]+=[^.\[\]]*\])?)$").unwrap();
            if path.is_empty() || !path.split('.').all(|s| step.is_match(s)) {
                return Err(format!("\"data\" is a dotted path such as package.version, tasks.*, package[name=x].version; not {}", pyrepr(path)));
            }
            out.insert("language".into(), json!("data"));
            out.insert("format".into(), json!(fmt));
            out.insert("path".into(), json!(path));
            out.insert("keys".into(), json!(flag(r, "keys")));
        }
        return Ok(Value::Object(out));
    }
    known(&["find", "find_all", "as", "sort", "unique", "within", "rewrite", "each"])?;
    let (find, find_all) = (r.get("find").and_then(Value::as_str), r.get("find_all").and_then(Value::as_str));
    if find.is_some() == find_all.is_some() {
        return Err("give exactly one of find and find_all".into());
    }
    if flag(r, "each") && find.is_none() {
        return Err("\"each\" goes with find: every match has to give the one value".into());
    }
    let plain = |p: &str, what: &str, groups: Option<usize>| -> R<usize> {
        if regex::Regex::new(r"\(\?[=!<P]|\\[1-9]").unwrap().is_match(p) {
            return Err(format!("look-around, back-references and named groups are not accepted in {}", what));
        }
        if regex::Regex::new(r"\(\?[a-zA-Z-]+[:)]").unwrap().is_match(p) {
            return Err(format!("inline flags such as (?m) are not accepted in {}; ^ and $ already match at line ends", what));
        }
        let n = rx(p).map_err(|e| e.replace("a pattern", what))?.captures_len() - 1;
        match groups {
            Some(g) if n != g => Err(format!("{} needs exactly {} group: the part in ( ) is what is taken", what, g)),
            _ => Ok(n),
        }
    };
    plain(find.or(find_all).unwrap(), "a pattern", Some(1))?;
    let mut out = Map::new();
    out.insert("language".into(), json!("pattern"));
    out.insert("as".into(), json!(kind));
    out.insert(if find.is_some() { "find" } else { "find_all" }.into(), json!(find.or(find_all).unwrap()));
    if flag(r, "each") {
        out.insert("each".into(), json!(true));        // (only when given: a way of reading without it is as it was)
    }
    if find_all.is_some() {
        out.insert("sort".into(), json!(flag(r, "sort")));
        out.insert("unique".into(), json!(flag(r, "unique")));
    }
    match r.get("within") {
        Some(Value::String(s)) if !s.is_empty() => {
            plain(s, "`within`", Some(1))?;
            out.insert("within".into(), json!([s]));
        }
        Some(Value::Array(steps)) if !steps.is_empty() => {
            for s in steps {
                plain(s.as_str().ok_or("`within` is a pattern, or a list of patterns")?, "`within`", Some(1))?;
            }
            out.insert("within".into(), json!(steps));
        }
        _ => {}
    }
    if let Some(Value::Array(rw)) = r.get("rewrite") {
        if !rw.is_empty() {
            let (Some(a), Some(b)) = (rw.first().and_then(Value::as_str), rw.get(1).and_then(Value::as_str)) else {
                return Err("`rewrite` is [pattern, replacement]".into());
            };
            if rw.len() != 2 {
                return Err("`rewrite` is [pattern, replacement]".into());
            }
            plain(a, "the pattern of `rewrite`", None)?;
            out.insert("rewrite".into(), json!([a, b]));
        }
    }
    Ok(Value::Object(out))
}

pub fn read_pattern(rd: &Value, text: &str) -> R<String> {
    let mut text = text.replace("\r\n", "\n");
    let groups = |pattern: &str, text: &str| -> R<Vec<String>> {
        Ok(rx(pattern)?.captures_iter(text).map(|c| c.get(1).map_or("", |m| m.as_str()).to_string()).collect())
    };
    if let Some(steps) = rd.get("within").and_then(Value::as_array) {
        for step in steps {
            let found = groups(step.as_str().unwrap_or(""), &text)?;
            if found.len() != 1 {
                return Err(format!("`within` matches {} times here; it has to match exactly once", found.len()));
            }
            text = found.into_iter().next().unwrap();
        }
    }
    let find = rd.get("find").and_then(Value::as_str);
    let mut found = groups(find.or(rd.get("find_all").and_then(Value::as_str)).unwrap_or(""), &text)?;
    if let Some(rw) = rd.get("rewrite").and_then(Value::as_array) {
        let whole = RegexBuilder::new(&format!("^(?:{})$", rw[0].as_str().unwrap_or(""))).build().map_err(|e| e.to_string())?;
        let to = rw[1].as_str().unwrap_or("");
        for piece in found.iter_mut() {
            let m = whole.captures(piece).ok_or_else(|| format!("`rewrite` does not match {} as a whole", pyrepr(piece)))?;
            let mut out = String::new();
            let mut chars = to.chars();
            while let Some(c) = chars.next() {
                if c == '\\' {
                    match chars.next() {
                        Some(d) if d.is_ascii_digit() => out.push_str(m.get(d.to_digit(10).unwrap() as usize).map_or("", |g| g.as_str())),
                        Some(other) => out.push(other),
                        None => {}
                    }
                } else {
                    out.push(c);
                }
            }
            *piece = out;
        }
    }
    let kind = rd["as"].as_str().unwrap_or("string");
    if kind == "string" {
        for piece in found.iter_mut() {
            *piece = spelled(rd, piece);
        }
    }
    if find.is_some() {
        if rd.get("each").and_then(Value::as_bool).unwrap_or(false) {
            // the value is stated at every match: each has to say the same
            if found.is_empty() {
                return Err("the pattern matches nothing here; with \"each\" it has to match at least once".into());
            }
            let mut said: Vec<(String, usize)> = vec![];
            for f in &found {
                match said.iter_mut().find(|(v, _)| v == f) { Some(x) => x.1 += 1, None => said.push((f.clone(), 1)) }
            }
            if said.len() > 1 {
                let all: Vec<String> = said.iter().map(|(v, n)| format!("{} ({} time{})", pyrepr(v), n, if *n == 1 { "" } else { "s" })).collect();
                return Err(format!("the place does not say one value: its {} matches give {}", found.len(), all.join(", ")));
            }
            return Ok(term(kind, &found[0])?.1);
        }
        if found.len() != 1 {
            return Err(format!("the pattern matches {} times here; it has to match exactly once", found.len()));
        }
        return Ok(term(kind, &found[0])?.1);
    }
    if found.is_empty() {
        return Err("the pattern matches nothing here; it has to match at least once".into());
    }
    let values = found.iter().map(|x| term(kind, x)).collect::<R<Vec<_>>>()?;
    listed(rd, values, true)
}

/// A literal, as Python's ast.literal_eval reads it: a value or a list of values.
pub enum Lit {
    One(Value),
    Many(Vec<Value>),
}

fn constant(c: &Constant) -> Option<Value> {
    match c {
        Constant::Str(s) => Some(json!(s)),
        Constant::Int(i) => Some(Value::Number(i.to_string().parse().ok()?)),
        Constant::Float(f) => Some(json!(f)),
        Constant::Bool(b) => Some(json!(b)),
        _ => None,
    }
}

fn literal(e: &Expr, what: &str) -> R<Lit> {
    let bad = || format!("{} is not written out as a literal", what);
    let one = |e: &Expr| -> R<Value> {
        match e {
            Expr::Constant(c) => constant(&c.value).ok_or_else(bad),
            Expr::UnaryOp(u) if matches!(u.op, ast::UnaryOp::USub) => match u.operand.as_ref() {
                Expr::Constant(c) => match &c.value {
                    Constant::Int(i) => Ok(Value::Number(format!("-{}", i).parse().map_err(|_| bad())?)),
                    Constant::Float(f) => Ok(json!(-f)),
                    _ => Err(bad()),
                },
                _ => Err(bad()),
            },
            _ => Err(bad()),
        }
    };
    match e {
        Expr::List(l) => Ok(Lit::Many(l.elts.iter().map(one).collect::<R<_>>()?)),
        Expr::Tuple(l) => Ok(Lit::Many(l.elts.iter().map(one).collect::<R<_>>()?)),
        Expr::Set(l) => {
            let mut v: Vec<Value> = l.elts.iter().map(one).collect::<R<_>>()?;
            v.sort_by_key(|x| x.to_string());
            Ok(Lit::Many(v))
        }
        other => Ok(Lit::One(one(other)?)),
    }
}

fn value_term(rd: &Value, v: &Value) -> R<(Key, String)> {
    let kind = rd["as"].as_str().unwrap_or("string");
    match v {
        Value::String(s) if kind == "string" => term(kind, &spelled(rd, s)),
        Value::String(s) if kind != "string" => term(kind, s),
        Value::Number(n) if kind != "string" => {
            let text = match n.as_f64() {
                Some(f) if n.is_f64() && f.fract() == 0.0 => format!("{:.1}", f),
                _ => n.to_string(),
            };
            term(kind, &text)
        }
        other => Err(format!("{} is not a {}", other, kind)),
    }
}

pub fn lit_term(rd: &Value, lit: Lit) -> R<String> {
    match lit {
        Lit::One(v) => Ok(value_term(rd, &v)?.1),
        Lit::Many(vs) => {
            if vs.is_empty() {
                return Err("nothing is found here; a list has to have at least one entry".into());
            }
            listed(rd, vs.iter().map(|v| value_term(rd, v)).collect::<R<_>>()?, true)
        }
    }
}

/// A value written out in the file (a JSON array, a list literal): written empty, `[]`, it is the
/// empty list, which says that nothing is listed; a search that finds nothing is another matter.
pub fn written_term(rd: &Value, lit: Lit) -> R<String> {
    match lit {
        Lit::Many(vs) if vs.is_empty() => Ok("[]".into()),
        other => lit_term(rd, other),
    }
}

pub fn dedent(text: &str) -> String {
    let lead = |l: &str| l.chars().take_while(|c| *c == ' ' || *c == '\t').collect::<String>();
    let mut common: Option<String> = None;
    for l in text.lines().filter(|l| !l.trim().is_empty()) {
        let w = lead(l);
        common = Some(match common {
            None => w,
            Some(c) => c.chars().zip(w.chars()).take_while(|(a, b)| a == b).map(|(a, _)| a).collect(),
        });
    }
    let common = common.unwrap_or_default();
    text.split_inclusive('\n').map(|l| if l.trim().is_empty() { "\n".to_string() } else { l.strip_prefix(&common).unwrap_or(l).to_string() }).collect()
}

fn dotted(e: &Expr) -> Option<String> {
    match e {
        Expr::Name(n) => Some(n.id.to_string()),
        Expr::Attribute(a) => Some(format!("{}.{}", dotted(&a.value)?, a.attr)),
        _ => None,
    }
}

struct Calls<'a> {
    name: &'a str,
    with: Option<&'a Value>,
    found: Vec<ast::ExprCall>,
}

impl<'a> ast::Visitor for Calls<'a> {
    fn visit_expr_call(&mut self, node: ast::ExprCall) {
        let named = match node.func.as_ref() {
            Expr::Attribute(a) => a.attr.as_str() == self.name,
            Expr::Name(n) => n.id.as_str() == self.name,
            _ => false,
        };
        let with = self.with.map_or(true, |w| node.args.iter().any(|a| matches!(a, Expr::Constant(c) if constant(&c.value).as_ref() == Some(w))));
        if named && with {
            self.found.push(node.clone());
        }
        self.generic_visit_expr_call(node);
    }
}

struct Strings(Vec<Value>);

impl ast::Visitor for Strings {
    fn visit_expr_constant(&mut self, node: ast::ExprConstant) {
        if let Constant::Str(s) = &node.value {
            self.0.push(json!(s));
        }
    }
}

fn read_python(rd: &Value, text: &str) -> R<String> {
    use ast::Visitor;
    let body = parse_python(&dedent(text)).ok_or("the place is not Python that parses")?;
    let one = if body.len() == 1 { Some(&body[0]) } else { None };
    let assigned: Option<&Expr> = match one {
        Some(Stmt::Assign(a)) => Some(&a.value),
        Some(Stmt::AnnAssign(a)) => a.value.as_deref(),
        _ => None,
    };
    let take = rd["take"].as_str().unwrap_or("");
    if take == "names" {
        let inside: &[Stmt] = match one {
            Some(Stmt::ClassDef(c)) => &c.body,
            _ => &body,
        };
        let public = rd.get("public").and_then(Value::as_bool).unwrap_or(false);
        let decorator = rd.get("decorator").and_then(Value::as_str);
        let mut names = vec![];
        for n in inside {
            let (name, decorators) = match n {
                Stmt::FunctionDef(f) => (f.name.as_str(), &f.decorator_list),
                Stmt::AsyncFunctionDef(f) => (f.name.as_str(), &f.decorator_list),
                _ => continue,
            };
            let carries = |want: &str| decorators.iter().any(|d| {
                let target = if let Expr::Call(c) = d { c.func.as_ref() } else { d };
                dotted(target).as_deref() == Some(want)
            });
            if !(public && name.starts_with('_')) && decorator.map_or(true, carries) {
                names.push(json!(name));
            }
        }
        return lit_term(rd, Lit::Many(names));
    }
    if take == "keyword" {
        let call = rd["call"].as_str().unwrap_or("");
        let mut v = Calls { name: call, with: rd.get("with"), found: vec![] };
        for s in body.iter().cloned() {
            v.visit_stmt(s);
        }
        if v.found.len() != 1 {
            return Err(format!("{} calls of {} fit here; it has to be exactly one", v.found.len(), call));
        }
        let keyword = rd["keyword"].as_str().unwrap_or("");
        let given: Vec<&Expr> = v.found[0].keywords.iter().filter(|k| k.arg.as_ref().map(|a| a.as_str()) == Some(keyword)).map(|k| &k.value).collect();
        if given.len() != 1 {
            return Err(format!("the call does not pass {}", keyword));
        }
        return written_term(rd, literal(given[0], &format!("{} of {}", keyword, call))?);
    }
    let assigned = assigned.ok_or("the place is not one assignment; name it as path::NAME")?;
    match take {
        "value" => written_term(rd, literal(assigned, "what is assigned")?),
        "keys" => {
            let Expr::Dict(d) = assigned else { return Err("what is assigned is not a dictionary written out".into()) };
            let mut keys = vec![];
            for k in &d.keys {
                match literal(k.as_ref().ok_or("what is assigned is not a dictionary written out")?, "a key")? {
                    Lit::One(v) => keys.push(v),
                    Lit::Many(_) => return Err("a key is not written out as a literal".into()),
                }
            }
            lit_term(rd, Lit::Many(keys))
        }
        _ => {
            let mut s = Strings(vec![]);
            s.visit_expr(assigned.clone());
            lit_term(rd, Lit::Many(s.0))
        }
    }
}

fn toml_value(v: toml::Value) -> Value {
    match v {
        toml::Value::String(s) => json!(s),
        toml::Value::Integer(i) => json!(i),
        toml::Value::Float(f) => json!(f),
        toml::Value::Boolean(b) => json!(b),
        toml::Value::Datetime(d) => json!({ "datetime": d.to_string() }),
        toml::Value::Array(a) => Value::Array(a.into_iter().map(toml_value).collect()),
        toml::Value::Table(t) => Value::Object(t.into_iter().map(|(k, v)| (k, toml_value(v))).collect()),
    }
}

fn pystr_of(v: &Value) -> String {
    match v {
        Value::String(s) => s.clone(),
        Value::Bool(true) => "True".into(),
        Value::Bool(false) => "False".into(),
        Value::Null => "None".into(),
        other => other.to_string(),
    }
}

pub fn read_data(rd: &Value, text: &str) -> R<String> {
    let fmt = rd["format"].as_str().unwrap_or("");
    let root: Value = if fmt == "yaml" {
        crate::structured::yaml_value(text)?
    } else if fmt == "toml" {
        toml_value(text.parse::<toml::Table>().map(toml::Value::Table).map_err(|e| format!("the file does not parse as toml: {}", e.message()))?)
    } else {
        serde_json::from_str(text).map_err(|e| format!("the file does not parse as json: {}", e))?
    };
    let path = rd["path"].as_str().unwrap_or("");
    let keys = rd.get("keys").and_then(Value::as_bool).unwrap_or(false);
    let mut nodes = vec![root];
    for step in path.split('.') {
        let (name, cond) = step.split_once('[').unwrap_or((step, ""));
        let mut found = vec![];
        for n in &nodes {
            if name == "*" {
                match n {
                    Value::Object(o) => found.extend(o.values().cloned()),
                    Value::Array(a) => found.extend(a.iter().cloned()),
                    _ => {}
                }
            } else if let Some(x) = n.as_object().and_then(|o| o.get(name)) {
                found.push(x.clone());
            }
        }
        if !cond.is_empty() {
            let (key, want) = cond.trim_end_matches(']').split_once('=').unwrap_or((cond, ""));
            found = found
                .into_iter()
                .flat_map(|n| match n {
                    Value::Array(a) => a,
                    other => vec![other],
                })
                .filter(|x| x.as_object().map_or(false, |o| pystr_of(o.get(key).unwrap_or(&Value::Null)) == want))
                .collect();
        }
        nodes = found;
    }
    let many = path.split('.').any(|s| s == "*") || keys;
    if keys {
        if nodes.is_empty() || !nodes.iter().all(Value::is_object) {
            return Err(format!("{} is not a table here", path));
        }
        let all: Vec<Value> = nodes.iter().flat_map(|n| n.as_object().unwrap().keys().map(|k| json!(k))).collect();
        return lit_term(rd, Lit::Many(all));
    }
    if nodes.is_empty() {
        return Err(format!("{} is not in the file", path));
    }
    if many {
        let all = nodes.into_iter().flat_map(|n| match n {
            Value::Array(a) => a,
            other => vec![other],
        });
        return lit_term(rd, Lit::Many(all.collect()));
    }
    if nodes.len() != 1 {
        return Err(format!("{} is found {} times; it has to be exactly one", path, nodes.len()));
    }
    match nodes.into_iter().next().unwrap() {
        Value::Array(a) => written_term(rd, Lit::Many(a)),
        other => lit_term(rd, Lit::One(other)),
    }
}

/// The value a way of reading computes for a text, as a Lean term.
pub fn compute(rd: &Value, text: &str) -> R<String> {
    match rd.get("language").and_then(Value::as_str) {
        Some("pattern") => read_pattern(rd, text),
        Some("python") => read_python(rd, text),
        Some("data") => read_data(rd, text),
        Some("table") => crate::structured::read_table(rd, text).and_then(|l| lit_term(rd, l)),
        Some("rust") => crate::structured::read_rust(rd, text).and_then(|l| written_term(rd, l)),
        other => Err(format!("no way to read a place by {}; the record may come from another version", other.map(pyrepr).unwrap_or_else(|| "None".into()))),
    }
}

#[cfg(test)]
mod rst {
    use super::*;

    #[test]
    fn a_section_runs_to_the_next_heading_of_its_level_or_above() {
        let doc = "=====\nTitle\n=====\n\nIntro.\n\nUsage\n=====\n\nUse it.\n\nOptions\n-------\n\n``poll_interval`` defaults to 0.05.\n\nTuning\n------\n\nFaster.\n\nFAQ\n===\n\nNone yet.\n";
        let heads: Vec<(String, usize)> = rst_headings(doc).into_iter().map(|(_, t, l)| (t, l)).collect();
        assert_eq!(heads, vec![("Title".into(), 0), ("Usage".into(), 1), ("Options".into(), 2), ("Tuning".into(), 2), ("FAQ".into(), 1)]);
        assert_eq!(rst_section(doc, "Options").unwrap(), "Options\n-------\n\n``poll_interval`` defaults to 0.05.\n\n");
        assert_eq!(rst_section(doc, "Usage").unwrap(), "Usage\n=====\n\nUse it.\n\nOptions\n-------\n\n``poll_interval`` defaults to 0.05.\n\nTuning\n------\n\nFaster.\n\n");
        assert!(rst_section(doc, "FAQ").unwrap().ends_with("None yet.\n") && rst_section(doc, "Nope").is_none());
        assert!(rst_headings("a\n--\n").is_empty() == false && rst_headings("long title\n--\n").is_empty());   // (an underline shorter than the title is not one)
        // a title between an overline and an underline may be inset (filelock's docs); without an overline it may not
        let inset = "*******************\n Control polling \n*******************\n\nIt waits 0.05 seconds.\n\n   indented\n-------------\n";
        assert_eq!(rst_headings(inset).into_iter().map(|h| h.1).collect::<Vec<_>>(), ["Control polling"]);
        assert!(rst_section(inset, "Control polling").unwrap().contains("It waits 0.05 seconds."));
    }
}

#[cfg(test)]
mod md {
    use super::*;

    #[test]
    fn both_kinds_of_heading_are_read_and_not_inside_code_or_front_matter() {
        let doc = "---\ntitle: x\n---\n\nTool\n====\n\nIntro.\n\nUsage\n-----\n\nRun it.\n\n```\n# not a heading\n```\n\n~~~\nnot\n---\n~~~\n\n| a | b |\n|---|---|\n\n## Options ##\n\nThe poll is 0.05.\n\nFAQ\n===\n\nNone.\n";
        let heads: Vec<(String, usize)> = md_headings(doc).into_iter().map(|(_, t, l)| (t, l)).collect();
        assert_eq!(heads, vec![("Tool".into(), 1), ("Usage".into(), 2), ("Options".into(), 2), ("FAQ".into(), 1)]);
        assert_eq!(md_section(doc, "Options").unwrap(), "## Options ##\n\nThe poll is 0.05.\n\n");
        assert!(md_section(doc, "Usage").unwrap().starts_with("Usage\n-----\n\nRun it.") && md_section(doc, "Usage").unwrap().ends_with("|---|---|\n\n"));
        assert!(md_section(doc, "Tool").unwrap().ends_with("The poll is 0.05.\n\n") && md_section(doc, "Nope").is_none());
        // a line of a paragraph above a rule is not a heading; a rule after a blank line is not an underline
        assert!(md_headings("Some text\nmore text\n---\n\nend\n\n---\n").is_empty());
    }
}

#[cfg(test)]
mod empty {
    use super::*;

    fn read(read: Value, at: &str, text: &str) -> R<String> {
        compute(&reader(&read, at).unwrap(), text)
    }

    #[test]
    fn a_list_written_empty_is_the_empty_list_and_a_search_finding_nothing_is_not() {
        // "nothing is allowed" is a value people write: [] in JSON, in a Python or Rust literal (#31)
        assert_eq!(read(json!({"data": "p.egress", "sort": true}), "root.json", r#"{"p": {"egress": []}}"#).unwrap(), "[]");
        assert_eq!(read(json!({"python": "value"}), "conf.py::ALLOWED", "ALLOWED = []\n").unwrap(), "[]");
        assert_eq!(read(json!({"rust": "value", "item": "ALLOWED"}), "src/lib.rs", "const ALLOWED: [&str; 0] = [];\n").unwrap(), "[]");
        assert_eq!(read(json!({"data": "p.egress"}), "root.json", r#"{"p": {"egress": ["llm"]}}"#).unwrap(), r#"["llm"]"#);
        // a search that finds nothing says the place is no longer read as declared
        assert!(read(json!({"as": "string", "find_all": r#""(\w+)""#}), "conf.py", "ALLOWED = []\n").is_err());
        assert!(read(json!({"data": "p.*.egress"}), "root.json", r#"{"p": {}}"#).is_err());
        assert!(read(json!({"data": "p", "keys": true}), "root.json", r#"{"p": {}}"#).is_err());
        assert!(read(json!({"rust": "names", "item": "Mode"}), "src/lib.rs", "enum Mode {}\n").is_err());
    }
}

#[cfg(test)]
mod spelling {
    use super::*;

    fn read(read: Value, at: &str, text: &str) -> R<String> {
        compute(&reader(&read, at)?, text)
    }

    #[test]
    fn names_are_read_as_users_write_them() {
        assert_eq!(words("TimeWallClock"), ["Time", "Wall", "Clock"]);
        assert_eq!(words("HTTPServer2Go"), ["HTTP", "Server2", "Go"]);
        assert_eq!(words("time_wall-clock"), ["time", "wall", "clock"]);
        let rs = "enum Metric { TimeWallClock, TimeCpu }\n";
        assert_eq!(read(json!({"rust": "names", "item": "Metric", "spell": "snake", "sort": true}), "src/m.rs", rs).unwrap(), r#"["time_cpu", "time_wall_clock"]"#);
        assert_eq!(read(json!({"rust": "names", "item": "Metric", "spell": "kebab"}), "src/m.rs", rs).unwrap(), r#"["time-wall-clock", "time-cpu"]"#);
        let cli = ".long(\"export-csv\")\n.long(\"export-orgmode\")\n";
        let named = json!({"find_all": r#"\.long\("export-([a-z]+)"\)"#, "sort": true, "spell": "upper", "names": {"orgmode": "org-mode"}});
        assert_eq!(read(named, "src/cli.rs", cli).unwrap(), r#"["CSV", "org-mode"]"#);         // names first; spell for the rest
        assert_eq!(read(json!({"python": "value", "spell": "lower"}), "a.py::MODES", "MODES = ['Fast', 'Slow']\n").unwrap(), r#"["fast", "slow"]"#);
        // only names, and only as said
        assert!(read(json!({"find": r"LIMIT = (\d+)", "as": "nat", "spell": "snake"}), "a.py", "LIMIT = 3\n").is_err());
        assert!(read(json!({"python": "value", "spell": "camel"}), "a.py::MODES", "MODES = ['Fast']\n").is_err());
        assert!(read(json!({"python": "value", "names": {"Fast": ""}}), "a.py::MODES", "MODES = ['Fast']\n").is_err());
        // a place read so is not written back: how it would spell a new name is for a person
        let rd = reader(&json!({"find": r#"MODE = "(\w+)""#, "spell": "lower"}), "a.py").unwrap();
        assert!(crate::text::write_pattern(&rd, "MODE = \"Fast\"\n", "\"slow\"").unwrap_err().contains("spelled otherwise"));
        // what was read before is read as it was: a way of reading without them is kept as it was
        assert!(reader(&json!({"python": "value"}), "a.py::X").unwrap().get("spell").is_none());
    }
}
