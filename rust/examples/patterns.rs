//! How do the declared patterns hold up when the text around a value is rewritten?
//!
//!     cargo run --release --example patterns -- REPO [REPO ...] [--structured FILE] [--out FILE]
//!
//! Every place of a repository's pw-facts.json that is read by a pattern is put through two
//! kinds of edit, each made on a copy of its file:
//!
//!   A  rewrites that leave the value as it is (line ends, indentation, quotes, spacing, a
//!      comment, a commented-out copy of the line, a list joined onto one line or split over
//!      several, entries in another order, a constant pulled out, Markdown re-wrapped ...).
//!      The pattern should read the same value. It can instead stop reading the place
//!      ("loud": the check fails and says the declaration has to be repaired) or read
//!      another value ("other value": the fact is then reported as violated, a false alarm;
//!      for a place that states only some entries, it can go unnoticed).
//!
//!   B  edits that change the value, written the way a later hand might write them: the old
//!      line commented out and a new one added, or a new entry added to a list in a slightly
//!      different form. The pattern should read the new value. It can instead be loud, or
//!      read the old value ("missed": the place changed and the check does not see it).
//!
//! Where the file's language can be parsed here (Python, TOML, JSON, Rust), a rewrite of kind A is
//! kept only if the file still parses and means the same, and an edit of kind B only if it still
//! parses; other files are not checked, and the edits made to them are the ones that are plainly
//! harmless (see `SAFE`).
//!
//! With --structured FILE ({"repo|at[|fact]": {"at", "read"}}), another way of reading some of
//! the places, by structure, is put through the same edits and reported next to the pattern.
#[path = "common/pwt.rs"]
mod pwt;

use pwt::{head, py_eq, py_in, truthy, Args, TempDir};
use regex::{Captures, Regex, RegexBuilder};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

const HASH: &[&str] = &[".py", ".toml", ".yml", ".yaml", ".lock", ".sh", ".cfg", ".ini"];
const SLASH: &[&str] = &[".rs", ".js", ".ts", ".go", ".c", ".h", ".java"];
const SAFE: &[&str] = &["line ends", "trailing comment", "commented-out copy", "blank line", "table padding", "bullets", "re-wrapped", "heading level"];
const USAGE: &str = "patterns [--structured FILE] [--out OUT] repos [repos ...]";

fn re(p: &str) -> Regex {
    Regex::new(p).unwrap()
}

fn multiline(p: &str) -> Regex {
    RegexBuilder::new(p).multi_line(true).build().unwrap_or_else(|e| panic!("{}: {}", p, e))
}

fn comment(ext: &str) -> Option<&'static str> {
    if HASH.contains(&ext) { Some("#") } else if SLASH.contains(&ext) { Some("//") } else { None }
}

/// The extension, as Python's os.path.splitext gives it (leading dots of the name are not one).
fn splitext(path: &str) -> String {
    let name = path.rsplit('/').next().unwrap_or(path);
    let bare = name.trim_start_matches('.');
    match bare.rfind('.') {
        Some(i) => bare[i..].to_string(),
        None => String::new(),
    }
}

/// Leading whitespace (Python's re.match(r"\s*", s).group(0)).
fn lead(s: &str) -> &str {
    &s[..s.len() - s.trim_start().len()]
}

fn sub(p: &Regex, rep: &str, s: &str) -> String {
    p.replace_all(s, rep).into_owned()
}

fn rd_str<'a>(rd: &'a Value, key: &str) -> Option<&'a str> {
    rd.get(key).and_then(Value::as_str)
}

type Spans = Vec<(usize, usize)>;

/// Where the pattern matches in `text`: [(start, end)] of whole matches and of the values.
fn spans(rd: &Value, text: &str) -> (Spans, Spans) {
    let mut start = 0;
    let mut t = text;
    for step in rd.get("within").and_then(Value::as_array).into_iter().flatten() {
        let found: Vec<Captures> = multiline(step.as_str().unwrap_or("")).captures_iter(t).collect();
        if found.len() != 1 {
            return (vec![], vec![]);
        }
        let Some(g) = found[0].get(1) else { return (vec![], vec![]) };
        start += g.start();
        t = &t[g.start()..g.end()];
    }
    let p = rd_str(rd, "find").filter(|x| !x.is_empty()).or_else(|| rd_str(rd, "find_all")).unwrap_or("");
    let (mut full, mut groups) = (vec![], vec![]);
    for c in multiline(p).captures_iter(t) {
        let m = c.get(0).unwrap();
        full.push((start + m.start(), start + m.end()));
        let g = c.get(1).unwrap_or(m);
        groups.push((start + g.start(), start + g.end()));
    }
    (full, groups)
}

/// The lines (start, end without the newline) that the given spans touch, in order, once each.
fn line_spans(text: &str, place: &[(usize, usize)]) -> Spans {
    let mut out: Spans = vec![];
    for &(a, b) in place {
        let mut i = text[..a].rfind('\n').map_or(0, |x| x + 1);
        loop {
            let j = text[i..].find('\n').map_or(text.len(), |x| x + i);
            if !out.contains(&(i, j)) {
                out.push((i, j));
            }
            if j + 1 >= b || j >= text.len() {
                break;
            }
            i = j + 1;
        }
    }
    out.sort();
    out
}

/// `text` with `change(line)` applied to each of the given lines (None: leave the line).
fn per_line(text: &str, lines: &[(usize, usize)], change: impl Fn(&str) -> Option<String>) -> String {
    let mut text = text.to_string();
    for &(i, j) in lines.iter().rev() {
        if let Some(new) = change(&text[i..j]) {
            text = format!("{}{}{}", &text[..i], new, &text[j..]);
        }
    }
    text
}

fn swap_quotes(line: &str) -> Option<String> {
    if line.contains('\\') || line.contains('\'') || !line.contains('"') {
        return None;
    }
    Some(line.replace('"', "'"))
}

/// Markdown re-wrapped: a line that goes on in the next one is joined to it
/// (Python: re.sub(r"([^\n|#>*\-\s][^\n]*[^\n|.。:：])\n(?=[^\n|#>*\-\s`])", r"\1 ", P)).
fn rewrap(p: &str) -> String {
    let first = re(r"^[^\n|#>*\-\s]$");
    let last = re(r"^[^\n|.。:：]$");
    let next = re(r"^[^\n|#>*\-\s`]$");
    let is = |r: &Regex, c: char| r.is_match(c.encode_utf8(&mut [0; 4]));
    let mut out = String::with_capacity(p.len());
    let mut i = 0;
    while i < p.len() {
        let Some(nl) = p[i..].find('\n').map(|x| x + i) else {
            out.push_str(&p[i..]);
            break;
        };
        let line = &p[i..nl];
        let joined = line.char_indices().find(|(_, c)| is(&first, *c)).map_or(false, |(s, _)| {
            line[s..].chars().count() >= 2 && line.chars().last().map_or(false, |c| is(&last, c))
                && p[nl + 1..].chars().next().map_or(false, |c| is(&next, c))
        });
        out.push_str(line);
        out.push(if joined { ' ' } else { '\n' });
        i = nl + 1;
    }
    out
}

/// Kind A: (name, new text of the place) pairs that should leave the value alone.
fn rewrites(p: &str, rd: &Value, ext: &str) -> Vec<(String, String)> {
    let mut out: Vec<(String, String)> = vec![];
    let mut yield_ = |name: &str, text: String| out.push((name.to_string(), text));
    let (full, groups) = spans(rd, p);
    if full.is_empty() {
        return vec![];
    }
    let lines = line_spans(p, &full);
    let c = comment(ext);
    let code = ext != ".md" && ext != ".json";
    let yaml = ext == ".yml" || ext == ".yaml";
    if code && [".py", ".toml", ".yml", ".yaml"].contains(&ext) {
        yield_("quotes", per_line(p, &lines, swap_quotes));
    }
    if code {
        yield_("spacing tight", per_line(p, &lines, |s| if yaml { None } else { Some(sub(&re(r" = "), "=", s)) }));
        yield_("spacing wide", per_line(p, &lines, |s| Some(sub(&re(r"(\S) = (\S)"), "${1}  =  ${2}", &sub(&re(r"(\w): (\S)"), "${1}:  ${2}", s)))));
        yield_("after colon tight", per_line(p, &lines, |s| if yaml { None } else { Some(sub(&re(r#"(["\w]): (\S)"#), "${1}:${2}", s)) }));
    }
    if let Some(c) = c {
        yield_("trailing comment", per_line(p, &lines, |s| if s.trim().is_empty() { None } else { Some(format!("{}  {} checked", s, c)) }));
        let (i, j) = lines[0];
        let pad = lead(&p[i..j]);
        yield_("commented-out copy", format!("{}{}{} {}\n{}", &p[..i], pad, c, p[i..j].trim(), &p[i..]));
    }
    if code {
        yield_("blank line", per_line(p, &lines, |s| Some(format!("\n{}", s))));
        if lines.len() > 1 && lines[..lines.len() - 1].iter().all(|&(i, j)| p[i..j].trim_end().ends_with(',')) {
            let (a, b) = (lines[0].0, lines[lines.len() - 1].1);
            yield_("list joined", format!("{}{}{}", &p[..a], sub(&re(r",\s*\n\s*"), ", ", &p[a..b]), &p[b..]));
            if truthy(&rd["sort"]) {
                let rows: Vec<&str> = lines.iter().map(|&(i, j)| &p[i..j]).collect();
                if rows.iter().all(|r| r.trim_end().ends_with(',')) {
                    let mut text = p.to_string();
                    for (&(i, j), r) in lines.iter().rev().zip(&rows) {        // last line gets the first row, and so on
                        text = format!("{}{}{}", &text[..i], r, &text[j..]);
                    }
                    yield_("entries reversed", text);
                }
            }
        }
        for &(i, j) in &lines {
            let inside = groups.iter().filter(|g| i <= g.0 && g.0 < j).count();
            if inside > 1 && p[i..j].contains(", ") {
                let pad = format!("{}    ", lead(&p[i..j]));
                yield_("list split", format!("{}{}{}", &p[..i], p[i..j].replace(", ", &format!(",\n{}", pad)), &p[j..]));
                break;
            }
        }
    }
    if ext == ".py" && rd.get("find").is_some() && groups.len() == 1 {
        let (mut a, mut b) = groups[0];
        let before = p[..a].chars().next_back();
        if matches!(before, Some('"') | Some('\'')) && p[b..].chars().next() == before {
            a -= 1;
            b += 1;
        }
        let i = p[..a].rfind('\n').map_or(0, |x| x + 1);
        let pad = lead(&p[i..]);
        yield_("constant pulled out", format!("{}{}PW_PULLED_OUT = {}\n{}PW_PULLED_OUT{}", &p[..i], pad, &p[a..b], &p[i..a], &p[b..]));
    }
    if ext == ".md" {
        yield_("table padding", per_line(p, &lines, |s| if s.trim_start().starts_with('|') { Some(sub(&re(r"\s*\|\s*"), "|", s)) } else { None }));
        yield_("bullets", sub(&multiline(r"^(\s*)- "), "${1}* ", p));
        yield_("emphasis for code", per_line(p, &lines, |s| if s.contains('`') { Some(sub(&re(r"`([^`]+)`"), "**${1}**", s)) } else { None }));
        yield_("re-wrapped", rewrap(p));
        yield_("heading level", if p.starts_with('#') { re(r"^(#+ )").replacen(p, 1, "#${1}").into_owned() } else { p.to_string() });
    }
    out
}

/// One more than a whole number written in decimal (Python's str(int(old) + 1)).
fn plus_one(old: &str) -> String {
    let digits: Vec<u32> = old.chars().filter_map(|c| c.to_digit(10)).collect();
    let mut digits: Vec<u32> = digits.into_iter().skip_while(|d| *d == 0).collect();
    let mut i = digits.len();
    loop {
        if i == 0 {
            digits.insert(0, 1);
            break;
        }
        i -= 1;
        if digits[i] == 9 {
            digits[i] = 0;
        } else {
            digits[i] += 1;
            break;
        }
    }
    digits.iter().map(|d| char::from_digit(*d, 10).unwrap()).collect()
}

/// What a value written as `new` should read as, for a way of reading as `kind`.
fn wanted(kind: &str, new: &str) -> Value {
    match kind {
        "nat" | "int" => match (new.trim().parse::<i64>(), new.trim().parse::<u64>()) {
            (Ok(n), _) => json!(n),
            (_, Ok(n)) => json!(n),
            _ => panic!("ValueError: invalid literal for int() with base 10: {}", pwt::py_repr(new)),
        },
        "permille" => {
            let x: f64 = new.trim().parse().unwrap_or_else(|_| panic!("ValueError: could not convert string to float: {}", pwt::py_repr(new)));
            json!((x * 1000.0).round_ties_even() as i64)
        }
        _ => json!(new),
    }
}

fn loads(term: &str) -> Value {
    serde_json::from_str(term).unwrap_or_else(|e| panic!("what was read is not JSON ({}): {}", e, term))
}

/// Another value the pattern can read where it reads `P[span]` now: the first candidate
/// that, written in its place, is what the pattern then reads. None if none is.
fn other_value(rd: &Value, p: &str, span: (usize, usize)) -> Option<String> {
    let (a, b) = span;
    let old = &p[a..b];
    let cands: Vec<String> = if re(r"^\d+$").is_match(old) {
        vec![plus_one(old)]
    } else if re(r"^[\d.]*\d$").is_match(old) {
        let last = old.chars().next_back().unwrap();
        vec![format!("{}{}", &old[..old.len() - last.len_utf8()], (last.to_digit(10).unwrap_or(0) + 1) % 10)]
    } else {
        let last = old.chars().next_back();
        let stem = &old[..old.len() - last.map_or(0, char::len_utf8)];
        let swap = match last { Some(c) if c.is_uppercase() => "Q", Some('q') => "z", _ => "q" };
        vec![format!("{}{}", stem, swap), format!("{}_x", old), format!("{}_X", old), format!("{}x", old), format!("{}X", old), format!("{}9", old)]
    };
    let kind = rd_str(rd, "as").unwrap_or("string");
    for new in cands {
        let Ok(got) = pwt::compute(rd, &format!("{}{}{}", &p[..a], new, &p[b..])) else { continue };
        let got = loads(&got);
        if truthy(&rd["rewrite"]) {
            return Some(new);
        }
        let want = wanted(kind, &new);
        if py_eq(&got, &want) || py_in(&want, &got) {
            return Some(new);
        }
    }
    None
}

/// Kind B: (name, new text of the place, what the new value should be or contain).
fn changes(p: &str, rd: &Value, ext: &str) -> Vec<(String, String, (&'static str, String))> {
    let mut out = vec![];
    let (full, groups) = spans(rd, p);
    if full.is_empty() {
        return out;
    }
    let c = comment(ext);
    let lines = line_spans(p, &full[..1]);
    let (i, j) = (lines[0].0, lines[lines.len() - 1].1);
    let block = &p[i..j];
    let (a, b) = (groups[0].0 - i, groups[0].1 - i);
    let Some(new) = other_value(rd, p, groups[0]) else { return out };
    let renewed = format!("{}{}{}", &block[..a], new, &block[b..]);
    let mut forms: Vec<(&str, String)> = vec![("", renewed.clone())];
    if let Some(q) = swap_quotes(&renewed).filter(|q| !q.is_empty()) {
        forms.push((", other quotes", q));
    }
    if renewed.contains(" = ") {
        forms.push((", no spaces at =", renewed.replace(" = ", "=")));
    }
    if re(r#"["\w]: \S"#).is_match(&renewed) {
        forms.push((", no space after colon", sub(&re(r#"(["\w]): (\S)"#), "${1}:${2}", &renewed)));
    }
    if ext != ".md" {
        forms.push((", indented further", sub(&multiline("^"), "    ", &renewed)));
    }
    if rd.get("find").is_some() {
        if let Some(c) = c {
            let pad = lead(block);
            let old_out = block.split('\n').map(|x| format!("{}{} {}", pad, c, x.trim())).collect::<Vec<_>>().join("\n");
            for (label, form) in &forms {
                out.push((format!("old line commented out, new line added{}", label), format!("{}{}\n{}{}", &p[..i], old_out, form, &p[j..]), ("is", new.clone())));
            }
        }
        for (label, form) in &forms[1..] {
            out.push((format!("value changed and the line rewritten{}", label), format!("{}{}{}", &p[..i], form, &p[j..]), ("is", new.clone())));
        }
    } else if groups.iter().filter(|g| i <= g.0 && g.0 < j).count() > 1 {       // several entries on the line: the new one goes among them
        let (g, h) = (groups[0], groups[1]);
        out.push(("entry added".to_string(), format!("{}{}{}{}", &p[..g.0], new, &p[g.1..h.0], &p[g.0..]), ("has", new.clone())));
    } else {
        for (label, form) in &forms {
            out.push((format!("entry added{}", label), format!("{}\n{}{}", &p[..j], form, &p[j..]), ("has", new.clone())));
        }
        if block.trim_end().ends_with(',') && !block.contains('\n') {
            out.push(("entry added on the same line".to_string(), format!("{} {}{}", &p[..j], renewed.trim(), &p[j..]), ("has", new.clone())));
        }
    }
    out
}

/// What a file means, where that can be told here.
enum Meaning {
    Text(String),
    Json(Value),
    Toml(toml::Table),
}

impl PartialEq for Meaning {
    fn eq(&self, other: &Meaning) -> bool {
        match (self, other) {
            (Meaning::Text(a), Meaning::Text(b)) => a == b,
            (Meaning::Json(a), Meaning::Json(b)) => py_eq(a, b),
            (Meaning::Toml(a), Meaning::Toml(b)) => a == b,
            _ => false,
        }
    }
}

/// What a file means; None where it cannot be told here; Err if it does not parse.
fn means(path: &str, text: &str) -> Result<Option<Meaning>, String> {
    if path.ends_with(".py") {
        // (its syntax tree, where in the text each node is aside, as Python's ast.dump gives it)
        let tree = rustpython_parser::parse(text, rustpython_parser::Mode::Module, "<file>").map_err(|e| e.to_string())?;
        return Ok(Some(Meaning::Text(re(r"range: \d+\.\.\d+,? ?").replace_all(&format!("{:?}", tree), "").into_owned())));
    }
    if path.ends_with(".toml") {
        return toml::from_str::<toml::Table>(text).map(|t| Some(Meaning::Toml(t))).map_err(|e| e.to_string());
    }
    if path.ends_with(".json") {
        return serde_json::from_str::<Value>(text).map(|v| Some(Meaning::Json(v))).map_err(|e| e.to_string());
    }
    if path.ends_with(".rs") {
        // (its tokens: layout and comments aside; Err if it is not Rust)
        let file = syn::parse_file(text).map_err(|e| format!("the file does not parse as Rust: {}", e))?;
        let mut tokens = proc_macro2::TokenStream::new();
        quote::ToTokens::to_tokens(&file, &mut tokens);
        return Ok(Some(Meaning::Text(tokens.to_string())));
    }
    Ok(None)
}

/// The value the pattern reads off the place when the file's text is `text`; Err: it cannot read it.
fn read(path: &str, at: &str, rd: &Value, text: &str) -> Result<String, String> {
    let work = TempDir::new("pw-patterns-");
    let full = work.path().join(path);
    std::fs::create_dir_all(full.parent().unwrap()).unwrap();
    std::fs::write(&full, text).unwrap();
    let loud = |e: String| head(&e, 160);
    match pwt::locate(at, work.path()) {
        Err(e) => Err(loud(e.msg)),
        Ok(None) => Err("'NoneType' object has no attribute 'decode'".to_string()),
        Ok(Some(found)) => pwt::compute(rd, &found).map_err(|e| loud(e.msg)),
    }
}

fn sort_keys(v: &Value) -> Value {
    match v {
        Value::Object(m) => {
            let sorted: BTreeMap<&String, Value> = m.iter().map(|(k, x)| (k, sort_keys(x))).collect();
            Value::Object(sorted.into_iter().map(|(k, x)| (k.clone(), x)).collect())
        }
        Value::Array(a) => Value::Array(a.iter().map(sort_keys).collect()),
        other => other.clone(),
    }
}

fn row(fields: &[(&str, Value)], more: Map<String, Value>) -> Value {
    let mut m: Map<String, Value> = fields.iter().map(|(k, v)| (k.to_string(), v.clone())).collect();
    m.extend(more);
    Value::Object(m)
}

/// `other`: another way of reading the same thing ({"at", "read"}), put through the same edits.
fn trial(repo: &Path, fact: &Value, place: &Value, other: Option<&Value>) -> Vec<Value> {
    let at = place["at"].as_str().unwrap();
    let path = at.split("::").next().unwrap();
    let ext = splitext(path);
    let ext = ext.as_str();
    let r = &place["read"];
    let some = |k: &str| r.get(k).cloned().filter(|v| !v.is_null());
    let rd = pwt::pattern(rd_str(r, "find"), rd_str(r, "find_all"), rd_str(r, "as").unwrap_or("string"), truthy(&r["sort"]), truthy(&r["unique"]), some("within"), some("rewrite"))
        .unwrap_or_else(|e| panic!("{}", e));
    let name = fact["name"].as_str().unwrap_or("");
    let f = std::fs::read_to_string(repo.join(path)).unwrap_or_else(|e| panic!("{}: {}", path, e));
    let p = pwt::locate(at, repo).unwrap_or_else(|e| panic!("{}", e)).unwrap_or_else(|| panic!("{} is not there", at));
    let base = match read(path, at, &rd, &f) {
        Ok(b) => b,
        Err(loud) => return vec![json!({"fact": name, "at": at, "kind": "-", "edit": "as it is", "outcome": "loud", "detail": loud})],
    };
    let (mut rd2, mut base2) = (None, None);
    if let Some(o) = other {
        let oat = o["at"].as_str().unwrap();
        let how = pwt::reader(&o["read"], oat).unwrap_or_else(|e| panic!("{}", e));
        let b2 = read(path, oat, &how, &f);
        assert!(matches!(&b2, Ok(x) if py_eq(&loads(x), &loads(&base))), "{:?}", (at, &base, &b2));
        rd2 = Some((oat.to_string(), how));
        base2 = b2.ok();
    }

    // The outcome for the other way of reading, for the same edited text.
    let second = |text: &str, kind: &str, expect: Option<(&str, &Value)>| -> Map<String, Value> {
        let mut out = Map::new();
        let Some((oat, how)) = &rd2 else { return out };
        match read(path, oat, how, text) {
            Err(loud) => {
                out.insert("structured".into(), json!("loud"));
                out.insert("structured detail".into(), json!(loud));
            }
            Ok(got) => {
                let (val, was) = (loads(&got), loads(base2.as_ref().unwrap()));
                if kind == "A" {
                    let same = py_eq(&val, &was);
                    out.insert("structured".into(), json!(if same { "same" } else { "other value" }));
                    if !same {
                        out.insert("structured detail".into(), json!(head(&got, 80)));
                    }
                } else {
                    let (how, want) = expect.unwrap();
                    let seen = if how == "is" { py_eq(&val, want) } else { py_in(want, &val) };
                    out.insert("structured".into(), json!(if seen { "seen" } else if py_eq(&val, &was) { "missed" } else { "other value" }));
                }
            }
        }
        out
    };

    // (a JSON part is not a piece of the file's text: only the file as a whole is edited then)
    let target: Option<&str> = if p == f { Some(&f) } else if f.matches(p.as_str()).count() == 1 { Some(&p) } else { None };
    let put = |new: &str| -> String { if p == f { new.to_string() } else { f.replace(p.as_str(), new) } };
    let start = |kind: &str, edit: &str, outcome: &str| -> Vec<(&'static str, Value)> {
        vec![("fact", json!(name)), ("at", json!(at)), ("some", json!(truthy(&place["some"]))), ("kind", json!(kind)), ("edit", json!(edit)), ("outcome", json!(outcome))]
    };
    let mut out = vec![];
    let meant = means(path, &f).ok().flatten();
    let mut cands: Vec<(String, Option<String>)> = match target { Some(t) => rewrites(t, &rd, ext).into_iter().map(|(n, t)| (n, Some(t))).collect(), None => vec![] };
    cands.push(("line ends".into(), None));
    if [".py", ".yml", ".yaml", ".toml", ".rs"].contains(&ext) {
        cands.push(("indentation".into(), None));
    }
    if ext == ".json" {
        for n in ["JSON compact", "JSON indented", "JSON keys sorted"] {
            cands.push((n.into(), None));
        }
    }
    for (edit, new) in &cands {
        let text = match new {
            None => match edit.as_str() {
                "line ends" => f.replace("\r\n", "\n").replace('\n', "\r\n"),
                "indentation" => multiline(r"^( {4})+").replace_all(&f, |c: &Captures| "  ".repeat(c[0].len() / 4)).into_owned(),
                json_edit => {
                    let v: Value = serde_json::from_str(&f).unwrap_or_else(|e| panic!("{}: {}", path, e));
                    match json_edit {
                        "JSON compact" => serde_json::to_string(&v).unwrap(),
                        "JSON indented" => pwt::dumps_indent(&v, 4),
                        _ => pwt::dumps_indent(&sort_keys(&v), 1),
                    }
                }
            },
            Some(n) if Some(n.as_str()) == target => continue,
            Some(n) => put(n),
        };
        if text == f {
            continue;
        }
        let Ok(now) = means(path, &text) else { continue };      // the rewrite broke the file: not a rewrite anyone would keep
        let verified = match &now {
            None if !SAFE.contains(&edit.as_str()) => false,         // cannot be checked here that the file means the same
            Some(m) if edit != "constant pulled out" && meant.as_ref() != Some(m) => continue,     // it changed what the file means: not of kind A
            _ => true,
        };
        let mut fields;
        let got = read(path, at, &rd, &text);
        match &got {
            Err(loud) => {
                fields = start("A", edit, "loud");
                fields.push(("detail", json!(loud)));
            }
            Ok(g) if py_eq(&loads(g), &loads(&base)) => fields = start("A", edit, "same"),
            Ok(g) => {
                fields = start("A", edit, "other value");
                fields.push(("detail", json!(format!("{} -> {}", head(&base, 70), head(g, 70)))));
            }
        }
        fields.push(("verified", json!(verified)));
        out.push(row(&fields, second(&text, "A", None)));
    }
    let kind = rd_str(&rd, "as").unwrap_or("string");
    for (edit, new, (how, value)) in target.map(|t| changes(t, &rd, ext)).unwrap_or_default() {
        let text = put(&new);
        if means(path, &text).is_err() {
            continue;
        }
        let want = wanted(kind, &value);
        let got = match read(path, at, &rd, &text) {
            Err(loud) => {
                let mut fields = start("B", &edit, "loud");
                fields.push(("detail", json!(loud)));
                out.push(row(&fields, second(&text, "B", Some((how, &want)))));
                continue;
            }
            Ok(g) => g,
        };
        let (val, was) = (loads(&got), loads(&base));
        let seen = if truthy(&rd["rewrite"]) { !py_eq(&val, &was) } else if how == "is" { py_eq(&val, &want) } else { py_in(&want, &val) };
        let outcome = if seen { "seen" } else if py_eq(&val, &was) { "missed" } else { "other value" };
        let mut fields = start("B", &edit, outcome);
        fields.push(("detail", json!(format!("{} -> {}", head(&base, 60), head(&got, 60)))));
        out.push(row(&fields, second(&text, "B", Some((how, &want)))));
    }
    out
}

/// The path made absolute and normalized, as Python's os.path.abspath does (no symbolic links are followed).
fn abspath(p: &str) -> std::path::PathBuf {
    let mut out = std::path::PathBuf::new();
    for c in pwt::absolute(Path::new(p)).components() {
        match c {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                out.pop();
            }
            other => out.push(other),
        }
    }
    out
}

fn s<'a>(v: &'a Value, key: &str) -> &'a str {
    v.get(key).and_then(Value::as_str).unwrap_or("")
}

fn main() {
    let args = Args::parse(USAGE, &["structured", "out"], &[]);
    if args.positional.is_empty() {
        Args::fail(USAGE, "the following arguments are required: repos");
    }
    let alt: Value = match args.get("structured") {
        Some(file) => serde_json::from_str(&std::fs::read_to_string(file).unwrap_or_else(|e| panic!("{}: {}", file, e))).expect("JSON"),
        None => json!({}),
    };
    let mut rows: Vec<Value> = vec![];
    for repo in &args.positional {
        let repo = abspath(repo);
        let name = repo.file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
        let facts: Value = serde_json::from_str(&std::fs::read_to_string(repo.join(pwt::FACTS)).expect(pwt::FACTS)).expect("JSON");
        for fact in facts.as_array().unwrap() {
            for place in fact["places"].as_array().unwrap() {
                let by_pattern = place.as_object().map_or(false, |_| place.get("read").and_then(Value::as_object).map_or(false, |r| r.contains_key("find") || r.contains_key("find_all")));
                if by_pattern {                                  // (the places read by a pattern)
                    let at = s(place, "at");
                    let other = alt.get(format!("{}|{}|{}", name, at, s(fact, "name"))).filter(|v| truthy(v)).or_else(|| alt.get(format!("{}|{}", name, at))).filter(|v| truthy(v));
                    for r in trial(&repo, fact, place, other) {
                        let mut m = Map::new();
                        m.insert("repo".into(), json!(name));
                        m.extend(r.as_object().unwrap().clone());
                        rows.push(Value::Object(m));
                    }
                }
            }
        }
    }
    let places = |part: &[&Value]| part.iter().map(|r| (s(r, "repo"), s(r, "at"), s(r, "fact"))).collect::<BTreeSet<_>>().len();
    for (kind, title) in [("A", "A: the value is left as it is"), ("B", "B: the value is changed")] {
        let part: Vec<&Value> = rows.iter().filter(|r| s(r, "kind") == kind).collect();
        let mut tally: BTreeMap<(String, String), usize> = BTreeMap::new();
        for r in &part {
            *tally.entry((s(r, "edit").split(',').next().unwrap().to_string(), s(r, "outcome").to_string())).or_default() += 1;
        }
        let outcomes: BTreeSet<&String> = tally.keys().map(|(_, o)| o).collect();
        println!("\n{}: {} edits over {} places", title, part.len(), places(&part));
        println!("  {:<42}{}", "edit", outcomes.iter().map(|o| format!("{:>13}", o)).collect::<String>());
        let edits: BTreeSet<&String> = tally.keys().map(|(e, _)| e).collect();
        for edit in edits {
            println!("  {:<42}{}", edit, outcomes.iter().map(|o| format!("{:>13}", tally.get(&(edit.clone(), o.to_string())).unwrap_or(&0))).collect::<String>());
        }
        println!("  {:<42}{}", "all", outcomes.iter().map(|o| format!("{:>13}", part.iter().filter(|r| s(r, "outcome") == o.as_str()).count())).collect::<String>());
    }
    let both: Vec<&Value> = rows.iter().filter(|r| r.get("structured").is_some()).collect();
    if !both.is_empty() {
        println!("\nThe {} places that can also be read by structure, the same edits:", places(&both));
        for kind in ["A", "B"] {
            let part: Vec<&Value> = both.iter().filter(|r| s(r, "kind") == kind).cloned().collect();
            let outcomes: BTreeSet<&str> = part.iter().flat_map(|r| [s(r, "outcome"), s(r, "structured")]).collect();
            let count = |key: &str, o: &str| part.iter().filter(|r| s(r, key) == o).count();
            println!("  {}: {} edits   {}", kind, part.len(), outcomes.iter().map(|o| format!("{:>13}", o)).collect::<String>());
            println!("     by pattern      {}", outcomes.iter().map(|o| format!("{:>13}", count("outcome", o))).collect::<String>());
            println!("     by structure    {}", outcomes.iter().map(|o| format!("{:>13}", count("structured", o))).collect::<String>());
        }
    }
    if let Some(out) = args.get("out") {
        pwt::write_json(out, &json!(rows), 1);
    }
}
