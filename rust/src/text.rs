//! What is done with a place's text besides reading it: writing a value back through a pattern,
//! the part of a long place a reader is shown, what surrounds a small one, the question a reader
//! is asked, and what calibration measured about readers (pw maintain, calibrate, discover and
//! propagate use them; `pw kernel` serves them to the tests).
use crate::kernel::interval;
use crate::read::*;
use crate::util::*;
use rustpython_parser::ast::{Ranged, Stmt};
use serde_json::{json, Map, Value};
use std::path::Path;

fn s<'a>(v: &'a Value, key: &str) -> &'a str {
    v.get(key).and_then(Value::as_str).unwrap_or("")
}

/// How a value is written in a file, for a kind of pattern: the reverse of reading it.
fn spell(kind: &str, term: &str) -> R<String> {
    let value: Value = serde_json::from_str(term).map_err(|_| format!("{} cannot be written as a {}", term, kind))?;
    match (kind, &value) {
        ("string", Value::String(x)) => Ok(x.clone()),
        ("nat" | "int", Value::Number(n)) if n.is_i64() || n.is_u64() => Ok(n.to_string()),
        ("permille", Value::Number(n)) if n.is_i64() || n.is_u64() => {
            let v = n.as_i64().unwrap_or(0);
            let (whole, rest) = (v.div_euclid(1000), v.rem_euclid(1000));
            Ok(if rest == 0 { format!("{}.0", whole) } else { format!("{}.{:03}", whole, rest).trim_end_matches('0').trim_end_matches('.').to_string() })
        }
        _ => Err(format!("{} cannot be written as a {}", term, kind)),
    }
}

/// A place whose names are read spelled otherwise (`spell`, `names`) is not written back: how
/// the place would spell a new name is not determined by how users write it.
fn respelled(rd: &Value) -> R<()> {
    if rd.get("spell").is_some() || rd.get("names").is_some() {
        return Err("it reads names spelled otherwise than they are written there (\"spell\", \"names\"): how it would write a new one is for a person".into());
    }
    Ok(())
}

/// The text with the value a pattern reads replaced by `term`: reading in reverse. Only one value
/// found by `find` (inside `within`), not rewritten; what was written has to read back as `term`.
pub fn write_pattern(rd: &Value, text: &str, term: &str) -> R<String> {
    respelled(rd)?;
    if s(rd, "language") != "pattern" || rd.get("find").and_then(Value::as_str).is_none() || rd.get("rewrite").map_or(false, |r| !r.is_null()) {
        return Err("only a single value read by `find`, without `rewrite`, can be written back".into());
    }
    let within: Vec<&str> = rd.get("within").and_then(Value::as_array).into_iter().flatten().filter_map(Value::as_str).collect();
    if rd.get("each").and_then(Value::as_bool).unwrap_or(false) {
        // every match states the value: each is written
        let (mut start, mut piece) = (0usize, text.to_string());
        for step in &within {
            let found: Vec<_> = rx(step)?.captures_iter(&piece).collect();
            if found.len() != 1 {
                return Err(format!("`within` matches {} times here; it has to match exactly once", found.len()));
            }
            let g = found[0].get(1).ok_or("the pattern's group took no part in the match")?;
            let (a, b) = (g.start(), g.end());
            start += a;
            piece = piece[a..b].to_string();
        }
        let spelled = spell(s(rd, "as"), term)?;
        let spans: Vec<(usize, usize)> = rx(s(rd, "find"))?.captures_iter(&piece).filter_map(|c| c.get(1)).map(|g| (start + g.start(), start + g.end())).collect();
        if spans.is_empty() {
            return Err("the pattern matches nothing here".into());
        }
        let mut new = text.to_string();
        for (a, b) in spans.iter().rev() {
            new.replace_range(*a..*b, &spelled);
        }
        let back = read_pattern(rd, &new).map_err(|e| format!("after writing, the place can no longer be read: {}", e))?;
        if serde_json::from_str::<Value>(&back).ok() != serde_json::from_str::<Value>(term).ok() {
            return Err(format!("after writing, the place reads as {}, not {}", back, term));
        }
        return Ok(new);
    }
    let steps: Vec<&str> = within.iter().copied().chain([s(rd, "find")]).collect();
    let (mut start, mut piece) = (0usize, text.to_string());
    for step in steps {
        let found: Vec<_> = rx(step)?.captures_iter(&piece).collect();
        if found.len() != 1 {
            return Err(format!("the pattern matches {} times here; it has to match exactly once", found.len()));
        }
        let g = found[0].get(1).ok_or("the pattern's group took no part in the match")?;
        let (a, b) = (g.start(), g.end());
        start += a;
        piece = piece[a..b].to_string();
    }
    let new = format!("{}{}{}", &text[..start], spell(s(rd, "as"), term)?, &text[start + piece.len()..]);
    let back = read_pattern(rd, &new).map_err(|e| format!("after writing, the place can no longer be read: {}", e))?;
    if serde_json::from_str::<Value>(&back).ok() != serde_json::from_str::<Value>(term).ok() {
        return Err(format!("after writing, the place reads as {}, not {}", back, term));
    }
    Ok(new)
}

/// The text with the one value a structured way of reading reads (a key of a TOML, JSON or YAML
/// file, a Python or Rust literal) replaced by `term`, the rest of the file as it was written: the
/// value is found as it is spelled in the text, and of its occurrences exactly one must be the one
/// that is read (replacing it, and only it, makes the place read `term`). For a data file, the file
/// read whole must then differ from what it was in that one value and nothing else.
pub fn write_value(rd: &Value, text: &str, term: &str) -> R<String> {
    respelled(rd)?;
    let now = compute(rd, text).map_err(|e| format!("it cannot be read now: {}", e))?;
    let (was, to): (Value, Value) = match (serde_json::from_str(&now), serde_json::from_str(term)) {
        (Ok(a @ (Value::String(_) | Value::Number(_))), Ok(b @ (Value::String(_) | Value::Number(_)))) => (a, b),
        (Ok(Value::Array(_)), Ok(Value::Array(_))) => return write_list(rd, text, &now, term),
        _ => return Err("only one value (a string or a number), or a list of them, can be written back into its place".into()),
    };
    let plain = |v: &Value| match v { Value::String(x) => x.clone(), other => other.to_string() };
    let (old, new) = (plain(&was), plain(&to));
    if old.is_empty() || new.chars().any(|c| matches!(c, '"' | '\'' | '\\' | '\n' | '\r')) {
        return Err("the value cannot be written in the place's own spelling (it is empty, or would need quoting)".into());
    }
    let numeric = was.is_number();
    let starts: Vec<usize> = text.match_indices(old.as_str()).map(|(i, _)| i).filter(|&i| {
        // a number as a whole token: 14 is not the 14 inside 114 or 1.14
        !numeric || {
            let before = text[..i].chars().next_back();
            let after = text[i + old.len()..].chars().next();
            !before.map_or(false, |c| c.is_ascii_digit() || c == '.') && !after.map_or(false, |c| c.is_ascii_digit() || c == '.')
        }
    }).collect();
    let fits: Vec<String> = starts.iter().map(|&i| format!("{}{}{}", &text[..i], new, &text[i + old.len()..]))
        .filter(|n| compute(rd, n).ok().and_then(|b| serde_json::from_str::<Value>(&b).ok()) == Some(to.clone())).collect();
    let written = match fits.len() {
        1 => fits.into_iter().next().unwrap(),
        0 => return Err(format!("{} is not written in the place as a value can be replaced in it", now)),
        n => return Err(format!("{} is written {} times in the place, and replacing any one of them reads as the new value", now, n)),
    };
    if s(rd, "language") == "data" {
        let whole = |t: &str| -> Option<Value> {
            let fmt = s(rd, "format");
            if fmt == "toml" { t.parse::<toml::Table>().ok().and_then(|x| serde_json::to_value(x).ok()) }
            else if fmt == "yaml" { crate::structured::yaml_value(t).ok() }
            else { serde_json::from_str(t).ok() }
        };
        fn leaves(v: &Value, at: String, out: &mut Vec<(String, Value)>) {
            match v {
                Value::Object(o) => o.iter().for_each(|(k, x)| leaves(x, format!("{}.{}", at, k), out)),
                Value::Array(a) => a.iter().enumerate().for_each(|(i, x)| leaves(x, format!("{}[{}]", at, i), out)),
                other => out.push((at, other.clone())),
            }
        }
        let (mut a, mut b) = (vec![], vec![]);
        leaves(&whole(text).ok_or("the file does not parse")?, String::new(), &mut a);
        leaves(&whole(&written).ok_or("after writing, the file does not parse")?, String::new(), &mut b);
        let differ = a.len() != b.len() || a.iter().zip(&b).filter(|(x, y)| x != y).count() != 1;
        if differ {
            return Err("after writing, the file would differ in more than the one value".into());
        }
    }
    Ok(written)
}

/// The text with the one bracketed list a way of reading reads ([...] in TOML, JSON, YAML, Rust
/// or Python, (...) or {...} in Python) changed to hold `term`'s entries, edited where it stands:
/// an entry no longer laid down is taken out with its comma, a new one is added after the last
/// entry, written as the list writes the others (the same quotes; on a line of its own, with the
/// same indent, where the list has one entry a line). Entries the way of reading does not read (a
/// class name among the functions of `__all__`) are left where they are. Where the way of reading
/// does not sort, the entries it reads have to end in `term`'s order. Read back, it has to give `term`.
pub fn write_list(rd: &Value, text: &str, now: &str, term: &str) -> R<String> {
    let (was, to): (Vec<Value>, Vec<Value>) = (serde_json::from_str(now).map_err(|e| e.to_string())?, serde_json::from_str(term).map_err(|e| e.to_string())?);
    let lit = |v: &Value| -> Option<String> { match v { Value::String(x) => Some(x.clone()), Value::Number(n) if n.is_i64() => Some(n.to_string()), _ => None } };
    if was.iter().chain(&to).any(|v| lit(v).is_none()) {
        return Err("only a list of strings or whole numbers can be written back".into());
    }
    if to.iter().chain(&was).filter_map(|v| v.as_str()).any(|x| x.contains(['"', '\'', '\\', '\n'])) {
        return Err("an entry would need quoting to be written: change the list by hand".into());
    }
    let was_s: Vec<String> = was.iter().filter_map(lit).collect();
    let to_s: Vec<String> = to.iter().filter_map(lit).collect();
    let sorted = |v: &[String]| { let mut v = v.to_vec(); v.sort(); v };
    // the bracketed lists of literals in which every entry read now is written (and maybe others)
    let bytes = text.as_bytes();
    let pairs = [(b'[', b']'), (b'(', b')'), (b'{', b'}')];
    let (mut spans, mut near) = (vec![], false);
    for (i, &b) in bytes.iter().enumerate() {
        let Some(&(_, close)) = pairs.iter().find(|(o, _)| *o == b) else { continue };
        let (mut depth, mut quote, mut end) = (0i32, None::<u8>, None);
        for (j, &c) in bytes.iter().enumerate().skip(i) {
            match quote {
                Some(q) => if c == q && bytes[j - 1] != b'\\' { quote = None },
                None if c == b'"' || c == b'\'' => quote = Some(c),
                None if c == b => depth += 1,
                None if c == close => { depth -= 1; if depth == 0 { end = Some(j); break } }
                None => {}
            }
        }
        let Some(end) = end else { continue };
        let items = items_of(&text[i + 1..end], i + 1);
        if items.is_empty() {
            // a list read as empty now is the one empty [ ] (the read-back says whether it was the one read)
            if was_s.is_empty() && b == b'[' && text[i + 1..end].trim().is_empty() {
                spans.push((i + 1, end, items));
            }
            continue;
        }
        if was_s.is_empty() || items.iter().any(|(_, _, v)| v.is_none()) {
            continue;
        }
        let read: Vec<String> = items.iter().filter_map(|(_, _, v)| v.clone()).filter(|v| was_s.contains(v)).collect();
        if sorted(&read) == sorted(&was_s) {
            spans.push((i + 1, end, items));
        } else if !read.is_empty() {
            near = true;
        }
    }
    let (start, end, items) = match spans.len() {
        1 => spans.remove(0),
        0 if near => return Err("no one bracketed list in the place holds every entry read now: change the list by hand".into()),
        0 => return Err("the entries are not written in the place as one bracketed list of literals ([...]): change the list by hand".into()),
        n => return Err(format!("the entries are written in {} lists in the place; which one is read cannot be told", n)),
    };
    let sorts = rd.get("sort").and_then(Value::as_bool).unwrap_or(false);
    let others = items.iter().any(|(_, _, v)| !was_s.contains(v.as_ref().unwrap()));
    let inner = &text[start..end];
    let quote = items.iter().find_map(|(a, _, _)| text[*a..].chars().next().filter(|c| *c == '"' || *c == '\'')).unwrap_or('"');
    let spell = |x: &str, like_number: bool| if like_number { x.to_string() } else { format!("{}{}{}", quote, x, quote) };
    let number = |x: &str| to.iter().chain(&was).any(|v| v.is_number() && lit(v).as_deref() == Some(x));
    // what stays, in the file's order; then what is new, after the last entry
    let keep: Vec<usize> = (0..items.len()).filter(|k| { let v = items[*k].2.as_ref().unwrap(); !was_s.contains(v) || to_s.contains(v) }).collect();
    let had: Vec<String> = keep.iter().map(|k| items[*k].2.clone().unwrap()).collect();
    let mut added: Vec<String> = to_s.iter().filter(|v| !had.contains(v)).cloned().collect();
    if !sorts {
        // the entries read have to come out in the laid-down order: where they already do, only new ones are appended
        let read_kept: Vec<String> = had.iter().filter(|v| was_s.contains(v)).cloned().collect();
        let in_order = to_s.iter().filter(|v| read_kept.contains(v)).cloned().collect::<Vec<_>>() == read_kept;
        if !in_order {
            if others {
                return Err("the list holds entries the way of reading does not read, and the laid-down order cannot be made around them: change the list by hand".into());
            }
            // nothing else is in it: the entries are put in the laid-down order
            added = to_s.clone();
            return render(text, start, end, inner, &[], &added.iter().map(|x| spell(x, number(x))).collect::<Vec<_>>(), &items, rd, &to, sorts);
        }
    }
    added.retain(|x| !x.is_empty());
    let kept_text: Vec<(usize, usize)> = keep.iter().map(|k| (items[*k].0, items[*k].1)).collect();
    render(text, start, end, inner, &kept_text, &added.iter().map(|x| spell(x, number(x))).collect::<Vec<_>>(), &items, rd, &to, sorts)
}

/// The list's inside with only the kept entries (as they are written, where they are) and the
/// new ones after the last of them; or, where none is kept, the new ones laid out as the list was.
fn render(text: &str, start: usize, end: usize, inner: &str, kept: &[(usize, usize)], added: &[String], items: &[(usize, usize, Option<String>)],
          rd: &Value, to: &[Value], sorts: bool) -> R<String> {
    let line_of = |a: usize| text[..a].matches('\n').count();
    let one_a_line = inner.contains('\n') && (items.len() < 2 || items.windows(2).all(|w| line_of(w[0].0) != line_of(w[1].0)));
    let indent: String = inner.lines().find(|l| !l.trim().is_empty()).map(|l| l.chars().take_while(|c| c.is_whitespace()).collect()).unwrap_or_default();
    let body = if kept.is_empty() && added.is_empty() {
        String::new()                                   // nothing listed: []
    } else if kept.is_empty() {
        let trailing = inner.trim_end().ends_with(',');
        if inner.contains('\n') {
            let close_indent: String = inner.rsplit('\n').next().unwrap_or("").to_string();
            let sep = if one_a_line { format!(",\n{}", indent) } else { ", ".into() };
            format!("\n{}{}{}\n{}", indent, added.join(&sep), if trailing { "," } else { "" }, close_indent)
        } else {
            let pad = inner.starts_with(' ');
            let sep = if inner.contains(", ") || !inner.contains(',') { ", " } else { "," };
            format!("{}{}{}{}", if pad { " " } else { "" }, added.join(sep), if trailing { "," } else { "" }, if pad { " " } else { "" })
        }
    } else {
        // what goes: an entry with the separator after it; the last entry, with the separator before it
        let ranges: Vec<(usize, usize)> = items.iter().enumerate().filter(|(_, it)| !kept.contains(&(it.0, it.1))).map(|(k, it)| {
            match items.get(k + 1) {
                Some(next) if items[k + 1..].iter().any(|x| kept.contains(&(x.0, x.1))) => (it.0, next.0),
                _ => (items[..k].iter().rev().find(|x| kept.contains(&(x.0, x.1))).map_or(it.0, |p| p.1), it.1),
            }
        }).collect();
        let gone = |x: usize| ranges.iter().any(|(a, b)| x >= *a && x < *b);
        let after = kept.iter().map(|k| k.1).max().unwrap();
        let sep = if one_a_line { format!(",\n{}", indent) } else { ", ".into() };
        let mut out = String::new();
        for (x, c) in text[start..end].char_indices().map(|(x, c)| (x + start, c)) {
            if x == after {
                out.extend(added.iter().map(|a| format!("{}{}", sep, a)));
            }
            if !gone(x) {
                out.push(c);
            }
        }
        if after == end {
            out.extend(added.iter().map(|a| format!("{}{}", sep, a)));
        }
        out
    };
    let written = format!("{}{}{}", &text[..start], body, &text[end..]);
    let back = compute(rd, &written).map_err(|e| format!("after writing, the place can no longer be read: {}", e))?;
    let (mut a, mut b): (Vec<Value>, Vec<Value>) = (serde_json::from_str(&back).unwrap_or_default(), to.to_vec());
    if sorts { a.sort_by_key(|v| v.to_string()); b.sort_by_key(|v| v.to_string()); }
    if a != b {
        return Err(format!("after writing, the place reads as {}, not {}", back, serde_json::to_string(to).unwrap_or_default()));
    }
    Ok(written)
}

/// The entries of a list's inside: (start, end) in the text, and the value of each literal (None
/// for anything that is not a string or whole-number literal).
fn items_of(inner: &str, offset: usize) -> Vec<(usize, usize, Option<String>)> {
    let mut out = vec![];
    let mut from = 0;
    for piece in split_top(inner) {
        let lead = piece.len() - piece.trim_start().len();
        let item = piece.trim();
        if !item.is_empty() {
            let a = offset + from + lead;
            out.push((a, a + item.len(), unquote(item)));
        }
        from += piece.len() + 1;
    }
    out
}

/// The pieces of a list's inside, split at the commas that are not inside quotes or brackets.
fn split_top(inner: &str) -> Vec<&str> {
    let (mut out, mut depth, mut quote, mut from) = (vec![], 0i32, None::<char>, 0);
    let chars: Vec<(usize, char)> = inner.char_indices().collect();
    for (k, &(i, c)) in chars.iter().enumerate() {
        match quote {
            Some(q) => if c == q && (k == 0 || chars[k - 1].1 != '\\') { quote = None },
            None if c == '"' || c == '\'' => quote = Some(c),
            None if "([{".contains(c) => depth += 1,
            None if ")]}".contains(c) => depth -= 1,
            None if c == ',' && depth == 0 => { out.push(&inner[from..i]); from = i + 1; }
            None => {}
        }
    }
    out.push(&inner[from..]);
    out
}

/// A string or whole-number literal as it is written ("x", 'x', 14): its value; None for anything else.
fn unquote(item: &str) -> Option<String> {
    let item = item.trim();
    let q = item.chars().next()?;
    if (q == '"' || q == '\'') && item.len() >= 2 && item.ends_with(q) && !item[1..item.len() - 1].contains(q) {
        return Some(item[1..item.len() - 1].to_string());
    }
    (item.chars().all(|c| c.is_ascii_digit()) && !item.is_empty()).then(|| item.to_string())
}

fn lines_keep(text: &str) -> Vec<&str> {
    text.split_inclusive('\n').collect()
}

/// The part of a long place a way of reading looks at, as it stands in the file, for a blind
/// reader; None where the whole place is to be shown (it is short, or no smaller part can be told).
pub fn excerpt(rd: &Value, text: &str, least: usize) -> Option<String> {
    let size = text.chars().count();
    if size < least {
        return None;
    }
    let small = |shown: &str| shown.chars().count() * 2 < size;
    if s(rd, "language") == "pattern" {
        if let Some(first) = rd.get("within").and_then(Value::as_array).and_then(|w| w.first()).and_then(Value::as_str) {
            // the lines the first `within` matches, whole, as they stand: what the pattern reads is in them
            let body = text.replace("\r\n", "\n");
            let found: Vec<_> = rx(first).ok()?.find_iter(&body).collect();
            if found.len() == 1 {
                let begin = body[..found[0].start()].rfind('\n').map_or(0, |i| i + 1);
                let shown = match body[found[0].end()..].find('\n') { Some(i) => &body[begin..found[0].end() + i + 1], None => &body[begin..] };
                if small(shown) {
                    return Some(shown.to_string());
                }
            }
        }
    }
    if s(rd, "language") == "rust" {
        if let Some(shown) = crate::structured::rust_lines(rd, text) {
            if small(&shown) {
                return Some(shown);
            }
        }
    }
    if s(rd, "language") == "table" {
        if let Some(shown) = crate::structured::table_lines(rd, text) {
            if small(&shown) {
                return Some(shown);
            }
        }
    }
    if s(rd, "language") == "data" && s(rd, "format") == "toml" {
        let lines = lines_keep(text);
        let mut starts = vec![0];
        starts.extend((1..lines.len()).filter(|i| lines[*i].trim_start().starts_with('[')));
        let ends: Vec<usize> = starts.iter().skip(1).cloned().chain([lines.len()]).collect();
        let kept: Vec<String> = starts.iter().zip(ends).map(|(a, b)| lines[*a..b].concat()).filter(|p| read_data(rd, p).is_ok()).collect();
        let shown = kept.concat();
        if !kept.is_empty() && read_data(rd, &shown).ok() == read_data(rd, text).ok() && small(&shown) {
            return Some(shown);
        }
    }
    if s(rd, "language") == "python" && s(rd, "take") == "names" {
        if dedent(text) != text {
            return None;
        }
        let body = parse_python(text)?;
        let line_of = |offset: usize| text[..offset].matches('\n').count();
        let lines = lines_keep(text);
        let (cls, inside): (Option<&Stmt>, &[Stmt]) = match body.as_slice() {
            [c @ Stmt::ClassDef(x)] => (Some(c), &x.body),
            _ => (None, &body),
        };
        let mut heads: Vec<String> = cls.map(|c| vec![lines[line_of(usize::from(c.range().start()))].to_string()]).unwrap_or_default();
        for n in inside {
            let (decorators, first_body) = match n {
                Stmt::FunctionDef(f) => (&f.decorator_list, &f.body),
                Stmt::AsyncFunctionDef(f) => (&f.decorator_list, &f.body),
                _ => continue,
            };
            let own = line_of(usize::from(n.range().start()));
            let first = decorators.iter().map(|d| line_of(usize::from(d.range().start()))).chain([own]).min().unwrap();
            let start_of_body = first_body.first().map(|b| line_of(usize::from(b.range().start()))).unwrap_or(own + 1);
            let head = lines[first..start_of_body.max(first)].concat();
            heads.push(if head.is_empty() { lines[own].to_string() } else { head });
        }
        let shown = heads.concat();
        if !heads.is_empty() && small(&shown) {
            return Some(shown);
        }
    }
    None
}

/// What surrounds a place too small to tell what it belongs to (its enclosing JSON object, or the
/// lines around it); None otherwise. For a reader's orientation only.
pub fn context(subject: &str, cwd: &Path, small: usize, lines: usize) -> Option<String> {
    let (path, part) = subject.split_once("::")?;
    let content = locate(subject, cwd)?;
    if part.is_empty() || content.len() > small {
        return None;
    }
    let text = std::fs::read_to_string(cwd.join(path)).ok()?;
    let cut = |x: String| x.chars().take(2500).collect::<String>();
    if path.ends_with(".json") {
        let mut around: Value = serde_json::from_str(&text).ok()?;
        let keys: Vec<&str> = part.split('.').collect();
        for key in &keys[..keys.len() - 1] {
            around = match around {
                Value::Array(a) => a.get(key.parse::<usize>().ok()?)?.clone(),
                Value::Object(o) => o.get(*key)?.clone(),
                _ => return None,
            };
        }
        let mut out = Vec::new();
        let mut ser = serde_json::Serializer::with_formatter(&mut out, serde_json::ser::PrettyFormatter::with_indent(b" "));
        serde::Serialize::serialize(&around, &mut ser).ok()?;
        return Some(cut(String::from_utf8(out).ok()?));
    }
    let content = String::from_utf8(content).ok()?;
    let at = text.find(&content)?;
    let before = lines_keep(&text[..at]);
    let after = lines_keep(&text[at + content.len()..]);
    let b = &before[before.len().saturating_sub(lines)..];
    let a = &after[..after.len().min(lines + 1)];
    Some(cut(format!("{}{}{}", b.concat(), content, a.concat())))
}

/// What a reader of a place is asked, and the identity of that question (pw/kernel.py question).
pub fn question(fact: &Value, place: &Value) -> (String, String) {
    const SOME: &str = " This passage is only expected to mention some of them (it is an example, an excerpt, a list of highlights): give the ones it mentions, and none it does not.";
    let text = format!("{}: {}", s(fact, "name"), s(fact, "text"));
    if place.get("some").and_then(Value::as_bool).unwrap_or(false) {
        (text + SOME, sha(&[s(fact, "asked"), "some"]))
    } else {
        (text, s(fact, "asked").to_string())
    }
}

/// Per reader: every measurement made in this repository, added up, with the bounds the counts
/// allow. `instructions`: only those made under these; None: per (model, instructions).
pub fn measurements(cwd: &Path, instructions: Option<&str>) -> R<Vec<Value>> {
    let Ok(text) = std::fs::read_to_string(cwd.join("pw-calibration.json")) else { return Ok(vec![]) };
    let runs: Value = serde_json::from_str(&text).map_err(|e| format!("pw-calibration.json is not JSON: {}", e))?;
    let mut out: Vec<(String, Option<String>, Map<String, Value>)> = vec![];
    let mut of: Vec<Vec<&Value>> = vec![];
    for r in runs.as_array().into_iter().flatten() {
        let under = r.get("instructions").and_then(Value::as_str).map(String::from);
        if instructions.map_or(false, |i| under.as_deref() != Some(i)) {
            continue;
        }
        let model = s(r, "model").to_string();
        let key = if instructions.is_some() { None } else { under.clone() };
        let at = match out.iter().position(|(m, u, _)| *m == model && *u == key) {
            Some(i) => i,
            None => {
                let mut m = Map::new();
                for k in ["runs", "planted", "read", "stuck", "decoys", "accepted", "twice", "picked"] {
                    m.insert(k.into(), json!(0));
                }
                out.push((model, key, m));
                of.push(vec![]);
                out.len() - 1
            }
        };
        of[at].push(r);
        let m = &mut out[at].2;
        m["runs"] = json!(m["runs"].as_i64().unwrap() + 1);
        for (key, src, name) in [("planted", "planted", "n"), ("read", "planted", "read"), ("stuck", "planted", "stuck"), ("decoys", "decoys", "n"),
                                 ("accepted", "decoys", "accepted"), ("twice", "twice", "n"), ("picked", "twice", "picked")] {
            let add = r.get(src).and_then(|x| x.get(name)).and_then(Value::as_i64).unwrap_or(0);
            m[key] = json!(m[key].as_i64().unwrap() + add);
        }
    }
    Ok(out.into_iter().zip(of).map(|((model, under, mut m), runs)| {
        // the planted changes that say nothing of how the reader reads (kernel::left_out)
        let left = crate::kernel::left_out(&runs);
        let n: i64 = left.iter().filter_map(|x| x["n"].as_i64()).sum();
        m["planted"] = json!(m["planted"].as_i64().unwrap() - n);
        m.insert("left out".into(), json!(left));
        let n = |k: &str| m[k].as_f64().unwrap_or(0.0);
        let rate = |k: f64, n: f64| { let (lo, hi) = interval(k, n); json!([lo, hi]) };
        let (planted, decoys, twice) = (n("planted"), n("decoys"), n("twice"));
        let (read, stuck, accepted, picked) = (n("read"), n("stuck"), n("accepted"), n("picked"));
        if planted > 0.0 {
            m.insert("read rate".into(), rate(read, planted));
            m.insert("stuck rate".into(), rate(stuck, planted));
        }
        if decoys > 0.0 {
            m.insert("accept rate".into(), rate(accepted, decoys));
        }
        if twice > 0.0 {
            m.insert("pick rate".into(), rate(picked, twice));
        }
        m.insert("model".into(), json!(model));
        m.insert("instructions".into(), json!(under));
        Value::Object(m)
    }).collect())
}

/// One operation on text, files and measurements, as pw/kernel.py asks for it.
pub fn op(req: &Value) -> Option<R<Value>> {
    let cwd = Path::new(req.get("cwd").and_then(Value::as_str).unwrap_or("."));
    let text = s(req, "text");
    let rd = &req["reader"];
    Some(match s(req, "op") {
        "reader" => reader(&req["read"], s(req, "at")),
        "compute" => compute(rd, text).map(|v| json!(v)),
        "write_pattern" => write_pattern(rd, text, s(req, "term")).map(|v| json!(v)),
        "excerpt" => Ok(json!(excerpt(rd, text, req.get("least").and_then(Value::as_u64).unwrap_or(1500) as usize))),
        "context" => Ok(json!(context(s(req, "subject"), cwd, req.get("small").and_then(Value::as_u64).unwrap_or(300) as usize,
                                      req.get("lines").and_then(Value::as_u64).unwrap_or(8) as usize))),
        "part" => Ok(json!(match s(req, "kind") { "md" => md_section(text, s(req, "part")), "json" => json_part(text, s(req, "part")), _ => py_part(text, s(req, "part")) })),
        "locate" => Ok(json!(locate(s(req, "subject"), cwd).map(|b| String::from_utf8_lossy(&b).into_owned()))),
        "subject_id" => Ok(json!(subject_id(s(req, "subject"), cwd))),
        "unreadable" => Ok(json!(unreadable(s(req, "subject"), cwd))),
        "anchored" => Ok(json!(anchored(s(req, "quote"), s(req, "subject"), cwd))),
        "question" => { let (t, a) = question(&req["fact"], &req["place"]); Ok(json!([t, a])) }
        "measurements" => measurements(cwd, req.get("instructions").and_then(Value::as_str)).map(|v| json!(v)),
        // what a Rust file says, aside from layout and comments (its tokens), or why it does not parse
        "rust_tokens" => syn::parse_file(text).map(|f| { let mut t = proc_macro2::TokenStream::new(); quote::ToTokens::to_tokens(&f, &mut t); json!(t.to_string()) })
            .map_err(|e| format!("the file does not parse as Rust: {}", e)),
        "interval" => { let (lo, hi) = interval(req["k"].as_f64().unwrap_or(0.0), req["n"].as_f64().unwrap_or(0.0)); Ok(json!([lo, hi])) }
        _ => return None,
    })
}

#[cfg(test)]
mod empty {
    use super::*;
    use crate::read::reader;

    #[test]
    fn a_list_is_written_empty_and_from_empty() {
        // "nothing is allowed" laid down is written as []; and from [] the entries are written in
        let data = reader(&json!({"data": "p.egress"}), "root.json").unwrap();
        let text = "{\"p\": {\"egress\": [\"llm\", \"web\"], \"other\": []}}\n";
        assert_eq!(write_value(&data, text, "[]").unwrap(), "{\"p\": {\"egress\": [], \"other\": []}}\n");
        let none = "{\"p\": {\"egress\": []}}\n";
        assert_eq!(write_value(&data, none, "[\"llm\"]").unwrap(), "{\"p\": {\"egress\": [\"llm\"]}}\n");
        let py = reader(&json!({"python": "value"}), "a.py::ALLOWED").unwrap();
        assert_eq!(write_value(&py, "ALLOWED = [\n    'a',\n    'b',\n]\n", "[]").unwrap(), "ALLOWED = []\n");
        assert_eq!(write_value(&py, "ALLOWED = []\n", "[\"a\", \"b\"]").unwrap(), "ALLOWED = [\"a\", \"b\"]\n");
        // two empty lists in the place: which one is read cannot be told from the text, and the
        // read-back says so where the wrong one would be written
        let both = "{\"p\": {\"other\": [], \"egress\": []}}\n";
        assert!(write_value(&data, both, "[\"llm\"]").is_err());
    }
}
