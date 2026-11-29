//! What the experiments (rust/examples/<name>.rs) share: the pw executable, asked for one
//! operation at a time, and a few things the experiments' output needs. It is not part of the
//! tool: the tool is the one executable.
//!
//!     pw kernel   one operation on a record: claim, sync, read, decline, sign_off, prove, verify,
//!                 withdraw, recheck, needs_lean, adopt, state (a JSON request on stdin, a JSON reply);
//!                 and, with no record, the ways of reading: reader, compute, locate, ...
//!     pw lean     one operation of the Lean gate
//!     pw check    hold the declared facts against the files
//!
//! Nothing here judges or writes the record: every verdict and every line of the record comes
//! from the executable.
#![allow(dead_code)]

use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

pub const LOG: &str = "pw-log.jsonl"; // the record, kept in the repository it is about
pub const FACTS: &str = "pw-facts.json"; // a project's list of facts and the places that state them
pub const RULES: &str = "pw-rules.json"; // a project's own decision about when a reading stands
pub const CALIBRATION: &str = "pw-calibration.json"; // what pw calibrate measured about the readers

/// The repository this checkout is (the parent of rust/).
pub fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().to_path_buf()
}

pub fn lean_dir() -> PathBuf {
    root().join("lean")
}

/// The pw executable: PW_BIN, else the release build in this checkout (rust/target/release/pw),
/// built first if it is not there.
pub fn pw_binary() -> PathBuf {
    static FOUND: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    FOUND.get_or_init(|| match std::env::var_os("PW_BIN") {
        Some(p) if !p.is_empty() => PathBuf::from(p),
        _ => {
            let built = root().join("rust").join("target").join("release").join("pw");
            if !built.exists() {
                eprintln!("building the pw executable (cargo build --release --bin pw) ...");
                let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
                let _ = Command::new(cargo).args(["build", "--release", "--bin", "pw", "--manifest-path"]).arg(root().join("rust").join("Cargo.toml")).status();
            }
            built
        }
    }).clone()
}

fn missing() -> String {
    format!("the pw executable is not there ({}): cargo build --release in rust/ (or point PW_BIN at it)", pw_binary().display())
}

/// What went wrong, as the executable names it: KernelError, GateError, ValueError, ...
#[derive(Debug, Clone)]
pub struct PwError {
    pub kind: String,
    pub msg: String,
}

impl std::fmt::Display for PwError {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(&self.msg)
    }
}

pub type R<T> = Result<T, PwError>;

fn kernel_error(msg: String) -> PwError {
    PwError { kind: "KernelError".into(), msg }
}

/// Run a program with `input` on stdin; (exit status, stdout, stderr).
pub fn run_with_input(cmd: &mut Command, input: &str) -> std::io::Result<(i32, String, String)> {
    let mut child = cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn()?;
    let mut stdin = child.stdin.take().unwrap();
    let input = input.as_bytes().to_vec();
    let feeder = std::thread::spawn(move || {
        let _ = stdin.write_all(&input);
    });
    let out = child.wait_with_output()?;
    let _ = feeder.join();
    Ok((out.status.code().unwrap_or(-1), String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned()))
}

/// One request to the executable; its answer, or the error it names.
pub fn ask(command: &str, request: &Value) -> R<Value> {
    let (code, stdout, stderr) = run_with_input(Command::new(pw_binary()).arg(command), &request.to_string()).map_err(|_| kernel_error(missing()))?;
    if code != 0 || stdout.trim().is_empty() {
        let e = stderr.trim();
        let e = e.strip_prefix("pw: ").unwrap_or(e);
        return Err(kernel_error(if e.is_empty() { format!("pw {} failed ({})", command, code) } else { e.to_string() }));
    }
    let out: Value = serde_json::from_str(&stdout).map_err(|e| kernel_error(format!("pw {} answered something that is not JSON: {}", command, e)))?;
    if let Some(e) = out.get("error") {
        let kind = out.get("kind").and_then(Value::as_str).unwrap_or("KernelError");
        let kind = if kind == "GateError" || kind == "ValueError" { kind } else { "KernelError" };
        return Err(PwError { kind: kind.into(), msg: e.as_str().map(str::to_string).unwrap_or_else(|| e.to_string()) });
    }
    Ok(out.get("ok").cloned().unwrap_or(Value::Null))
}

/// An operation that needs no record (the ways of reading, places, ...).
pub fn text_op(op: &str, args: Value) -> R<Value> {
    let mut req = Map::new();
    req.insert("op".into(), json!(op));
    if let Value::Object(m) = args {
        req.extend(m);
    }
    ask("kernel", &Value::Object(req))
}

fn sha10(text: &str) -> String {
    let d = Sha256::digest(text.as_bytes());
    d.iter().map(|b| format!("{:02x}", b)).collect::<String>()[..10].to_string()
}

/// The id of the instructions a blind reader is given now (pw/reader.txt).
pub fn instructions() -> String {
    let text = std::fs::read_to_string(root().join("pw").join("reader.txt")).expect("pw/reader.txt");
    sha10(&text)
}

/// A way to read a place by a regular expression, in the form the record keeps.
pub fn pattern(find: Option<&str>, find_all: Option<&str>, kind: &str, sort: bool, unique: bool, within: Option<Value>, rewrite: Option<Value>) -> R<Value> {
    let mut read = Map::new();
    if let Some(f) = find {
        read.insert("find".into(), json!(f));
    }
    if let Some(f) = find_all {
        read.insert("find_all".into(), json!(f));
    }
    read.insert("as".into(), json!(kind));
    if sort {
        read.insert("sort".into(), json!(true));
    }
    if unique {
        read.insert("unique".into(), json!(true));
    }
    for (key, value) in [("within", within), ("rewrite", rewrite)] {
        if let Some(v) = value {
            if truthy(&v) {
                read.insert(key.into(), v);
            }
        }
    }
    text_op("reader", json!({ "read": Value::Object(read), "at": "(a pattern)" }))
}

/// The way of reading a place that its declaration describes ("read" in pw-facts.json).
pub fn reader(read: &Value, at: &str) -> R<Value> {
    text_op("reader", json!({ "read": read, "at": at }))
}

/// What a way of reading (in the record's form) reads off a text, as a Lean term.
pub fn compute(rd: &Value, text: &str) -> R<String> {
    text_op("compute", json!({ "reader": rd, "text": text })).map(|v| v.as_str().map(str::to_string).unwrap_or_else(|| v.to_string()))
}

/// The content a subject (`path` or `path::part`) names; None if it is not there.
pub fn locate(subject: &str, cwd: &Path) -> R<Option<String>> {
    text_op("locate", json!({ "subject": subject, "cwd": cwd.to_string_lossy() })).map(|v| v.as_str().map(str::to_string))
}

/// A record, acted on through the executable. `actor` is who the lines this adds are by.
pub struct Kernel {
    pub db: PathBuf,
    pub actor: String,
    pub lean_dir: Option<PathBuf>,
    /// every comparison put to Lean (--lean always), or only what has to be worked out
    pub always: bool,
}

impl Kernel {
    pub fn new(db: &Path, actor: &str, lean_dir: Option<&Path>) -> Kernel {
        let db = absolute(db);
        if let Some(parent) = db.parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        Kernel { db, actor: actor.to_string(), lean_dir: lean_dir.map(absolute), always: false }
    }

    pub fn op(&self, op: &str, args: Value) -> R<Value> {
        let mut req = Map::new();
        req.insert("db".into(), json!(self.db.to_string_lossy()));
        req.insert("actor".into(), json!(self.actor));
        req.insert("always".into(), json!(self.always));
        if let Some(l) = &self.lean_dir {
            req.insert("lean_dir".into(), json!(l.to_string_lossy()));
        }
        req.insert("op".into(), json!(op));
        if let Value::Object(m) = args {
            req.extend(m);
        }
        ask("kernel", &Value::Object(req))
    }

    /// What the record says, as `pw state` replays it.
    pub fn state(&self) -> R<Value> {
        self.op("state", json!({}))
    }

    /// Declare that the listed places all state the same fact.
    pub fn claim(&self, name: &str, typ: &str, places: Value) -> R<Value> {
        self.op("claim", json!({ "name": name, "type": typ, "places": places, "gloss": "", "instructions": [], "defined": null }))
    }

    /// Make the standing facts those declared in `path`; facts no longer declared are withdrawn.
    pub fn sync(&self, path: &Path) -> R<Value> {
        self.op("sync", json!({ "path": absolute(path).to_string_lossy() }))
    }

    /// How one place of a fact reads, as a blind reader states it.
    pub fn read_place(&self, h: &str, place: &str, obj: &str, cwd: &Path, quote: &str, blind: bool, model: &str) -> R<Value> {
        self.op("read", json!({ "h": h, "place": place, "obj": obj, "cwd": cwd.to_string_lossy(), "quote": quote,
                                 "blind": blind, "model": model, "instructions": instructions() }))
    }

    /// Hold every fact the record declares against the files in `cwd`, appending what was computed.
    pub fn recheck(&self, cwd: &Path) -> R<Value> {
        self.op("recheck", json!({ "cwd": cwd.to_string_lossy() }))
    }

    pub fn verify(&self, proofs: Option<Value>) -> R<Value> {
        self.op("verify", json!({ "proofs": proofs }))
    }
}

pub fn absolute(p: &Path) -> PathBuf {
    if p.is_absolute() { p.to_path_buf() } else { std::env::current_dir().unwrap().join(p) }
}

/// A directory of its own under the system's temporary directory, removed when dropped.
pub struct TempDir(pub PathBuf);

impl TempDir {
    pub fn new(prefix: &str) -> TempDir {
        static N: AtomicU64 = AtomicU64::new(0);
        let base = std::env::temp_dir();
        loop {
            let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.subsec_nanos()).unwrap_or(0);
            let p = base.join(format!("{}{}-{}-{:08x}", prefix, std::process::id(), N.fetch_add(1, Ordering::Relaxed), nanos));
            if std::fs::create_dir(&p).is_ok() {
                return TempDir(p);
            }
        }
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Whether a JSON value counts as true, as Python's `if value:` would.
pub fn truthy(v: &Value) -> bool {
    match v {
        Value::Null => false,
        Value::Bool(b) => *b,
        Value::Number(n) => n.as_f64().map(|x| x != 0.0).unwrap_or(true),
        Value::String(s) => !s.is_empty(),
        Value::Array(a) => !a.is_empty(),
        Value::Object(o) => !o.is_empty(),
    }
}

/// Equality as Python has it for what json.loads gives: numbers by value (1 == 1.0, True == 1),
/// objects whatever the order of their keys.
pub fn py_eq(a: &Value, b: &Value) -> bool {
    fn num(v: &Value) -> Option<f64> {
        match v {
            Value::Bool(b) => Some(if *b { 1.0 } else { 0.0 }),
            Value::Number(n) => n.as_f64(),
            _ => None,
        }
    }
    match (a, b) {
        (Value::Number(x), Value::Number(y)) => match (x.as_i64(), y.as_i64(), x.as_u64(), y.as_u64()) {
            (Some(p), Some(q), _, _) => p == q,
            (_, _, Some(p), Some(q)) => p == q,
            _ => x.as_f64() == y.as_f64(),
        },
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Bool(_), Value::Number(_)) | (Value::Number(_), Value::Bool(_)) => num(a) == num(b),
        (Value::Array(x), Value::Array(y)) => x.len() == y.len() && x.iter().zip(y).all(|(p, q)| py_eq(p, q)),
        (Value::Object(x), Value::Object(y)) => x.len() == y.len() && x.iter().all(|(k, v)| y.get(k).map_or(false, |w| py_eq(v, w))),
        _ => a == b,
    }
}

/// `value in list`, with Python's equality.
pub fn py_in(want: &Value, list: &Value) -> bool {
    list.as_array().map_or(false, |l| l.iter().any(|x| py_eq(x, want)))
}

/// The first `n` characters of `s` (Python's s[:n]).
pub fn head(s: &str, n: usize) -> String {
    s.chars().take(n).collect()
}

/// The last `n` characters of `s` (Python's s[-n:]).
pub fn tail(s: &str, n: usize) -> String {
    let count = s.chars().count();
    s.chars().skip(count.saturating_sub(n)).collect()
}

/// JSON as Python's json.dump(..., ensure_ascii=False, indent=N) writes it.
pub fn dumps_indent(v: &Value, indent: usize) -> String {
    let pad = " ".repeat(indent);
    let mut out = Vec::new();
    let fmt = serde_json::ser::PrettyFormatter::with_indent(pad.as_bytes());
    let mut ser = serde_json::Serializer::with_formatter(&mut out, fmt);
    serde::Serialize::serialize(v, &mut ser).unwrap();
    String::from_utf8(out).unwrap()
}

pub fn write_json(path: &str, v: &Value, indent: usize) {
    std::fs::write(path, dumps_indent(v, indent)).unwrap_or_else(|e| panic!("{}: {}", path, e));
}

fn printable(c: char) -> bool {
    let u = c as u32;
    !(c.is_control()
        || matches!(u, 0xA0 | 0x1680 | 0x2000..=0x200A | 0x202F | 0x205F | 0x3000 | 0x2028 | 0x2029)
        || matches!(u, 0xAD | 0x600..=0x605 | 0x61C | 0x6DD | 0x70F | 0x180E | 0x200B..=0x200F | 0x202A..=0x202E
                        | 0x2060..=0x2064 | 0x2066..=0x206F | 0xFEFF | 0xFFF9..=0xFFFB))
}

/// A string as Python's repr() writes it.
pub fn py_repr(s: &str) -> String {
    let q = if s.contains('\'') && !s.contains('"') { '"' } else { '\'' };
    let mut out = String::new();
    out.push(q);
    for c in s.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c == q => {
                out.push('\\');
                out.push(c);
            }
            c if !printable(c) => {
                let u = c as u32;
                out.push_str(&if u <= 0xff { format!("\\x{:02x}", u) } else if u <= 0xffff { format!("\\u{:04x}", u) } else { format!("\\U{:08x}", u) });
            }
            c => out.push(c),
        }
    }
    out.push(q);
    out
}

/// A JSON value as Python's repr() writes what json.loads gives for it (str, int, float, None,
/// True/False, lists, dicts).
pub fn py_repr_value(v: &Value) -> String {
    match v {
        Value::Null => "None".into(),
        Value::Bool(b) => (if *b { "True" } else { "False" }).into(),
        Value::Number(n) => {
            if n.is_f64() {
                let x = n.as_f64().unwrap();
                if x.fract() == 0.0 && x.abs() < 1e16 { format!("{:.1}", x) } else { format!("{}", x) }
            } else {
                n.to_string()
            }
        }
        Value::String(s) => py_repr(s),
        Value::Array(a) => format!("[{}]", a.iter().map(py_repr_value).collect::<Vec<_>>().join(", ")),
        Value::Object(o) => format!("{{{}}}", o.iter().map(|(k, x)| format!("{}: {}", py_repr(k), py_repr_value(x))).collect::<Vec<_>>().join(", ")),
    }
}

/// A float as Python's str() writes one rounded to a tenth (round(x, 1)).
pub fn tenth(x: f64) -> f64 {
    (x * 10.0).round() / 10.0
}

pub fn py_float(x: f64) -> String {
    py_repr_value(&json!(x))
}

/// The command line, as argparse would take it: positional arguments, and --name VALUE /
/// --name=VALUE options; `flags` are the options that take no value, `many` those that take
/// several (nargs="+").
pub struct Args {
    pub positional: Vec<String>,
    pub options: Vec<(String, Vec<String>)>,
}

impl Args {
    pub fn parse(usage: &str, known: &[&str], many: &[&str]) -> Args {
        let mut positional = Vec::new();
        let mut options: Vec<(String, Vec<String>)> = Vec::new();
        let mut it = std::env::args().skip(1).peekable();
        let fail = |why: String| -> ! {
            eprintln!("usage: {}\nerror: {}", usage, why);
            std::process::exit(2)
        };
        while let Some(a) = it.next() {
            if a == "-h" || a == "--help" {
                println!("usage: {}", usage);
                std::process::exit(0);
            }
            if let Some(rest) = a.strip_prefix("--") {
                let (name, inline) = match rest.split_once('=') {
                    Some((n, v)) => (n.to_string(), Some(v.to_string())),
                    None => (rest.to_string(), None),
                };
                let prefixed: Vec<&&str> = known.iter().filter(|k| k.starts_with(name.as_str())).collect();
                let full = if known.contains(&name.as_str()) {
                    name.clone()
                } else if prefixed.len() == 1 {
                    prefixed[0].to_string()
                } else {
                    fail(format!("unrecognized arguments: {}", a))
                };
                let mut values = Vec::new();
                if let Some(v) = inline {
                    values.push(v);
                } else if many.contains(&full.as_str()) {
                    while let Some(v) = it.peek() {
                        if v.starts_with("--") {
                            break;
                        }
                        values.push(it.next().unwrap());
                    }
                    if values.is_empty() {
                        fail(format!("argument --{}: expected at least one argument", full));
                    }
                } else {
                    match it.next() {
                        Some(v) => values.push(v),
                        None => fail(format!("argument --{}: expected one argument", full)),
                    }
                }
                options.retain(|(n, _)| *n != full);
                options.push((full, values));
            } else {
                positional.push(a);
            }
        }
        Args { positional, options }
    }

    pub fn get(&self, name: &str) -> Option<&str> {
        self.options.iter().find(|(n, _)| n == name).and_then(|(_, v)| v.first()).map(String::as_str)
    }

    pub fn all(&self, name: &str) -> Option<&[String]> {
        self.options.iter().find(|(n, _)| n == name).map(|(_, v)| v.as_slice())
    }

    pub fn fail(usage: &str, why: &str) -> ! {
        eprintln!("usage: {}\nerror: {}", usage, why);
        std::process::exit(2)
    }
}
