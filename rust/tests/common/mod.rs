//! What the tests share: the pw executable, called as a program, one request at a time.
//!
//! Nothing here judges or writes the record. Every verdict comes from the executable; these
//! helpers only ask it and read its answers:
//!
//!     pw kernel   one operation on a record (claim, sync, read, decline, sign_off, prove, verify,
//!                 withdraw, recheck, needs_lean, state), or on a text (reader, compute, locate, ...)
//!     pw lean     one operation of the Lean gate (check, check_many, typecheck, evaluate, render, judge)
//!     pw check    hold the declared facts against the files
//!     pw mcp      the readers' tools
//!
//! `Kernel` and `Gate` send the requests the tests always sent; `fake_claude` is the stand-in for
//! `claude -p` (rust/examples/fake_claude.rs), which the executable starts as PW_CLAUDE.
#![allow(dead_code)]

use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Mutex, MutexGuard, Once};

// ---- where things are -----------------------------------------------------------------------------

pub fn pw() -> &'static str {
    env!("CARGO_BIN_EXE_pw")
}

/// The repository this checkout is.
pub fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap().to_path_buf()
}

pub fn lean_dir() -> String {
    root().join("lean").display().to_string()
}

/// Lean's lake, as the tests find it: PW_LAKE, else `lake` on PATH.
pub fn lake() -> Option<PathBuf> {
    if let Some(l) = std::env::var_os("PW_LAKE").filter(|l| !l.is_empty()) {
        return Some(PathBuf::from(l));
    }
    let path = std::env::var_os("PATH")?;
    std::env::split_paths(&path).map(|d| d.join("lake")).find(|p| p.is_file())
}

/// For a test that needs Lean: true (and a note) where it is not installed.
pub fn no_lean(test: &str) -> bool {
    if lake().is_none() {
        println!("{}: skipped, Lean not installed (set PW_LAKE)", test);
        return true;
    }
    false
}

/// Tests that run Lean take turns: they share its build.
pub fn lean_turn() -> MutexGuard<'static, ()> {
    static TURN: Mutex<()> = Mutex::new(());
    TURN.lock().unwrap_or_else(|e| e.into_inner())
}

/// What a blind reader is told, as this checkout has it (pw/reader.txt), by its identity.
pub fn instructions() -> String {
    let text = std::fs::read_to_string(root().join("pw").join("reader.txt")).unwrap();
    sha_hex(text.as_bytes())[..10].to_string()
}

pub fn sha_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{:02x}", b)).collect()
}

// ---- a directory of one's own -----------------------------------------------------------------------

/// A test's own directory: `path()` is a directory whose parent is the test's too.
pub struct Tmp {
    base: PathBuf,
    dir: PathBuf,
}

impl Tmp {
    pub fn new() -> Tmp {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static N: AtomicUsize = AtomicUsize::new(0);
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let base = std::env::temp_dir().join(format!("pw-test-{}-{}-{}", std::process::id(), nanos, N.fetch_add(1, Ordering::SeqCst)));
        let dir = base.join("t");
        std::fs::create_dir_all(&dir).unwrap();
        Tmp { base, dir }
    }

    pub fn path(&self) -> &Path {
        &self.dir
    }

    pub fn s(&self) -> String {
        self.dir.display().to_string()
    }

    pub fn join(&self, name: &str) -> PathBuf {
        self.dir.join(name)
    }

    pub fn j(&self, name: &str) -> String {
        self.dir.join(name).display().to_string()
    }

    pub fn parent(&self) -> &Path {
        &self.base
    }

    pub fn write(&self, name: &str, text: &str) {
        write(&self.dir.join(name), text);
    }

    pub fn read(&self, name: &str) -> String {
        read(&self.dir.join(name))
    }

    pub fn exists(&self, name: &str) -> bool {
        self.dir.join(name).exists()
    }
}

impl Drop for Tmp {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.base);
    }
}

pub fn write(path: &Path, text: &str) {
    if let Some(d) = path.parent() {
        std::fs::create_dir_all(d).unwrap();
    }
    std::fs::write(path, text).unwrap_or_else(|e| panic!("{}: {}", path.display(), e));
}

pub fn read(path: &Path) -> String {
    std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {}", path.display(), e))
}

pub fn append(path: &Path, text: &str) {
    let mut fh = std::fs::OpenOptions::new().append(true).create(true).open(path).unwrap();
    fh.write_all(text.as_bytes()).unwrap();
}

/// A file's JSON lines.
pub fn lines_of(path: &Path) -> Vec<Value> {
    read(path).lines().filter(|l| !l.trim().is_empty()).map(|l| serde_json::from_str(l).unwrap()).collect()
}

// ---- running a program --------------------------------------------------------------------------------

pub struct Out {
    pub code: i32,
    pub stdout: String,
    pub stderr: String,
}

/// Run a program to its end: what it printed, and how it ended. stdin is the given text, or nothing.
pub fn output(cmd: &mut Command, input: Option<&str>) -> Out {
    cmd.stdin(if input.is_some() { Stdio::piped() } else { Stdio::null() }).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = cmd.spawn().unwrap_or_else(|e| panic!("{:?}: {}", cmd, e));
    let feed = input.map(|text| {
        let mut stdin = child.stdin.take().unwrap();
        let text = text.to_string();
        std::thread::spawn(move || { let _ = stdin.write_all(text.as_bytes()); })
    });
    let o = child.wait_with_output().unwrap();
    if let Some(f) = feed {
        let _ = f.join();
    }
    Out { code: o.status.code().unwrap_or(-1), stdout: String::from_utf8_lossy(&o.stdout).into_owned(), stderr: String::from_utf8_lossy(&o.stderr).into_owned() }
}

/// The environment a command gets, on top of this process's: a value, or None to leave the name out.
pub type Env = Vec<(String, Option<String>)>;

pub fn env(pairs: &[(&str, &str)]) -> Env {
    pairs.iter().map(|(k, v)| (k.to_string(), Some(v.to_string()))).collect()
}

pub fn apply(cmd: &mut Command, env: &Env) {
    for (k, v) in env {
        match v {
            Some(v) => { cmd.env(k, v); }
            None => { cmd.env_remove(k); }
        }
    }
}

/// `pw ARGS`, with an environment and stdin.
pub fn pw_run(args: &[&str], env: &Env, input: Option<&str>) -> Out {
    let mut cmd = Command::new(pw());
    cmd.args(args);
    apply(&mut cmd, env);
    output(&mut cmd, input)
}

pub fn pw_args(args: &[&str]) -> Out {
    pw_run(args, &vec![], None)
}

// ---- JSON as Python writes it --------------------------------------------------------------------------

/// `json.dumps(v)`: ", " and ": ", every character beyond ASCII escaped.
pub fn dumps(v: &Value) -> String {
    py_json(v, None, true)
}

/// `json.dumps(v, ensure_ascii=False)`.
pub fn dumps_raw(v: &Value) -> String {
    py_json(v, None, false)
}

/// `json.dumps(v, ensure_ascii=False, indent=n)`.
pub fn dumps_indent(v: &Value, n: usize) -> String {
    py_json(v, Some(n), false)
}

pub fn py_json(v: &Value, indent: Option<usize>, ascii: bool) -> String {
    let mut out = String::new();
    py_value(v, indent, ascii, 0, &mut out);
    out
}

fn py_value(v: &Value, indent: Option<usize>, ascii: bool, level: usize, out: &mut String) {
    match v {
        Value::Null => out.push_str("null"),
        Value::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Value::Number(n) => {
            if n.is_f64() { out.push_str(&py_float(n.as_f64().unwrap())) } else { out.push_str(&n.to_string()) }
        }
        Value::String(s) => py_str(s, ascii, out),
        Value::Array(items) => {
            if items.is_empty() {
                return out.push_str("[]");
            }
            out.push('[');
            for (i, x) in items.iter().enumerate() {
                sep(i, indent, level, out);
                py_value(x, indent, ascii, level + 1, out);
            }
            close(indent, level, out);
            out.push(']');
        }
        Value::Object(m) => {
            if m.is_empty() {
                return out.push_str("{}");
            }
            out.push('{');
            for (i, (k, x)) in m.iter().enumerate() {
                sep(i, indent, level, out);
                py_str(k, ascii, out);
                out.push_str(": ");
                py_value(x, indent, ascii, level + 1, out);
            }
            close(indent, level, out);
            out.push('}');
        }
    }
}

fn sep(i: usize, indent: Option<usize>, level: usize, out: &mut String) {
    match indent {
        None => if i > 0 { out.push_str(", ") },
        Some(n) => {
            if i > 0 {
                out.push(',');
            }
            out.push('\n');
            out.push_str(&" ".repeat(n * (level + 1)));
        }
    }
}

fn close(indent: Option<usize>, level: usize, out: &mut String) {
    if let Some(n) = indent {
        out.push('\n');
        out.push_str(&" ".repeat(n * level));
    }
}

fn py_str(s: &str, ascii: bool, out: &mut String) {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c if ascii && (c as u32) > 0x7e => {
                let mut buf = [0u16; 2];
                for u in c.encode_utf16(&mut buf) {
                    out.push_str(&format!("\\u{:04x}", u));
                }
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

/// A float as Python's repr writes it.
pub fn py_float(x: f64) -> String {
    if x == 0.0 {
        return if x.is_sign_negative() { "-0.0".into() } else { "0.0".into() };
    }
    let sci = format!("{:e}", x.abs());
    let (mant, exp) = sci.split_once('e').unwrap();
    let exp: i32 = exp.parse().unwrap();
    let digits: String = mant.chars().filter(|c| *c != '.').collect();
    let sign = if x < 0.0 { "-" } else { "" };
    let n = digits.len() as i32;
    if (-4..16).contains(&exp) {
        let point = exp + 1;
        if point <= 0 {
            format!("{}0.{}{}", sign, "0".repeat((-point) as usize), digits)
        } else if point >= n {
            format!("{}{}{}.0", sign, digits, "0".repeat((point - n) as usize))
        } else {
            format!("{}{}.{}", sign, &digits[..point as usize], &digits[point as usize..])
        }
    } else {
        let m = if digits.len() == 1 { digits.clone() } else { format!("{}.{}", &digits[..1], &digits[1..]) };
        format!("{}{}e{}{:02}", sign, m, if exp < 0 { '-' } else { '+' }, exp.abs())
    }
}

/// Merge `extra`'s keys over `base`'s.
pub fn with(base: &Value, extra: Value) -> Value {
    let mut m = base.as_object().cloned().unwrap_or_default();
    for (k, v) in extra.as_object().cloned().unwrap_or_default() {
        m.insert(k, v);
    }
    Value::Object(m)
}

/// The value with one key left out.
pub fn without(base: &Value, key: &str) -> Value {
    let mut m = base.as_object().cloned().unwrap_or_default();
    m.shift_remove(key);
    Value::Object(m)
}

pub fn strs(v: &Value) -> Vec<String> {
    v.as_array().unwrap_or_else(|| panic!("not a list: {}", v)).iter().map(|x| x.as_str().unwrap_or_else(|| panic!("not a string: {}", x)).to_string()).collect()
}

/// Whether Python would take the value as true.
pub fn truthy(v: &Value) -> bool {
    match v {
        Value::Null => false,
        Value::Bool(b) => *b,
        Value::Number(n) => n.as_f64() != Some(0.0),
        Value::String(s) => !s.is_empty(),
        Value::Array(a) => !a.is_empty(),
        Value::Object(m) => !m.is_empty(),
    }
}

/// `v.get(key)`: the value, or null where there is none.
pub fn getn(v: &Value, key: &str) -> Value {
    v.get(key).cloned().unwrap_or(Value::Null)
}

/// `os.path.abspath`: relative to the working directory, links left as they are.
pub fn abspath(p: &str) -> String {
    let p = Path::new(p);
    if p.is_absolute() { p.display().to_string() } else { std::env::current_dir().unwrap().join(p).display().to_string() }
}

pub fn st<'a>(v: &'a Value, key: &str) -> &'a str {
    v[key].as_str().unwrap_or_else(|| panic!("{} has no string {:?}", v, key))
}

// ---- what goes wrong -----------------------------------------------------------------------------------

/// An error the executable named: its kind (KernelError, GateError, ValueError) and what it said.
#[derive(Debug, Clone)]
pub struct PwErr {
    pub kind: String,
    pub msg: String,
}

pub type Res = Result<Value, PwErr>;

fn kernel_error(msg: String) -> PwErr {
    PwErr { kind: "KernelError".into(), msg }
}

/// The error, which has to be of this kind and say something matching `pattern` (a regex, searched).
pub fn err_of(r: Res, kinds: &[&str], pattern: &str) -> String {
    match r {
        Ok(v) => panic!("expected {:?} matching {:?}, got {}", kinds, pattern, v),
        Err(e) => {
            assert!(kinds.contains(&e.kind.as_str()), "expected {:?}, got {:?}", kinds, e);
            assert!(regex::Regex::new(pattern).unwrap().is_match(&e.msg), "{:?} does not match {:?}", e.msg, pattern);
            e.msg
        }
    }
}

/// A KernelError.
pub fn kerr(r: Res) -> String {
    err_of(r, &["KernelError"], "")
}

/// A KernelError that says something matching `pattern`.
pub fn kerr_m(r: Res, pattern: &str) -> String {
    err_of(r, &["KernelError"], pattern)
}

/// A GateError.
pub fn gerr(r: Res) -> String {
    err_of(r, &["GateError"], "")
}

/// Ask the executable one thing: `pw COMMAND` with a JSON request; its answer, or the error it names.
pub fn ask(command: &str, request: &Value, env: &Env) -> Res {
    let r = pw_run(&[command], env, Some(&request.to_string()));
    if r.code != 0 || r.stdout.trim().is_empty() {
        let e = r.stderr.trim();
        return Err(kernel_error(if e.is_empty() { format!("pw {} failed ({})", command, r.code) } else { e.strip_prefix("pw: ").unwrap_or(e).to_string() }));
    }
    let out: Value = serde_json::from_str(&r.stdout).unwrap_or_else(|e| panic!("pw {} said {:?}: {}", command, r.stdout, e));
    if let Some(e) = out.get("error") {
        let kind = match out.get("kind").and_then(Value::as_str) { Some(k @ ("GateError" | "ValueError")) => k, _ => "KernelError" };
        return Err(PwErr { kind: kind.into(), msg: e.as_str().unwrap_or("").to_string() });
    }
    Ok(out["ok"].clone())
}

/// `pw kernel` with an operation that involves no record.
pub fn text_op(op: &str, args: Value) -> Res {
    ask("kernel", &with(&json!({ "op": op }), args), &vec![])
}

// ---- ways of reading -----------------------------------------------------------------------------------

/// A way to read a place by a regular expression, built as a declaration would describe it.
#[derive(Clone, Default)]
pub struct Pat {
    find: Option<String>,
    find_all: Option<String>,
    kind: Option<String>,
    sort: bool,
    unique: bool,
    within: Option<Value>,
    rewrite: Option<Value>,
}

pub fn pat() -> Pat {
    Pat::default()
}

impl Pat {
    pub fn find(mut self, rx: &str) -> Pat { self.find = Some(rx.into()); self }
    pub fn find_all(mut self, rx: &str) -> Pat { self.find_all = Some(rx.into()); self }
    pub fn kind(mut self, k: &str) -> Pat { self.kind = Some(k.into()); self }
    pub fn sort(mut self) -> Pat { self.sort = true; self }
    pub fn unique(mut self) -> Pat { self.unique = true; self }
    pub fn within(mut self, w: Value) -> Pat { self.within = Some(w); self }
    pub fn rewrite(mut self, r: Value) -> Pat { self.rewrite = Some(r); self }

    /// The declaration: find, find_all, as, and sort, unique, within, rewrite where given.
    pub fn read(&self) -> Value {
        let mut m = Map::new();
        if let Some(f) = &self.find { m.insert("find".into(), json!(f)); }
        if let Some(f) = &self.find_all { m.insert("find_all".into(), json!(f)); }
        m.insert("as".into(), json!(self.kind.clone().unwrap_or_else(|| "string".into())));
        if self.sort { m.insert("sort".into(), json!(true)); }
        if self.unique { m.insert("unique".into(), json!(true)); }
        if let Some(w) = &self.within { m.insert("within".into(), w.clone()); }
        if let Some(r) = &self.rewrite { m.insert("rewrite".into(), r.clone()); }
        Value::Object(m)
    }

    /// In the form the record keeps; or why it is not a way of reading.
    pub fn try_build(&self) -> Res {
        reader(&self.read(), "(a pattern)")
    }

    pub fn build(&self) -> Value {
        self.try_build().unwrap()
    }
}

/// The way of reading a place that its declaration describes.
pub fn reader(read: &Value, at: &str) -> Res {
    text_op("reader", json!({ "read": read, "at": at }))
}

/// What a way of reading reads off a text, as a Lean term.
pub fn compute(rd: &Value, text: &str) -> Res {
    text_op("compute", json!({ "reader": rd, "text": text }))
}

/// What a declaration, as it is written, reads off a text.
pub fn read_off(read: Value, at: &str, text: &str) -> Res {
    compute(&reader(&read, at)?, text)
}

pub fn write_pattern(rd: &Value, text: &str, term: &str) -> Res {
    text_op("write_pattern", json!({ "reader": rd, "text": text, "term": term }))
}

/// The content a subject names; None if it is not there.
pub fn locate(subject: &str, cwd: &str) -> Option<String> {
    text_op("locate", json!({ "subject": subject, "cwd": cwd })).unwrap().as_str().map(String::from)
}

pub fn subject_id(subject: &str, cwd: &str) -> String {
    st(&json!({ "x": text_op("subject_id", json!({ "subject": subject, "cwd": cwd })).unwrap() }), "x").to_string()
}

/// The part of a long place a reader is shown; None to show it whole.
pub fn excerpt(rd: &Value, text: &str) -> Option<String> {
    text_op("excerpt", json!({ "reader": rd, "text": text, "least": 1500 })).unwrap().as_str().map(String::from)
}

/// What surrounds a place too small to tell what it belongs to; None otherwise.
pub fn context(subject: &str, cwd: &str) -> Option<String> {
    text_op("context", json!({ "subject": subject, "cwd": cwd, "small": 300, "lines": 8 })).unwrap().as_str().map(String::from)
}

/// The Clopper-Pearson bounds of k out of n, at 95%.
pub fn interval(k: u64, n: u64) -> (f64, f64) {
    let v = text_op("interval", json!({ "k": k, "n": n })).unwrap();
    (v[0].as_f64().unwrap(), v[1].as_f64().unwrap())
}

// ---- the record ----------------------------------------------------------------------------------------

/// A record, acted on through the executable. `actor` is who the lines this adds are by; `always`:
/// every comparison put to Lean (else only what has to be worked out); `instructions`: what the
/// readings it adds say the reader was told.
#[derive(Clone)]
pub struct Kernel {
    pub db: String,
    pub actor: String,
    pub lean_dir: Option<String>,
    pub always: bool,
    pub instructions: String,
    pub env: Env,
}

impl Kernel {
    pub fn new(db: &str) -> Kernel {
        let _ = std::fs::create_dir_all(Path::new(db).parent().unwrap());
        Kernel { db: db.into(), actor: std::env::var("PW_AGENT").unwrap_or_else(|_| "anon".into()), lean_dir: None, always: false,
                 instructions: instructions(), env: vec![] }
    }

    /// With the Lean gate of this checkout (lean/).
    pub fn gated(db: &str) -> Kernel {
        Kernel { lean_dir: Some(lean_dir()), ..Kernel::new(db) }
    }

    pub fn by(mut self, actor: &str) -> Kernel {
        self.actor = actor.into();
        self
    }

    pub fn always(mut self) -> Kernel {
        self.always = true;
        self
    }

    pub fn op(&self, op: &str, args: Value) -> Res {
        let mut req = json!({ "db": self.db, "actor": self.actor, "always": self.always });
        if let Some(l) = &self.lean_dir {
            req["lean_dir"] = json!(l);
        }
        req["op"] = json!(op);
        ask("kernel", &with(&req, args), &self.env)
    }

    pub fn state(&self) -> Res {
        self.op("state", json!({}))
    }

    /// The lines of the record.
    pub fn events(&self) -> Vec<Value> {
        if !Path::new(&self.db).exists() {
            return vec![];
        }
        lines_of(Path::new(&self.db))
    }

    /// Declare that the places all state the same fact; `extra`: gloss, instructions, defined.
    pub fn claim_with(&self, name: &str, typ: &str, places: Value, extra: Value) -> Res {
        let args = with(&json!({ "name": name, "type": typ, "places": places, "gloss": "", "instructions": [], "defined": null }), extra);
        self.op("claim", args)
    }

    pub fn claim(&self, name: &str, typ: &str, places: Value) -> Res {
        self.claim_with(name, typ, places, json!({}))
    }

    /// The fact's id, from a claim that has to succeed.
    pub fn h(&self, name: &str, typ: &str, places: Value) -> String {
        st(&self.claim(name, typ, places).unwrap(), "h").to_string()
    }

    /// Make the standing facts those declared in `path`; facts no longer declared are withdrawn.
    pub fn sync_facts(&self, path: &str) -> Res {
        self.op("sync", json!({ "path": abspath(path) }))
    }

    pub fn withdraw(&self, h: &str, justification: &str) -> Res {
        self.op("withdraw", json!({ "h": h, "justification": justification }))
    }

    pub fn needs_lean(&self) -> Res {
        self.op("needs_lean", json!({}))
    }

    /// How one place reads, for its content as it is now; without `obj` its reader computes it.
    pub fn read_full(&self, h: &str, place: &str, obj: Option<&str>, cwd: &str, quote: Option<&str>, blind: bool, model: Option<&str>) -> Res {
        self.op("read", json!({ "h": h, "place": place, "obj": obj, "cwd": cwd, "quote": quote, "blind": blind, "model": model,
                                "instructions": self.instructions }))
    }

    pub fn read_place(&self, h: &str, place: &str, obj: Option<&str>, cwd: &str, quote: Option<&str>) -> Res {
        self.read_full(h, place, obj, cwd, quote, false, None)
    }

    pub fn read_blind(&self, h: &str, place: &str, obj: &str, cwd: &str, quote: Option<&str>, model: &str) -> Res {
        self.read_full(h, place, Some(obj), cwd, quote, true, Some(model))
    }

    pub fn decline(&self, h: &str, place: &str, why: &str, cwd: &str, blind: bool, model: Option<&str>) -> Res {
        self.op("decline", json!({ "h": h, "place": place, "why": why, "cwd": cwd, "blind": blind, "model": model }))
    }

    pub fn sign_off(&self, m: &str, who: &str, confirmed: bool) -> Res {
        self.op("sign_off", json!({ "m": m, "who": who, "confirmed": confirmed }))
    }

    /// Hold every fact the record declares against the files in `cwd`.
    pub fn recheck(&self, cwd: &str) -> Res {
        self.op("recheck", json!({ "cwd": cwd }))
    }

    /// The decisions of a recheck that has to succeed.
    pub fn decisions(&self, cwd: &str) -> Vec<Value> {
        self.recheck(cwd).unwrap()["decisions"].as_array().unwrap().clone()
    }

    /// The decision on the first fact.
    pub fn first(&self, cwd: &str) -> Value {
        self.decisions(cwd)[0].clone()
    }

    /// The decisions by the fact's name.
    pub fn by_name(&self, cwd: &str) -> Map<String, Value> {
        self.decisions(cwd).into_iter().map(|d| (st(&d, "fact").to_string(), d)).collect()
    }

    pub fn prove(&self, relation: &str, f: &str, proof: &str) -> Res {
        self.op("prove", json!({ "relation": relation, "f": f, "proof": proof }))
    }

    pub fn verify(&self) -> Res {
        self.op("verify", json!({ "proofs": null }))
    }

    /// The id of the fact with this name.
    pub fn fact_named(&self, name: &str) -> String {
        let st = self.state().unwrap();
        st["facts"].as_object().unwrap().iter().find(|(_, f)| f["name"] == json!(name)).map(|(h, _)| h.clone()).unwrap()
    }

    /// The id of the first fact in the record.
    pub fn first_fact(&self) -> String {
        self.state().unwrap()["facts"].as_object().unwrap().keys().next().unwrap().clone()
    }
}

/// The record's place in a decision.
pub fn place_at(d: &Value, at: &str) -> Value {
    d["places"].as_array().unwrap().iter().find(|p| p["at"] == json!(at)).unwrap_or_else(|| panic!("no place {} in {}", at, d)).clone()
}

// ---- the Lean gate -------------------------------------------------------------------------------------

pub struct Gate {
    pub lean_dir: String,
    pub env: Env,
}

/// Propositions, as the items of a goal.
pub fn props(texts: &[&str]) -> Vec<(String, String)> {
    texts.iter().map(|t| ("Prop".to_string(), t.to_string())).collect()
}

impl Gate {
    pub fn new() -> Gate {
        Gate { lean_dir: lean_dir(), env: vec![] }
    }

    pub fn at(dir: &str) -> Gate {
        Gate { lean_dir: abspath(dir), env: vec![] }
    }

    fn ask(&self, op: &str, args: Value) -> Res {
        ask("lean", &with(&json!({ "lean_dir": self.lean_dir, "op": op }), args), &self.env)
    }

    pub fn check(&self, relation: &str, items: &[(String, String)], proof: &str) -> Value {
        self.ask("check", json!({ "relation": relation, "items": items_json(items), "proof": proof })).unwrap()
    }

    pub fn check_many(&self, jobs: &[(&str, Vec<(String, String)>, &str)]) -> Vec<Value> {
        let jobs: Vec<Value> = jobs.iter().map(|(r, items, p)| json!([r, items_json(items), p])).collect();
        self.ask("check_many", json!({ "jobs": jobs, "batch": 50 })).unwrap().as_array().unwrap().clone()
    }

    pub fn typecheck(&self, items: &[(String, String)]) -> Value {
        self.ask("typecheck", json!({ "items": items_json(items) })).unwrap()
    }

    pub fn evaluate(&self, typ: &str, term: &str) -> Value {
        self.ask("evaluate", json!({ "typ": typ, "term": term })).unwrap()
    }

    pub fn render(&self, relation: &str, items: &[(String, String)], proof: &str) -> Res {
        self.ask("render", json!({ "relation": relation, "items": items_json(items), "proof": proof }))
    }

    /// What Lean's output says about a proof, as the gate judges it.
    pub fn judge(returncode: i32, output: &str, gamma: &str) -> Value {
        ask("lean", &json!({ "op": "judge", "returncode": returncode, "output": output, "gamma": gamma }), &vec![]).unwrap()
    }
}

fn items_json(items: &[(String, String)]) -> Value {
    json!(items.iter().map(|(a, b)| json!([a, b])).collect::<Vec<_>>())
}

// ---- pw check ------------------------------------------------------------------------------------------

pub struct CheckOpts {
    pub unconfirmed: &'static str,
    pub verify: bool,
    pub keep: bool,
    pub lean: &'static str,
    pub env: Env,
}

impl Default for CheckOpts {
    fn default() -> Self {
        CheckOpts { unconfirmed: "fail", verify: false, keep: false, lean: "needed", env: vec![] }
    }
}

/// `pw check` on a repository with this checkout's Lean project: whether anything needs attention,
/// and what it printed; the error it names where the check could not be made (exit status 2).
pub fn check_run(repo: &str, record: &str, o: CheckOpts) -> Result<(bool, String), PwErr> {
    let ld = lean_dir();
    let mut args = vec!["check", "--repo", repo, "--db", record, "--lean-dir", &ld, "--unconfirmed", o.unconfirmed, "--lean", o.lean];
    if o.verify { args.push("--verify"); }
    if o.keep { args.push("--record"); }
    let r = pw_run(&args, &o.env, None);
    print!("{}", r.stdout);
    if r.code == 2 {
        let e = r.stderr.trim();
        return Err(kernel_error(e.strip_prefix("pw: ").unwrap_or(e).to_string()));
    }
    Ok((r.code == 1, r.stdout))
}

pub fn warn() -> CheckOpts {
    CheckOpts { unconfirmed: "warn", ..Default::default() }
}

// ---- the MCP server ------------------------------------------------------------------------------------

/// Start `pw mcp` with this environment, initialize, list the tools, make the calls: every reply, by id
/// (0: initialize, 1: tools/list, n + 2: the nth call).
pub fn mcp(env: &Env, calls: &[(&str, Value)]) -> Map<String, Value> {
    let mut msgs = vec![
        json!({ "jsonrpc": "2.0", "id": 0, "method": "initialize", "params": { "protocolVersion": "2025-06-18", "capabilities": {},
                                                                                "clientInfo": { "name": "test", "version": "0" } } }),
        json!({ "jsonrpc": "2.0", "method": "notifications/initialized" }),
        json!({ "jsonrpc": "2.0", "id": 1, "method": "tools/list" }),
    ];
    for (n, (name, a)) in calls.iter().enumerate() {
        msgs.push(json!({ "jsonrpc": "2.0", "id": n + 2, "method": "tools/call", "params": { "name": name, "arguments": a } }));
    }
    let input: String = msgs.iter().map(|m| format!("{}\n", m)).collect();
    let r = pw_run(&["mcp"], env, Some(&input));
    r.stdout.lines().map(|l| serde_json::from_str::<Value>(l).unwrap()).map(|m| (m["id"].to_string(), m)).collect()
}

/// What each call said back (its structuredContent).
pub fn said(replies: &Map<String, Value>, n: usize) -> Vec<Value> {
    (0..n).map(|i| replies[&(i + 2).to_string()]["result"]["structuredContent"].clone()).collect()
}

// ---- a stand-in for claude -----------------------------------------------------------------------------

/// The stand-in for `claude -p` (rust/examples/fake_claude.rs), built if it is not there.
pub fn fake_claude() -> String {
    static BUILD: Once = Once::new();
    let exe = Path::new(pw()).parent().unwrap().join("examples").join("fake_claude");
    BUILD.call_once(|| {
        if !exe.exists() {
            let r = output(Command::new(std::env::var("CARGO").unwrap_or_else(|_| "cargo".into()))
                .args(["build", "--release", "--examples"]).current_dir(env!("CARGO_MANIFEST_DIR")), None);
            assert!(r.code == 0, "cargo build --release --examples: {}", r.stderr);
        }
    });
    assert!(exe.exists(), "{} is not there", exe.display());
    exe.display().to_string()
}

/// The sessions a stand-in logged (in the order they started), and the log emptied.
pub fn sessions(log: &Path) -> Vec<Value> {
    if !log.exists() {
        return vec![];
    }
    let mut said = lines_of(log);
    said.sort_by_key(|s| s["started"].as_u64().unwrap_or(0));
    write(log, "");
    said
}

/// What a reader or editor session of the stand-in prints at its end, where a plan says nothing else (one turn, no cost).
pub fn plain_result() -> Value {
    json!({ "type": "result", "subtype": "success", "is_error": false, "num_turns": 1, "total_cost_usd": 0.0, "result": "done" })
}
