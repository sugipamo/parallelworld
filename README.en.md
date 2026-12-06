# parallelworld

A project states the same thing in many places: a default in the code and in the README, a version in three files, the list of options in the source, the help text and the man page. parallelworld lets you declare such things, once, as **facts**, and keeps checking that every place still says the same value. It looks after what you declared and nothing else.

- A place is **read** either by a declared way of reading (a pattern, or the structure of a Python, Rust, TOML, JSON or YAML file, or a Markdown table), or by an AI reader shown that place alone and asked what it says (a *blind reader*).
- Whether the places agree is decided by comparing the values as written out. Where a value has to be worked out (a fact defined from other facts, such as a count), Lean decides the equation.
- Whether a reading may be relied on is decided by the project's own table of rules (`pw-rules.json`): for example, a computed place that a blind reader read the same way, or a reading a person confirmed. A blind reader counts only once it has been **measured** on passages with known answers.
- What a person laid down ("this value is 0.2.0") is written as an instruction, and the places are held against it; instructions that contradict each other are both set aside and handed back to a person.

The tool is one executable, `pw`, for Linux (published for x86_64; build it from source elsewhere on Linux). The design is in [docs/spec.md](docs/spec.md) and the change log in [CHANGES.md](CHANGES.md) (both in Japanese, as is [README.md](README.md)); the executable's own help is in English: `pw help`, `pw help facts`, `pw help COMMAND`.

## Install and start

```
curl -fsSL https://raw.githubusercontent.com/sugipamo/parallelworld/main/install.sh | sh   # the latest release, to ~/.local/bin/pw, checked against its SHA-256
cd the-repository-to-look-after
pw start
```

- To install a given version: `… | sh -s -- v0.19.29`. `PW_INSTALL_DIR` puts it elsewhere. Only the one file `pw` is installed; delete it to uninstall.
- `pw start` takes, in turn, each step not done yet: set up (`pw init`), have an agent propose facts (`pw discover --new`), measure the reader (`pw calibrate`), have the places read (`pw maintain`), check (`pw check`), and put to you, at a terminal, the readings only a person can settle (`pw confirm --ask`). Before each step that calls an agent (the `claude` CLI; it costs money) it says what it will do and how much one session may spend, and stops unless you answer yes or gave `--yes`. Run it again to go on from where it stopped. On the small repositories it was tried on, a first run cost $5 to $7, most of it measuring the reader and reading long documents.
- `pw start --second-model M` measures a second model too and has it read what rests on one reader, so that such a reading can stand without a person.

## Commands

```
pw check --repo .                  # hold the declared facts against the files as they are; exit 1 if anything needs attention. Writes nothing
pw check --repo . --verify         # and run the recorded proofs through Lean again (what CI runs)
pw init --repo . --hook            # a git pre-commit hook that runs pw check (a fact whose places disagree stops the commit)
pw maintain --repo .               # have a blind reader read the places not read as they are now (costs money); commit pw-log.jsonl with it
pw confirm --repo . --ask          # the readings a fact waits on a person for, each shown with its passage: y / n / skip / quit
pw calibrate --repo .              # measure a reader on planted changes and decoys with known answers (costs money)
pw discover --repo . --apply       # repair declared places that can no longer be read, look for undeclared places (costs money)
pw discover --repo . --new         # also propose facts not declared yet; without --apply it only shows, and --apply-last writes what it showed
pw propagate --repo .              # write what was laid down into the places that say otherwise (a diff; --apply writes it)
pw propagate --repo . --suppose 'Lean version=4.15.0'   # what would have to change if this were the value
pw help facts                      # how pw-facts.json is written
```

A declaration (`pw-facts.json`) looks like this:

```json
[{"name": "default port", "type": "Nat",
  "gloss": "the port the server listens on unless told otherwise",
  "places": ["README.md::Running",
             {"at": "src/config.py::PORT", "read": {"python": "value", "as": "nat"}}]}]
```

Lean 4 (the version in `lean/lean-toolchain`) is needed only when a fact is defined from others, or with `pw check --lean always`; `pw check --needs-lean` says yes or no. `ci/lean.sh` in a checkout fetches it.

## In CI

This repository is a GitHub Action. `pw init` writes the job; by hand it is one step:

```yaml
permissions:
  contents: read

jobs:
  facts:
    runs-on: ubuntu-24.04
    steps:
      - uses: actions/checkout@<commit>
        with:
          persist-credentials: false
      - uses: sugipamo/parallelworld@<a commit of this repository>
```

- It takes the published executable that the pinned commit's `rust/release.txt` names (held against its SHA-256; about a second), or builds it from that commit's source; fetches Lean only if a fact needs it; and runs `pw check --repo . --verify`. It calls no agent and caches nothing.
- **You pin one commit of this repository**, and everything else (the executable's checksum, Lean's version and checksum, the crates' checksums) follows from it. `pw init` with a published `pw` pins the commit that names that release.
- Inputs: `repo` (default `.`) and `args` (passed to `pw check`, default `--verify`; `--verify --unconfirmed warn` makes readings no rule lets stand a warning instead of a failure).
- CI only reads the record (`pw-log.jsonl`), so what it says is what you saw locally.

## What a repository keeps

`pw-facts.json` (the declaration), `pw-log.jsonl` (the record: readings, proofs, confirmations; append-only text, merged with `merge=union` in `.gitattributes`), `pw-calibration.json` (the readers' measurements) and, to decide otherwise than the default, `pw-rules.json`. None of this tool's code is copied into it.

## Building and testing

```
cargo build --release --manifest-path rust/Cargo.toml   # rust/target/release/pw
cargo test --release --manifest-path rust/Cargo.toml    # the tests drive the executable from outside; those that need Lean are skipped without it
```
