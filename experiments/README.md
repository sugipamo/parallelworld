# 実験の記録

| フォルダ | 何を試したか | 動かすには |
|----------|--------------|-----------|
| `dependency/` | 依存のある並列タスクで、共有の知識が役に立つか | 削除した層。スクリプトはコミット `e11f8fe` の `experiments/dependency/run.py` |
| `selfcheck/` | この仕組み自身の数学を、この仕組みで確かめる | 削除した層。`run.sh` はここにあるが、`e11f8fe` のコードが要る |
| `decisions/` | 過去の決定との矛盾を検出できるか | 削除した層。`e11f8fe` の `experiments/decisions/run.py` |
| `nl/` | 自然言語の決定を形式化させると何が起きるか | 削除した層。`e11f8fe` の `experiments/nl/run.py` |
| `artifacts/` | コードでないファイルを対象にできるか | 削除した層。`e11f8fe` の `experiments/artifacts/run.py` |
| `prose/` | 散文の箇所を読ませて安定するか | 削除した層。`e11f8fe` の `experiments/prose/run.py` |
| `facts/` | 事実と箇所の運用 | `e11f8fe` の `experiments/facts/run.py`（記録の形式はいまと同じ） |
| `calibration/` | 読み手の測定 | いまのコード：`pw calibrate` |
| `discovery/` | 宣言に漏れた箇所を探させる | Python のエージェント側が残る最後のコミット `aad0411` の `experiments/discovery/run.py` と `experiments/discovery/membership.py`（課金あり）。探す対象は `e11f8fe` 時点のリポジトリ（正解の箇所の多くが、削除したコードの中にあるため） |
| `external/` | 別のリポジトリで一連の流れを回す | いまのコード |
| `survey/` | さらに 2 つのリポジトリで、複数箇所に書かれている事柄の種類と、宣言できないものを数える | いまのコード |
| `history/` | 2 つのリポジトリの履歴を 1 コミットずつ再生し、使い続けると何が起きるかを数える | いまのコード：`cargo run --release --example history -- own`（`carried`・`late` も。miclow のクローンが要る。`--read` は課金あり）。集計は `--example history_summary`、突き合わせは `--example history_compare` |
| `patterns/` | 宣言済みのパターンに、値を変えない書き換えと値を変える編集を当て、読めなくなる・別の値を読む・見逃す頻度を測る | いまのコード：`cargo run --release --example patterns -- <リポジトリ>...` |
| `merge/` | 2 つのブランチが記録を足してからマージしたとき、判定が向きによらず同じで正しいか | いまのコード：`cargo run --release --example merge` |
| `scale/` | 事実の数と `pw check` の所要時間 | いまのコード：`cargo run --release --example scale` |
| `gate/` | 読み手の値として Lean に渡る文字列で、偽の一致を作れるか、チェックを止められるか | いまのコード：`cargo run --release --example gate` |
| `hard/` | 手で書いた読み違えやすい文面で、目隠しの読み手を測る | `aad0411` の `experiments/hard/run.py`（課金あり） |
| `onboarding/` | 知らない公開リポジトリ 2 つで、何もない状態から `pw start` を回し、引っかかったところを直す | 記録だけ（`RESULTS.md`。課金あり） |

いまのコードで動く `history`・`patterns`・`merge`・`scale`・`gate` は、Rust のプログラムにした（`rust/examples/<名前>.rs`）。`rust/` で `cargo run --release --example <名前> -- <引数>` と動かす。どれも実行ファイル（`rust/target/release/pw`、なければ先に作る。`PW_BIN` で替えられる）に 1 操作ずつ頼む。引数と出力は Python 版と同じ。消す前に、Python 版と同じ入力で回して突き合わせた（各 `RESULTS.md` の最後の節）。リポジトリのパスは `rust/` から見たものになる（このリポジトリは `..`）。

ほかの実験のスクリプトは、表に書いたコミットにだけある。中身は `git show コミット:パス` で見られる（例：`git show e11f8fe:experiments/dependency/run.py`）。動かすには、そのコミットを取り出す。`discovery` と `hard` は、Python のエージェント側（`pw.maintain`・`pw.discover`）が残る最後のコミット `aad0411` で動く。読み手を呼ぶ（課金あり）ので、読み込めることだけ確かめて、回し直してはいない。このリポジトリに Python のファイルは残っていない。

上の 7 つは、主張・接続・確率の区間・並列ワーカーの層の上で行った。その層は削除した（`docs/spec.md` §7）。`RESULTS.md` と `results/` は当時のまま残してある。スクリプトは削除前の最後のコミット `e11f8fe` にあり、動かすにはそのコミットのコードが要る。

`selfcheck/lean/` は mathlib を使う別の Lean プロジェクトで、その `lean-toolchain` は「Lean の版」という事実の箇所として宣言してある。
