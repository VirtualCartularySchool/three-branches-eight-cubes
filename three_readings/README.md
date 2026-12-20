# 三差による状態の復元　Lean プロジェクト / Recovering a state from three differences, Lean project

論文『三本の枝と八つの立方体』v3 の付録、補題A の読み取りを、任意の体 $K$ 上で形式化する。Lean 4.35.0 と Mathlib を用いる。リポジトリ直下の Lean ファイルと `general_dimension` からは独立している。

This folder formalizes the readings of Lemma A in the appendix of *Three Branches and Eight Cubes*, v3, over an arbitrary field $K$. It uses Lean 4.35.0 and Mathlib and is independent of the Lean files at the top of the repository and of `general_dimension`.

## 定義と主な定理 / Definitions and main theorems

本体は `ThreeReadings.lean` の 1 モジュールで、名前空間は `ThreeReadings`。三つ組 `Axes K := K × K × K` に対し、`observe p`、`observe q`、`observe r` はそれぞれ $a-b$、$b-c$、$c-a$ を返す。`CommonShift x y` は、ある $t\in K$ で $y=x+t(1,1,1)$ となること。`State K` はこの関係による商で、`read i` は観測を商の上に降ろしたものである。

The single module `ThreeReadings.lean` uses the namespace `ThreeReadings`. For triples `Axes K := K × K × K`, the functions `observe p`, `observe q` and `observe r` return $a-b$, $b-c$ and $c-a$. `CommonShift x y` says that $y=x+t(1,1,1)$ for some $t\in K$. `State K` is the quotient by this relation, and `read i` is the reading on the quotient.

```lean
theorem increments_110 (K : Type*) [Field K] (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (∀ u : K, ∃ x : State K, read i x = u) ∧
    (∀ u v : K, ∃! x : State K, read i x = u ∧ read j x = v) ∧
    (∀ u v w : K, (∃ x : State K, read i x = u ∧ read j x = v ∧ read k x = w) ↔
      w = -(u + v))
```

| 補題A / Lemma A | Lean | 紙上と Lean の違い / Paper and Lean |
|:---|:---|:---|
| (1) | `three_iff` | Lean では $t\in K$。整数版は $K=\mathbb Q$ の場合から、$t$ が整数座標の差になることで紙上で得る。<br>In Lean $t\in K$. The integer version follows on paper from $K=\mathbb Q$, since $t$ is a difference of integer coordinates. |
| (2) 一本 / one reading | `one_insufficient` | どの値 $u\in K$ にも、その値を取る異なる状態が二つある。<br>Every value $u\in K$ is taken by two distinct states. |
| (2) 二本 / two readings | `two_determine`, `two_iff`, `pair_unique`, `reconstruct` | 任意の値の対に状態がちょうど一つある。代表は第3座標が零の三つ組。<br>Exactly one state for every pair of values, represented by a triple with third coordinate zero. |
| 残りの一本 / third reading | `third` | 相異なる三本を順に取ると、三本目は前の二本の和の負。<br>For three distinct labels taken in order, the third reading is the negative of the sum of the other two. |
| (3) | `increments_110` | 読みの値の集合は、一本で $K$、二本で $K^2$、三本で $K^2$ 上の一次関数のグラフ。その次元 $1,2,2$ を階数と読むのは紙上で、`finrank` は使わない。<br>The values of one, two and three readings form $K$, $K^2$ and the graph of a linear function on $K^2$. Reading their dimensions $1,2,2$ as ranks is done on paper; `finrank` is not used. |
| 線形性 / linearity | `observe_linear` | 各差は三つ組の一次式。<br>Each difference is linear in the triple. |

整数の三つ組と $\mathbb Q$ 上の階数は直接には形式化していない。どの標数でも 2 や 3 による除算は用いない。

Integer triples and the rank over $\mathbb Q$ are not formalized directly. No division by 2 or 3 is used, in any characteristic.

## ファイル / Files

| ファイル / File | 内容 / Content |
|:---|:---|
| `ThreeReadings.lean` | 定義と定理。<br>Definitions and theorems. |
| `Audit.lean` | 証明はしない。モジュールの全宣言（自動生成を含む）について公理の依存を調べ、独自の公理と `propext`、`Quot.sound` 以外への依存がないことを確かめる。<br>Proves nothing. Audits the axioms behind every declaration of the module, generated ones included, and fails on any project axiom or any dependency other than `propext` and `Quot.sound`. |
| `Statements.lean` | 証明はしない。定義と主な 9 定理の型、その公理依存を表示する。<br>Proves nothing. Prints the definitions, the types of the nine main theorems and their axioms. |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `Dependencies.json` | Lean 4.35.0、Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 と推移的な依存 8 件を SHA-256 とともに固定する。`general_dimension` と同じ版である。<br>Pin Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 and eight transitive dependencies with their SHA-256, the same versions as in `general_dimension`. |
| `setup.py`, `replay.py` | 依存の取得と検査、再現の全工程。<br>Fetching and checking the dependencies, and the whole replay. |
| `SHA256SUMS.txt` | このフォルダのファイルの目録。<br>Manifest of the files in this folder. |

## 再現 / Reproduction

Linux x86_64、Python 3.12 以降、curl、sha256sum と公式の Lean v4.35.0（release commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc）を用いる。このフォルダを新しく展開した場所で次を実行する。

Use Linux x86_64, Python 3.12 or later, curl, sha256sum and the official Lean v4.35.0 (release commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc). Run the following in a fresh copy of this folder.

```sh
python3 replay.py
```

`replay.py` は目録を確かめ、`setup.py` で依存のアーカイブ 9 件を取得して SHA-256 を照合し、Mathlib の公式キャッシュを取得する。続いて `lake build --wfail`、`Audit.lean`、`Statements.lean` を実行し、モジュールを `leanchecker` で再検査して、最後に目録をもう一度確かめる。各工程の開始時刻、終了コードとログの SHA-256 は `logs/commands.tsv` に残る。`--no-cache` は依存をソースから構築し、`--archives DIR` は手元に置いたアーカイブを使う。`--source` は元の ZIP とのバイト比較のための引数で、このリポジトリでは使わない。`replay.py` の説明文にある `README_JA.md` は、このファイルに当たる。

`replay.py` checks the manifest, fetches the nine dependency archives with `setup.py`, compares their SHA-256 and fetches the official Mathlib cache. It then runs `lake build --wfail`, `Audit.lean` and `Statements.lean`, replays the module with `leanchecker` and checks the manifest again. Start times, exit codes and the SHA-256 of each log are kept in `logs/commands.tsv`. `--no-cache` builds the dependencies from source, and `--archives DIR` uses archives supplied locally. The option `--source` compares the files byte by byte with an original ZIP and is not used in this repository. The `README_JA.md` named in the docstring of `replay.py` is this file.

記録された結果は次のとおりである。記録された実行は Mathlib の公式キャッシュを用いた。`--no-cache` と `--archives` の経路の完走は記録にない。このフォルダの Lean ソース、設定とスクリプトは記録された実行の固定版とバイト単位で同じで、この説明と目録だけが新しい。配布するバイトそのものでの実行は記録にない。同じ固定版を別の環境で再実行し、同じ結果を得たとの報告もある。

The recorded results are as follows. The recorded run used the official Mathlib cache. No completed run of the `--no-cache` or `--archives` paths is recorded. The Lean sources, configuration and scripts in this folder are byte-identical to the fixed version of the recorded run; only this description and the manifest are new. No run on the distributed bytes themselves is recorded. A rerun of the same fixed version in a separate environment was reported with the same results.

```text
Build completed successfully (657 jobs).
PASS modules=1 declarations=64 theoremConstants=36 projectAxioms=0 forbidden=0 used=#[propext, Quot.sound]
'ThreeReadings.increments_110' depends on axioms: [propext, Quot.sound]
replaying ThreeReadings
```

紙上の証明と立方体の個数公式は、このプロジェクトの前提ではない。ライセンスはリポジトリの `LICENSE` による。

Neither the proof on paper nor the cube-counting formulas are premises of this project. The license is given by `LICENSE` at the top of the repository.
