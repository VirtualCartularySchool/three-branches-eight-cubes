# 任意の次元での頂点通過　Lean プロジェクト / Vertex hits in every dimension, Lean project

論文『三本の枝と八つの立方体』v3 の §9、定理11 の形式化である。Lean 4.35.0 と Mathlib を用いる。リポジトリ直下の Lean ファイル（Mathlib を用いない）とは独立している。

This folder formalizes Theorem 11 in §9 of *Three Branches and Eight Cubes*, v3. It uses Lean 4.35.0 and Mathlib and is independent of the Lean files at the top of the repository, which do not use Mathlib.

## 主定理 / Main theorem

`Diagonal.lean` の `Boxes.Box.closed_diagonal_counts`。正の次元 $d$ と正整数の辺長について、実ベクトル空間の閉線分 `segment ℝ 0 a` に自分の頂点を持つ閉単位立方体の族 $A$ と、線分との共通部分が自分の頂点一つだけである族 $B$ が有限であり、個数が次のとおりであることを述べる。

`Boxes.Box.closed_diagonal_counts` in `Diagonal.lean`. For a positive dimension $d$ and positive integer lengths, the family $A$ of closed unit cubes with a vertex on the closed segment `segment ℝ 0 a`, and the family $B$ of those meeting the segment in a single vertex, are finite, with the sizes below.

```lean
theorem closed_diagonal_counts (d : Nat) (hd : 0 < d) (a : Fin d → Nat)
    (ha : ∀ i, 0 < a i) :
    let D := segment ℝ (0 : Fin d → ℝ) (fun i => (a i : ℝ))
    let A := cube '' {c : Vec d | (∀ i, 0 < c i ∧ c i ≤ a i) ∧
      ∃ x ∈ D, vertex c x}
    let B := cube '' {c : Vec d | (∀ i, 0 < c i ∧ c i ≤ a i) ∧
      ∃ x, vertex c x ∧ D ∩ cube c = {x}}
    let g := gcdAll a
    let δ : Nat := if ∀ i j, a i = a j then 1 else 0
    A.Finite ∧ B.Finite ∧ A.ncard = 2 + 2^d * (g-1) - δ*g ∧
      B.ncard = (2^d-2)*(g-1)
```

定義は `RealCore.lean` と `Corners.lean` にある。`cube c` は各座標が $[c_i-1,c_i]$ に入る点の集合、`vertex c x` は各座標が $c_i$ か $c_i-1$ に等しいこと、`gcdAll a` は全辺の最大公約数である。立方体は上端 $c_i$ で番号を付ける。論文の最小頂点 $q$ とは $c_i=q_i+1$ で対応する。$d=3$ で定理1の $V$ と $T$ を与える。

The definitions are in `RealCore.lean` and `Corners.lean`. `cube c` is the set of points whose coordinates lie in $[c_i-1,c_i]$, `vertex c x` says that every coordinate equals $c_i$ or $c_i-1$, and `gcdAll a` is the gcd of all lengths. Cubes are labelled by their upper corners $c_i$, which correspond to the lower corners $q$ of the paper by $c_i=q_i+1$. For $d=3$ the theorem gives $V$ and $T$ of Theorem 1.

## ファイル / Files

| ファイル / File | 内容 / Content |
|:---|:---|
| `Rect.lean`, `Corners.lean`, `Singleton.lean`, `Words.lean`, `Books.lean`, `Count.lean`, `Examples.lean` | 有理数の時刻による組合せ模型。格子点の時刻、局所の選択、頂点だけの接触、重複の条件、重複のない列挙と個数。<br>Combinatorial model with rational times: lattice-point times, local choices, contact at a vertex alone, the condition for duplicates, and complete lists without repetition. |
| `RealImports.lean`, `RealCore.lean`, `RealBridge.lean`, `RealCount.lean`, `Special.lean` | 実座標の線分と閉立方体、交わる時刻の区間、有理時刻への移行、閉集合の族の個数、端点の立方体。<br>Real segment and closed cubes, the interval of meeting times, the passage to rational times, counts of the families of closed sets, the cubes at the endpoints. |
| `OAInput.lean` | 標準ライブラリだけで別に書かれた組合せ的な形式化。<br>A separately written combinatorial formalization using only the standard library. |
| `CrossCheck.lean`, `Diagonal.lean` | 立方体ごとの判定の照合（`comparison`）、別経路の個数（`via_oa172`）、自然数の引き算の確認（`additive_correction`）、主定理。<br>Cube-by-cube comparison (`comparison`), the counts by the second route (`via_oa172`), the check of natural subtraction (`additive_correction`) and the main theorem. |
| `Audit.lean` | 証明はしない。15 モジュールの全宣言（自動生成を含む）について公理の依存を調べ、独自の公理と許可外の依存がないことを確かめる。<br>Proves nothing. Audits the axioms behind every declaration of the 15 modules, generated ones included, and fails on any project axiom or other dependency. |
| `Statements.lean` | 証明はしない。定義と主な定理の型、その公理依存を表示する。<br>Proves nothing. Prints the definitions, the types of the main theorems and their axioms. |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `Dependencies.json` | Lean 4.35.0、Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 と推移的な依存 8 件を SHA-256 とともに固定する。<br>Pin Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679 and eight transitive dependencies with their SHA-256. |
| `setup.py`, `replay.py` | 依存の取得と検査、再現の全工程。<br>Fetching and checking the dependencies, and the whole replay. |
| `SHA256SUMS.txt` | このフォルダのファイルの目録。<br>Manifest of the files in this folder. |

## 再現 / Reproduction

Linux x86_64、Python 3.12 以降、curl、sha256sum と公式の Lean v4.35.0（release commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc）を用いる。このフォルダを新しく展開した場所で次を実行する。

Use Linux x86_64, Python 3.12 or later, curl, sha256sum and the official Lean v4.35.0 (release commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc). Run the following in a fresh copy of this folder.

```sh
python3 replay.py
```

`replay.py` は目録を確かめ、`setup.py` で依存のアーカイブ 9 件を取得して SHA-256 を照合し、Mathlib の公式キャッシュを取得する。続いて `lake build --wfail`、`Audit.lean`、`Statements.lean` を実行し、15 モジュールを一つずつ `leanchecker` で再検査する。各工程の開始・終了時刻、終了コードとログの SHA-256 は `logs/commands.tsv` に残る。`python3 replay.py --no-cache` は Mathlib をソースから構築し、`--archives DIR` は手元に置いたアーカイブを使う。

`replay.py` checks the manifest, fetches the nine dependency archives with `setup.py`, compares their SHA-256 and fetches the official Mathlib cache. It then runs `lake build --wfail`, `Audit.lean` and `Statements.lean`, and replays the 15 modules one by one with `leanchecker`. Start and end times, exit codes and the SHA-256 of each log are kept in `logs/commands.tsv`. `python3 replay.py --no-cache` builds Mathlib from source, and `--archives DIR` uses archives supplied locally.

記録された結果は次のとおりである。記録された実行は Mathlib の公式キャッシュを用いた。`--no-cache` と `--archives` の経路の完走は記録にない。記録の後、`CrossCheck.lean` の 5–6 行目と `Diagonal.lean` の 17 行目のコメントの文言を改めた。記録された実行はこの変更の前の固定版によるもので、公開するバイトでの実行は記録にない。

The recorded results are as follows. The recorded runs used the official Mathlib cache. No completed run of the `--no-cache` or `--archives` paths is recorded. After the recorded runs, the wording of the comments in lines 5–6 of `CrossCheck.lean` and line 17 of `Diagonal.lean` was changed. The recorded runs therefore used the earlier fixed version, and no run on the published bytes is recorded.

```text
Build completed successfully (1387 jobs).
PASS modules=15 declarations=416 theoremConstants=321 projectAxioms=0 forbidden=0 used=#[propext, Quot.sound, Classical.choice]
'Boxes.Box.closed_diagonal_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
Kernel replay passed for 15 project modules
```

数値による検算は一般の証明の前提には用いない。リポジトリ直下の `verify_dimensions.py` が、Lean を使わずに有限個の箱で式を照合する。ライセンスはリポジトリの `LICENSE` による。

Numerical checks are not used as premises of the general proof. The program `verify_dimensions.py` at the top of the repository checks the formulas on finitely many boxes without Lean. The license is given by `LICENSE` at the top of the repository.
