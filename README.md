# 三本の枝と八つの立方体 / Three Branches and Eight Cubes

**v3　体対角線の頂点通過・内部通過と三枝の加法**
*Vertex hits, interior crossings and addition on three branches*

論文『三本の枝と八つの立方体』v3 の検証資料。論文は関連づけた論文の記録にあり、図はすべて論文の中にある。独立した外部学術査読は受けていない。

Verification materials for the paper *Three Branches and Eight Cubes*, v3. The papers are in the linked paper record, and all figures appear in the papers. There has been no independent external peer review.

## 要旨 / Abstract

三辺の長さが正整数の直方体を単位立方体に分ける。三辺の最大公約数を $g$、二辺ずつの最大公約数の和を $\sigma$ とする。体対角線が頂点を通る立方体は三辺が等しいとき $7g-6$ 個、それ以外で $8g-6$ 個である。内部を通る個数は三辺を $\ell,m,n$ として $\ell+m+n-\sigma+g$ で、一点だけで接するのは $2\sigma-6$ 個、うち頂点だけで接するのは $6(g-1)$ 個となる。$d$ 次元の箱では、全辺の最大公約数を $g$、全辺が等しいとき $\delta=1$、それ以外で $\delta=0$ として、頂点を通る立方体は $2+2^d(g-1)-\delta g$ 個、頂点だけで接するのは $(2^d-2)(g-1)$ 個である。格子面を越える各点で、枝の共通量を除く正規形が内部通過と一点接触を分ける。プレッカティブの加法の一例と三枝の結合的な加法を比較し、素因数の三円図から通過時刻の包除式を読む方法を示す。

Divide an integer-sided box into unit cubes. Let $g$ be the gcd of the lengths and $\sigma$ the sum of their pairwise gcds. The body diagonal hits a vertex of $7g-6$ cubes for equal lengths and $8g-6$ otherwise. For side lengths $\ell,m,n$, it traverses $\ell+m+n-\sigma+g$ cube interiors. It meets $2\sigma-6$ cubes at a single point, including $6(g-1)$ at a vertex alone. In a $d$-dimensional box, with $g$ the gcd of all lengths and $\delta$ equal to 1 for equal lengths and 0 otherwise, the diagonal hits a vertex of $2+2^d(g-1)-\delta g$ cubes and touches $(2^d-2)(g-1)$ cubes at a vertex alone. At each grid crossing, removing the common amount from the branches distinguishes passage from single-point contact. We compare a rule for pleccative addition with associative addition on three branches. A three-circle diagram of prime factors supplies the terms for inclusion–exclusion on exit times.

## 証明の範囲 / Scope of the proofs

| 箇所 / Location | 対応 / Evidence |
|:---|:---|
| 定理1 / Theorem 1 | $V$ の一般式と等辺補正は紙上で証明。$T$ は `touchVertex_count` でも扱う。定理11 は $d=3$ で $V$ と $T$ を与え、`general_dimension` で形式化されている。<br>The general count $V$, including the equal-side correction, is proved on paper. Lean also covers $T$. Theorem 11 gives $V$ and $T$ for $d=3$ and is formalized in `general_dimension`. |
| §§2, 4–6 | `ThreeBranches.lean` は八通りの局所対応、相殺と正規形を扱う。マトロイドと図の幾何は紙上。<br>The original module covers eight local choices, cancellation and normal forms. Matroids and the geometry of the drawings are treated on paper. |
| 補題5・6、定理7 / Lemmas 5–6 and Theorem 7 | `ThreeBranchesSupplement.lean` は入退、接触、個数と分岐条件を扱う。任意の軸集合での符号の全単射は紙上。`ThreeBranchesSupplementBridge.lean` は系4の差座標と局所定理を結ぶ。<br>The supplement treats entry, exit, contact, counts and local criteria. The uniform signature bijection is given on paper. The bridge relates the difference coordinates of Corollary 4 to local results. |
| 定理8・9、系10 / Theorems 8–9 and Corollary 10 | `through_count`、`touch_count`、`touchVertex_count`、`touchEdge_count` と各 `count_circles_*`。時刻の三重共通部分は終点を含む。<br>These declarations count cubes. The triple intersection of exit times includes the endpoint. See §§8.4–8.5. |
| §§8.3.1–8.3.2 | 出現を区別した素因数の積と通過時刻の関係は紙上で証明し、`verify_regions.py` で有限検算。<br>The proof relating products of indexed prime factors to exit times is on paper, with finite checks in `verify_regions.py`. |
| 定理11 / Theorem 11 | 紙上証明（§9.1）。`general_dimension` は Mathlib を用いる別の Lean プロジェクトで、主定理は `Boxes.Box.closed_diagonal_counts`。有限検算は `verify_dimensions.py`。<br>Proof on paper (§9.1). `general_dimension` is a separate Lean project using Mathlib, with main theorem `Boxes.Box.closed_diagonal_counts`. Finite checks in `verify_dimensions.py`. |
| 補題A（付録） / Lemma A (appendix) | 整数の三枝について紙上で証明。`three_readings` は Mathlib を用いる別の Lean プロジェクトで、任意の体の商で復元・一意性・残りの一本を扱う（主な定理は `increments_110`）。整数版と $\mathbb Q$ 上の階数は紙上だけ。<br>Proof on paper for integer branches. `three_readings` is a separate Lean project using Mathlib that treats the quotient over any field: recovery, uniqueness and the third reading (main theorem `increments_110`). The integer version and the rank over $\mathbb Q$ are on paper only. |

一般式の量化は任意の正整数三辺、定理11 では任意の次元と正整数の辺長。有限検算の範囲は §§7.1, 8.5, 9.3 に記す。Lean の型と幾何との対応は §§6, 8.4, 9.2 を、付録の Lean の定理と紙上の補題の対応は付録の表を参照。

The general formulas hold for every positive integer triple, and Theorem 11 for every dimension and all positive integer lengths. Sections 7.1, 8.5 and 9.3 describe the finite tests. Sections 6, 8.4 and 9.2 relate the Lean statements to the geometry, and a table in the appendix relates its Lean theorems to the lemma on paper.

## 再現 / Reproduction

Python 3.10 以降で最適化を無効にし、Lean 4.35.0 を用いる。展開した本ディレクトリで実行する。各手順の範囲と照合値は `Reproduction_v2.md` と `Reproduction_section8.md` にある。

Use Python 3.10 or later with assertions enabled and Lean 4.35.0. Run from this directory. See the two reproduction guides for expected results.

```sh
sha256sum -c SHA256SUMS
python3 -B verify.py
python3 -B verify_supplement.py
python3 -B verify_regions.py
python3 -B verify_dimensions.py
lean -DwarningAsError=true -o ThreeBranches.olean ThreeBranches.lean > AXIOMS_INDEPENDENT.txt
diff -u AXIOMS.txt AXIOMS_INDEPENDENT.txt
LEAN_PATH=. leanchecker --verbose ThreeBranches
LEAN_PATH=. leanchecker --fresh --verbose ThreeBranches
lean -DwarningAsError=true -o ThreeBranchesSupplement.olean ThreeBranchesSupplement.lean > AXIOMS_section8_INDEPENDENT.txt
LEAN_PATH=. lean -DwarningAsError=true -o ThreeBranchesSupplementBridge.olean ThreeBranchesSupplementBridge.lean >> AXIOMS_section8_INDEPENDENT.txt
diff -u AXIOMS_section8.txt AXIOMS_section8_INDEPENDENT.txt
LEAN_PATH=. leanchecker --verbose ThreeBranchesSupplement
LEAN_PATH=. leanchecker --verbose ThreeBranchesSupplementBridge
LEAN_PATH=. leanchecker --fresh --verbose ThreeBranchesSupplement
LEAN_PATH=. leanchecker --fresh --verbose ThreeBranchesSupplementBridge
LEAN_PATH=. lean AxiomAudit.lean | tee AXIOM_AUDIT_INDEPENDENT.txt
grep -qF 'axioms other than propext, Classical.choice, Quot.sound: []' AXIOM_AUDIT_INDEPENDENT.txt
LEAN_PATH=. lean ThreeBranchesSupplementCheck.lean > lean_table_INDEPENDENT.txt
diff -u lean_table.txt lean_table_INDEPENDENT.txt
```

`verify.py` は同じ階層の `SHA256SUMS` を読む。この目録は直下のファイルを対象とし、ワークフロー、`general_dimension` と `three_readings` は含まない。`lean_table.txt` は定理の一覧ではなく、定義の計算結果である。§9 の Lean プロジェクトは `general_dimension/README.md` の手順で別に再現する。依存のアーカイブと Mathlib のキャッシュを取得し、`general_dimension/SHA256SUMS.txt` を確かめる。付録の Lean プロジェクトも同じく `three_readings/README.md` の手順で別に再現する。ワークフローは Mathlib を用いない部分を検査する。

`verify.py` reads `SHA256SUMS` beside it. This manifest covers the files at this level, not the workflow, `general_dimension` or `three_readings`. `lean_table.txt` records evaluations, not theorems. The Lean project of §9 is reproduced separately, as described in `general_dimension/README.md`. It fetches the dependency archives and the Mathlib cache and checks `general_dimension/SHA256SUMS.txt`. The Lean project of the appendix is reproduced in the same way, as described in `three_readings/README.md`. The workflow checks the parts that do not use Mathlib.

## 作成と点検 / Contributions and review

著者が示した投影図と最大公約数の三円図をもとに図3・4bを再構成した。ChatGPT と Claude を原稿・証明・図版・Lean・Python の作成と点検に用いた。担当は論文の §8.6、§9.3 と付録に記す。著者名は研究内容と公開への責任を示す。作成の全工程を著者自身が行ったという表示ではない。

Figures 3 and 4b adapt the author's projections and gcd diagrams. ChatGPT and Claude were used to write and check the text, proofs, figures, Lean sources and Python checks. Sections 8.6 and 9.3 and the appendix of the paper describe the contributions. Authorship indicates responsibility for the research and its publication. It does not imply that the author personally wrote every part.

AI を著者、作成者には数えない。No AI system is credited as author or creator.

研究記録であり、継続保守や質問・訂正・追加証明の依頼への個別対応は行わない。

This research record is not maintained. Individual inquiries and requests for corrections or further proofs receive no personal response.

## ライセンス / License

リポジトリは Apache License 2.0（`LICENSE`）。論文（図を含む）のライセンスは論文の記録に示す。

The repository uses Apache License 2.0 (`LICENSE`). The license of the papers, including their figures, is stated in the paper record.
