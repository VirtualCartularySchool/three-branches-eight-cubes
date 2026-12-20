# 三本の枝と八つの立方体　§8 の再現範囲と手順

**Three Branches and Eight Cubes · Reproduction guide for section 8 · v3**

本書は、v3 で加えた §8 の再現手順である。§1 から §7 までの手順は `Reproduction_v2.md` にある。日本語の説明に続いて英語の説明を置き、宣言の対応表、実行手順、照合値を末尾にまとめた。

式番号は PDF 版にだけ付いている。§8 の式番号は (10)–(17)。式 (12) は数値例、(13)–(17) は素因数と時刻の関係を示し、追加の説明は紙上で与えた。**式 (10)** は §8.1 の $L(q)$ と $R(q)$ の定義、**式 (11)** は定理8の個数の式である。番号は日本語版と英語版で同じである。

Lean ソース、`verify_supplement.py`、目録 `SHA256SUMS` は本書と同じ場所にある。

This guide covers §8, which was added in v3. The guide for §§1–7 is `Reproduction_v2.md`. The English guide follows the Japanese guide. The table of declarations, the commands and the expected values are shared at the end.

Equation numbers appear only in the PDF editions. Section 8 contains (10)–(17). Equation (12) gives an example. Equations (13)–(17) on prime factors and times are justified on paper. **Equation (10)** defines $L(q)$ and $R(q)$ in §8.1, and **equation (11)** is the count in Theorem 8. The numbers are the same in Japanese and English.

The Lean sources, `verify_supplement.py` and the manifest `SHA256SUMS` accompany this guide.

## 1　何を確認できるか

| 対象 | 確認方法 | 限界 |
|---|---|---|
| 補題5、補題6、定理7 | §§8.1–8.2 の紙上証明と、§3.1 の Lean の宣言。 | 有理数から実数への移行は補題5による。補題6の一般の符号全単射は紙上の構成。Lean では個数と通過条件を示す。 |
| 定理8、定理9、系10 | §8.3 の紙上証明と Lean の宣言。有限の範囲は下記のプログラムで再計算できる。 | Lean は退出立方体を数える。系10の途中の点には終点を除いて対応させる。 |
| 定理1の $T$ | `touchVertex_count` が、任意の正整数三辺について $T=6(g-1)$ を示す。 | $V$ の式はこのファイル群にない。§9 の定理11 の形式化（`general_dimension`）が $d=3$ で $V$ と $T$ を与える。 |
| 図1、図2との対応 | `ThreeBranchesSupplementBridge.lean` の宣言を、`Reproduction_v2.md` §3.1 の八通りと照合する。 | 平面の正六角形の図そのものは対象外で、$\delta$ の座標での対応を示す。 |
| §8.2 の「二枝と整数」 | 二つ組の正規形が零になるのは二成分が等しいときに限る、という部分は `nf2_eq_zero_iff` にある。 | 整数の加法との対応は紙上の説明である。 |

### 1.1　Lean ファイル

| ファイル | 内容 |
|---|---|
| `ThreeBranchesSupplement.lean` | 本体。`Std` だけを読み込む。定理 150 件 |
| `ThreeBranchesSupplementBridge.lean` | `ThreeBranches.lean` の宣言（八つの立方体、`normal`、`diff`）と本体を結ぶ。定理 10 件 |
| `ThreeBranchesSupplementCheck.lean` | 証明はしない。本体の定義を 519 箱で評価し、個数の表を出す |
| `AxiomAudit.lean` | 証明はしない。名前が `ThreeBranches.Supplement` で始まるすべての宣言について使われた公理を調べ、一行の要約を出す |
| `AXIOMS_section8.txt` | 本体と Bridge の末尾にある `#print axioms` の出力、37 行 |
| `lean_table.txt` | `ThreeBranchesSupplementCheck.lean` の出力、519 行 |

**定義**　入退と格子面に達する時刻を、分母を $\ell mn$ にそろえた整数で測る。整数の時刻 $t$ に、対角線は座標が $t/(mn)$、$t/(\ell n)$、$t/(\ell m)$ の点にある。最小頂点が $(i,j,k)$ の立方体について、入る時刻 `enter` は $i\,mn,\ j\,\ell n,\ k\,\ell m$ の最大、出る時刻 `leave` は $(i+1)mn,\ (j+1)\ell n,\ (k+1)\ell m$ の最小である。`Through` は入る時刻が出る時刻より小さいこと、`Touch` は両者が等しいことである。個数 `count3` は、箱の $\ell mn$ 個の立方体についての和である。

この定義が幾何の言い方と合うことも、Lean で示した。$\tau,N$ を自然数とし、$N>0$ として、時刻 $\tau/N$ の点が立方体の内部にあることを、分母を払った不等式で書く。`Through` は、そのような時刻があることと同値である（`through_iff_exists_inside`）。閉じた立方体についても同じである（`meets_iff_exists_on`）。`Touch` のとき、閉じた立方体に入る対角線上の点は、一つの時刻のものに限る（`touch_single_point`）。ここで $N$ は $\ell mn$ に固定しない。箱内の立方体に対しては補題5から $0\le\tau/N\le1$ が従う。

**証明の道筋**　Lean の証明は、紙上の証明を一行ずつ写したものではない。

- 定理8：円 $X$ を、対角線が中を通り、$x$ 軸の遠い側の面の時刻に出る立方体の集まりと定める（`CircleX`）。$Y$ と $Z$ も同じように定める。中を通る立方体は、三つの円の和集合である（`through_iff_circles`）。円の大きさは $\ell$、$m$、$n$ で、二つの円の重なりは二辺の最大公約数、三つの重なりは $\gcd(\ell,m,n)$ である。あとは包除原理による。
- 定理9：一点で触れる立方体を、その点に、どの軸の遠い側の面と、どの軸の近い側の面があるかで、六つの組に分ける。一点で触れる立方体は、どれも、ちょうど一つの組に入る（`touch_split`）。組ごとの個数は、二辺の最大公約数から 1 を引いた数である。第三軸の区間は遠・近の軸が $(x,y),(y,z),(z,x)$ なら下端開・上端閉、逆の順なら下端閉・上端開とする。
- 系10：立方体が入る円の数 `circles` は、その立方体から出る点を通る格子面の軸の数に等しい（`circles_eq_crossings`）。円にちょうど $c$ 個入る立方体は、最後の立方体を除いて、$2^c$ 個の立方体が集まる点から出る（`count_at_exit`）。その $2^c$ 個のうち、対角線が中を通るのは 2 個で（`count_through_at_exit`）、残りの $2^c-2$ 個はその点だけで触れる（`count_touch_at_exit`）。
- 系10 の表は、越える点の数で書いてある。`count_circles_three` は終点を含む $g$ 個の立方体を数える。途中の三枝の点はそのうち最後の一個を除いた $g-1$ 個である。両者は次のように結ばれる。格子面を越える時刻と $t=1$ のそれぞれについて、その時刻に出る「中を通る立方体」は、ちょうど一つである（`count_left_at`）。中を通る立方体が出る時刻は、どれもそのような時刻である（`exit_on_grid`）。最後の立方体は、三つの円すべてに入る（`last_cube_circles`）。

**記録**　記録によれば、Lean 4.35.0 を使い、空のフォルダに `ThreeBranches.lean` と上の四つの Lean ファイルだけを置いて実行した。警告をエラーとして扱う実行で、`ThreeBranches.lean`、本体、Bridge の三つとも終了コード 0 だった。`leanchecker` の通常と `--fresh` の再検査は、本体と Bridge のどちらも終了コード 0 だった。二つのファイルに `sorry` は無い。名前空間の宣言 440 件を調べ、使われた公理は `propext`、`Classical.choice`、`Quot.sound` だけだった。この件数は、Lean が自動で作る補助の宣言を含む。そのうち定理は 388 件、公理に依存しない宣言は 91 件である。外部の検査器は使っていない。

### 1.2　有限検算

付属の `verify_supplement.py` は、標準ライブラリだけを使い、整数と分数の厳密な計算で数える。外部通信はしない。Lean は実行しない。次の四つを行う。

- **A**　立方体を、入る時刻と出る時刻で分ける。越える点ごとに、補題6、定理7、定理8、定理9、系10 の主張と、定理1の $V$、$T$ を照合する。
- **B**　対角線に沿って進み、格子面を越える時刻で区切って、立方体を分け直す。入る時刻と出る時刻は使わない。A の分け方、および §8 の式と比べる。
- **C**　§8 の式を、`Reproduction_v2.md` の 13,840 箱について足し、同書 §3.2 の表の合計と比べる。
- **D**　`lean_table.txt` を、B と一行ずつ比べる。

A と B の範囲は、各辺 1–12 の 1,728 箱と、§3.2 の表にある追加 7 箱である。D の範囲は、各辺 1–8 の 512 箱と、同じ追加 7 箱である。有限検算は、一般の証明の代わりにはならない。D は、Lean の定義が、別の方法の数え上げと同じ個数を与えることの確認である。

## 2　What can be reproduced?

Sections 8.1 to 8.3 prove Lemma 5 to Corollary 10 on paper for all positive integer side lengths. The two Lean files give scaled counts and local criteria. The uniform bijection in Lemma 6 and the passage from rational witnesses to real times are supplied on paper. `touchVertex_count` shows $T=6(g-1)$ of Theorem 1 for all positive integer side lengths. The formula for $V$ is not in these files. The formalization of Theorem 11 in §9 (`general_dimension`) gives $V$ and $T$ for $d=3$. The link file relates the eight cubes of `ThreeBranches.lean` to the diagonal. Compare it with the eight rows in §3.1 of `Reproduction_v2.md`. Lean shows the correspondence in the coordinates of $\delta$, not the picture of the regular hexagon in the plane. Of the remark on two branches and the integers in §8.2, Lean has only `nf2_eq_zero_iff`, which says that the normal form of a pair is zero exactly when the two components are equal.

### 2.1　The Lean files

`ThreeBranchesSupplement.lean` is the main file. It imports only `Std` and has 150 theorems. `ThreeBranchesSupplementBridge.lean` links it with the declarations of `ThreeBranches.lean`, namely the eight cubes, `normal` and `diff`, and has 10 theorems. `ThreeBranchesSupplementCheck.lean` proves nothing. It evaluates the definitions of the main file on 519 boxes and prints a table of counts, which is `lean_table.txt`. `AxiomAudit.lean` proves nothing. It collects the axioms behind every declaration whose name begins with `ThreeBranches.Supplement` and prints one summary line. `AXIOMS_section8.txt` holds the 37 lines printed by the `#print axioms` commands at the end of the main file and of the link file.

**Definitions.** Entry, exit and grid times are measured by integers over the common denominator $\ell mn$. At the integer time $t$ the diagonal is at the point with coordinates $t/(mn)$, $t/(\ell n)$ and $t/(\ell m)$. For the cube with lower corner $(i,j,k)$, the entry time `enter` is the largest of $i\,mn,\ j\,\ell n,\ k\,\ell m$, and the exit time `leave` is the smallest of $(i+1)mn,\ (j+1)\ell n,\ (k+1)\ell m$. `Through` says that the entry time is smaller than the exit time, and `Touch` that the two are equal. The count `count3` is a sum over the $\ell mn$ unit cubes of the box.

Lean also shows that these definitions agree with the geometric wording. For natural numbers $\tau$ and $N$ with $N>0$, the statement that the point at time $\tau/N$ lies in the interior of the cube is written with the denominators cleared. `Through` holds exactly when such a time exists (`through_iff_exists_inside`). The same holds for the closed cube (`meets_iff_exists_on`). Under `Touch`, the points of the diagonal in the closed cube all belong to one time (`touch_single_point`). Here $N$ can differ from $\ell mn$. Lemma 5 gives $0\le\tau/N\le1$ for cubes in the box.

**Route of the proofs.** The Lean proofs are not a line-by-line copy of the written proofs.

- Theorem 8: the circle $X$ is defined as the set of cubes that the diagonal passes through and leaves at the time of their far face on the $x$-axis (`CircleX`). $Y$ and $Z$ are defined in the same way. The cubes passed through are the union of the three circles (`through_iff_circles`). The circles have $\ell$, $m$ and $n$ cubes, two circles share as many cubes as the greatest common divisor of the two sides, and all three share $\gcd(\ell,m,n)$ cubes. The rest is inclusion and exclusion.
- Theorem 9: the cubes touched at one point are sorted into six families, by the axis whose far face and the axis whose near face lie at that point. Every cube touched at one point lies in exactly one family (`touch_split`). Each family has the greatest common divisor of two sides, minus 1, cubes. For far and near axes $(x,y),(y,z),(z,x)$ use a left-open, right-closed interval on the third axis. Reverse pairs use the other half-open interval.
- Corollary 10: the number `circles` of circles containing a cube equals the number of axes whose grid plane passes through the point at which the cube is left (`circles_eq_crossings`). A cube in exactly $c$ circles, other than the last cube, is left at a point where $2^c$ cubes meet (`count_at_exit`). Of these $2^c$ cubes the diagonal passes through 2 (`count_through_at_exit`), and the other $2^c-2$ meet it at that point only (`count_touch_at_exit`).
- The table of Corollary 10 counts crossing points. `count_circles_three` counts $g$ traversed cubes, including the last. Dropping the endpoint gives $g-1$ intermediate three-axis crossings. The two are linked as follows. For each time at which the diagonal meets a grid plane, and for $t=1$, exactly one cube is passed through and left at that time (`count_left_at`). Every cube passed through is left at such a time (`exit_on_grid`). The last cube lies in all three circles (`last_cube_circles`).

**Record.** The record reports runs with Lean 4.35.0 in an empty folder that held only `ThreeBranches.lean` and the four Lean files above. With warnings treated as errors, `ThreeBranches.lean`, the main file and the link file all ended with exit status 0. The default and the `--fresh` replay by `leanchecker` ended with exit status 0 for the main file and for the link file. Neither file contains `sorry`. Among the 440 declarations of the namespace, the only axioms used are `propext`, `Classical.choice` and `Quot.sound`. This number includes the auxiliary declarations that Lean generates. Of these declarations 388 are theorems, and 91 depend on no axiom. No external checker was used.

### 2.2　Finite tests

`verify_supplement.py` uses only the standard library, with exact integers and fractions, and no network access. It does not run Lean. It has four parts.

- **A.** It sorts the cubes by their entry and exit times. At every crossing point it compares the claims of Lemma 6, Theorems 7, 8 and 9 and Corollary 10, as well as $V$ and $T$ of Theorem 1.
- **B.** It walks along the diagonal, cuts it at the times at which it meets a grid plane, and sorts the cubes again. Entry and exit times are not used. The result is compared with part A and with the formulas of §8.
- **C.** It sums the formulas of §8 over the 13,840 boxes of `Reproduction_v2.md` and compares the sums with the totals in the table of §3.2 there.
- **D.** It compares `lean_table.txt` with part B, line by line.

Parts A and B cover the 1,728 boxes with sides 1–12 and the seven extra boxes in the table of §3.2 below. Part D covers the 512 boxes with sides 1–8 and the same seven extra boxes. Finite tests do not replace the general proofs. Part D confirms that the definitions in Lean give the same counts as an enumeration made in another way.

## 3　共通の照合表 / Shared checks

### 3.1　主張と宣言 / Claims and declarations

名前空間 `ThreeBranches.Supplement` を省いた。「定理7と図1、図2」の行は `ThreeBranchesSupplementBridge.lean` の宣言、ほかの行は `ThreeBranchesSupplement.lean` の宣言である。  
The namespace `ThreeBranches.Supplement` is omitted. The row “Theorem 7 with Figures 1 and 2” lists declarations of `ThreeBranchesSupplementBridge.lean`, and all other rows list declarations of `ThreeBranchesSupplement.lean`.

| 主張 / Claim | 宣言 / Declarations |
|---|---|
| 補題5 / Lemma 5 | `through_iff_exists_inside`, `meets_iff_exists_on`, `touch_single_point`, `contains_iff_on` |
| 補題6 (i) / Lemma 6 (i) | `count_contains` |
| 補題6 (ii)、(iii)、定理7 / Lemma 6 (ii), (iii), Theorem 7 | `through_iff_not_mixed`, `touch_of_mixed`, `count_through_at`, `count_touch_at` |
| 定理7、枝 3 本 / Theorem 7, three branches | `vertex_through_iff`, `vertex_touch_iff` |
| 定理7、枝 2 本と 1 本 / Theorem 7, two branches and one branch | `edge_xy_through_iff`, `edge_yz_through_iff`, `edge_zx_through_iff`, `face_x_through`, `face_y_through`, `face_z_through` |
| 定理7と図1、図2 / Theorem 7 with Figures 1 and 2 | `through_iff_normal_zero`, `through_iff_region`, `through_iff_diff_zero`, `touch_iff_diff_ne_zero`, `diff_signature_table` |
| 定理8 / Theorem 8 | `through_count`, `through_count_formula`, `through_iff_circles` |
| 三つの円の大きさと重なり / Sizes and overlaps of the three circles | `count_circleX`, `count_circleY`, `count_circleZ`, `count_circleXY`, `count_circleYZ`, `count_circleZX`, `count_circleXYZ` |
| 定理9 / Theorem 9 | `touch_count`, `touchVertex_count`, `touchEdge_count`, `touch_split`, `touch_on_two_planes`, `touch_time_bounds` |
| 系10 / Corollary 10 | `circles_eq_crossings`, `count_circles_one`, `count_circles_two`, `count_circles_three`, `count_at_exit`, `count_through_at_exit`, `count_touch_at_exit`, `count_left_at`, `exit_on_grid`, `last_cube_circles` |
| §8.2 の「二枝と整数」の一部 / Part of the remark on two branches in §8.2 | `nf2_eq_zero_iff` |
| 具体例の一部 / Selected evaluations | `example_2_3_5`, `example_2_4_5`, `example_8_12_15`, `example_8_12_15_touch`, `example_2_2_2`, `example_1_2_2`, `example_2_2_4` |

### 3.2　実行手順と照合値 / Commands and expected values

展開先で実行する。Python 3.10 以降を最適化なしで使う。  
Run in the extracted folder with Python 3.10 or later and assertions enabled.

```sh
sha256sum -c SHA256SUMS
python3 -B verify_supplement.py
python3 -B verify_regions.py
```

| 各辺 1–12 の 1,728 箱の合計 / Totals over the 1,728 boxes with sides 1–12 | 個数 / Count |
|---|---:|
| 単位立方体 / Unit cubes | 474,552 |
| 越える点 / Crossing points | 23,808 |
| 　枝 1 本、2 本、3 本 / with one, two, three branches | 19,584、3,744、480 |
| 中を通る立方体 / Cubes passed through | 25,536 |
| 一点で触れる立方体 / Cubes touched at one point | 10,368 |
| 　頂点で、辺の途中で / at a vertex, inside an edge | 2,880、7,488 |

| 追加の箱 / Extra box | 単位立方体 / Unit cubes | 中を通る / Passed through | 一点で触れる / Touched | 頂点で / At a vertex | 辺の途中で / Inside an edge | 越える点、枝 1 / 2 / 3 本 / Points with 1 / 2 / 3 branches |
|---|---:|---:|---:|---:|---:|---:|
| $8\times 12\times 15$ | 1,440 | 28 | 10 | 0 | 10 | 22 / 5 / 0 |
| $6\times 10\times 15$ | 900 | 22 | 14 | 0 | 14 | 14 / 7 / 0 |
| $10\times 15\times 21$ | 3,150 | 38 | 12 | 0 | 12 | 31 / 6 / 0 |
| $12\times 18\times 24$ | 5,184 | 36 | 42 | 30 | 12 | 24 / 6 / 5 |
| $16\times 16\times 16$ | 4,096 | 16 | 90 | 90 | 0 | 0 / 0 / 15 |
| $20\times 30\times 12$ | 7,200 | 44 | 34 | 6 | 28 | 28 / 14 / 1 |
| $30\times 42\times 70$ | 88,200 | 114 | 54 | 6 | 48 | 88 / 24 / 1 |

| `Reproduction_v2.md` の 13,840 箱で §8 の式を足した値 / The formulas of §8 summed over the 13,840 boxes of `Reproduction_v2.md` | 個数 / Count |
|---|---:|
| 内部通過全数 / All interior crossings | 458,891 |
| 頂点だけで接触 / Vertex-only contact $T$ | 64,284 |
| 辺の途中だけで接触 / Isolated edge contacts | 84,456 |
| 閉立方体との交わり全数 / All closed intersections | 607,631 |

Lean 4.35.0 を選択する。最初に版を表示する。次の命令で Bridge が読む `ThreeBranches.olean` を作る。  
Select Lean 4.35.0. The first command reports the version. The second builds `ThreeBranches.olean` for the bridge module.

```sh
lean --version
lean -DwarningAsError=true -o ThreeBranches.olean ThreeBranches.lean > AXIOMS_INDEPENDENT.txt
lean -DwarningAsError=true -o ThreeBranchesSupplement.olean ThreeBranchesSupplement.lean > AXIOMS_section8_INDEPENDENT.txt
LEAN_PATH=. lean -DwarningAsError=true -o ThreeBranchesSupplementBridge.olean ThreeBranchesSupplementBridge.lean >> AXIOMS_section8_INDEPENDENT.txt
diff -u AXIOMS_section8.txt AXIOMS_section8_INDEPENDENT.txt
LEAN_PATH=. leanchecker --verbose ThreeBranchesSupplement
LEAN_PATH=. leanchecker --verbose ThreeBranchesSupplementBridge
LEAN_PATH=. leanchecker --fresh --verbose ThreeBranchesSupplement
LEAN_PATH=. leanchecker --fresh --verbose ThreeBranchesSupplementBridge
LEAN_PATH=. lean AxiomAudit.lean
LEAN_PATH=. lean ThreeBranchesSupplementCheck.lean > lean_table_INDEPENDENT.txt
diff -u lean_table.txt lean_table_INDEPENDENT.txt
```

`AXIOMS_section8.txt` は 37 行で、うち 3 行は公理に依存しないと述べ、残りは `propext`、`Classical.choice`、`Quot.sound` のいくつかを挙げる。`AxiomAudit.lean` は次の一行を出す。  
`AXIOMS_section8.txt` has 37 lines. 3 of them report no axiom, and the others name some of `propext`, `Classical.choice` and `Quot.sound`. `AxiomAudit.lean` prints the following line.

```text
declarations in ThreeBranches.Supplement: 440; theorems among them: 388; without any axiom: 91; axioms other than propext, Classical.choice, Quot.sound: []
```

## 4　追加の有限検算 / Additional finite checks

`verify_regions.py` は `verify.py` の数え上げを再利用し、同じ 13,840 箱を一箱ずつ検査する。素因数の出現から七つの積を計算し、格子面に達する正の時刻を最小公倍数の目盛で求め、式 (17) の七通りの共通部分を照合する。さらに教材の二例、著者の三例、中央の積が 2 となる一例、1,440 個の有理区間と、`lean_table.txt` 全 519 行の入力順・値を検査する。

`verify_regions.py` reuses the cube counts of `verify.py`. For each of the same 13,840 boxes it computes the seven products from prime occurrences and positive events on an lcm scale. It checks the seven intersections in (17), the two textbook pairs, the author's three examples, a centre of weight 2, all 1,440 rational intervals in the third box and all 519 inputs and values in `lean_table.txt` in order. These tests run no Lean code.
