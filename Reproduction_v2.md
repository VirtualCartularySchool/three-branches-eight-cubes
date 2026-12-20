# 三本の枝と八つの立方体　再現範囲と手順

**Three Branches and Eight Cubes · Reproduction guide · v2**

以下で「本版」と呼ぶのは v2 時点の局所検証である。§8 の追加で $T$ と系4の差座標を扱う範囲が広がった。

The checks attributed below to “this edition” refer to v2. Section 8 adds results about $T$ and the difference coordinates of Corollary 4.

本書は §1 から §7 までの再現手順である。v3 で加えた §8 の手順は `Reproduction_section8.md` にある。

§1 から §7 までの日英本文は各7頁。PDF 版では、その前に日英共通の表紙1頁が付き、後ろに §8 の頁が続く。両言語の節と式番号は共通である。日本語の説明に続いて英語の説明を置き、実行例と照合値を末尾にまとめた。

式番号は PDF 版にだけ付いている。本書の**式 (3)** は PDF 版の本文2頁、§2 の証明にある $q=P-\varepsilon,\ \varepsilon=P-q\in\{0,1\}^3$ を指す。**式 (7)** は PDF 版の本文4頁、§4.1 にある $u,v,w$ の定義を指す。番号は日本語版と英語版で同じである。

Lean ソース、`verify.py`、目録 `SHA256SUMS` は本書と同じ場所にある。論文は論文の記録にあり、図はすべて論文の中にある。

This guide covers §§1–7. The guide for §8, which was added in v3, is `Reproduction_section8.md`.

Sections 1 to 7 take seven pages in both papers, with matching sections and numbered displays. In the PDF editions a shared bilingual cover page comes first and the pages of §8 follow. The English guide follows the Japanese guide. Commands and expected values are shared at the end.

Equation numbers appear only in the PDF editions. In this guide, **equation (3)** is $q=P-\varepsilon,\ \varepsilon=P-q\in\{0,1\}^3$ in the proof in §2, on page 2 of the text in the PDF edition. **Equation (7)** is the definition of $u,v,w$ in §4.1, on page 4 of the text in the PDF edition. The numbers are the same in Japanese and English.

The Lean source, `verify.py` and the manifest `SHA256SUMS` accompany this guide. The papers are in the paper record, and all figures appear in the papers.

## 1　何を確認できるか

| 対象 | 確認方法 | 限界 |
|---|---|---|
| 定理1 | §§2–3 の紙上証明。下記のプログラムで有限の範囲を再計算できる。 | 任意の正整数三辺への拡張はベズーの等式と重複の証明による。 |
| 補題1・図1 | §2 の対応表、PDF 版の式 (3)、§6.1 の Lean 宣言を突き合わせる。 | Lean が扱うのは整数格子上の候補。箱の端の除外と円の描画は別に調べる。 |
| 命題2 | 両側単位元、二つの相殺、$a\ne c$ のもとでの非結合性を §4.2 と Lean で確認できる。 | 四記号をすべて相異なるとする有限検算は一つの特殊例である。 |
| 命題3 | 整数三つ組の正規化、差の保存、一意性、結合性を §5.1 と Lean で追える。 | 正規形 $H$ における群同型は紙上の帰結である。 |
| マトロイド・系4・図2 | §§4–5 の定義と PDF 版の式 (7) を使い、下の八通りを照合する。 | これらの説明と外部実装の挙動は、付属 Lean ファイルの対象外である。 |

### 1.1　有限検算

付属の `verify.py` は本版用の独立した再計算コードである。入力はコードに定めた正整数三辺で、軸の順序を区別する。外部通信や追加パッケージを使わない。三つの方法で求めた集合や個数を、該当する範囲で照合する。追加例は `EXTRA_SCAN` と `EXTRA_SWEEP` にすべて列挙した。

- **区間法**　各辺 1–9 の 729 箱で延べ 91,125 立方体を調べる。時刻区間を有理数で交差させる。非空のとき、共通部分の少なくとも一方の端点が三軸すべてで端点であることと頂点通過は同値である。頂点だけの接触では、さらに両端が一致する。共線判定との直接比較はこの 729 箱に限る。
- **共線判定**　各辺 1–15 の全箱と追加 8 箱、計 3,383 箱。整数の積と余りで格子点を抽出し、閉立方体の頂点を調べる。格子面通過時刻の間の中点で内部通過を判定する。付属コードでは、閉区間の交わりが空の立方体を先に除く。
- **時刻走査**　各辺 1–24 の全箱と追加 9 箱、計 13,833 箱。三辺の積を時間の目盛に用い、格子面通過時刻で接する全立方体と、時刻間の内部通過を列挙する。各辺 1–9 でのみ、恒等変換を除く七つの座標反転も照合する。

共線判定と時刻走査の共通範囲は、各辺 1–15 の全箱と一辺 16 の立方体を合わせた 3,376 箱である。両者が与える頂点通過・内部通過・閉立方体との交わりの三集合を直接比較する。和集合の 13,840 箱では、数え上げの後に最大公約数を使って定理1の二式と照合する。$V-T$ は頂点も通る立方体のうち内部に入るものに限る。内部通過の全数とは区別する。

相異なる四記号 $e,a,b,c$ では単位元と相殺で演算表の9欄を固定し、残る7欄の全 $4^7$ 通りを検査する。片側単位元の二例では、それぞれ六元集合上の全 $6^3$ 通りを比較する。正規化した和では、各成分の整数範囲を $[-1,2]$、$[0,3]$、$[-2,2]$ とした三つの試験を別に行う。範囲に重なりがあるので件数を合算しない。

### 1.2　形式検証と図の範囲

`ThreeBranches.lean` は `Std` を読み込む。既存の実行記録では Lean 4.35.0 での起動、警告をエラーとして扱うコンパイル、`leanchecker` の通常・`--fresh` 再検査に成功した。ソース自体にも警告設定がある。補助的な型表示では未対応の設定で一度失敗し、設定修正後に成功した。`lean4lean` ではオブジェクトの直接読込みがヘッダー非互換で失敗し、書き出し経由の読込みに成功した。別の外部検査器では初回の公理表示にエラーがあり、表示設定の調整後に成功した。共通の書き出しを使う検査は、その書き出し処理を共有する。

本版では有限検算を再実行し、Lean の宣言型と既存の検査結果を照合した。Lean 本体、カーネル、外部検査器の新規実行は行っていない。末尾の Lean コマンドで、固定ソースの型検査と標準カーネルによる再検査を行える。ソース内の `#print axioms` は16件に限る。本文の明示27定理の公理依存集計は、補助検査を含む既存記録に基づく。外部検査器の経路や補助検査一式を同じコマンドで再現することはできない。

図1の左は原図の画像、右は二層の図、図2は平面の図である。原図の画像検査は左側に限る。本版では原図の画像と、日英の PDF に埋め込んだその画像の復号後の全画素を比較し、二層図の符号、平面図の方向、両言語の表を別に照合した。これらの画像検査は `verify.py` の実行には含まれない。

## 2　What can be reproduced?

The paper proves Theorem 1 for arbitrary positive integer lengths in §§2–3. The Python program checks finite instances. The Lean file checks the local correspondence in §6.1 and the algebraic declarations in §6.2. Box clipping, graphical rendering, the general counts, matroids and Corollary 4 are outside those declarations. The group isomorphism on the normal forms follows on paper. The branch example uses a documented rule. No complete software implementation of the arithmetic is certified here.

For Lemma 1 and Figure 1, compare the table in §2, equation (3) of the PDF edition and the Lean declarations in §6.1. For the matroids, Corollary 4 and Figure 2, use the definitions in §§4–5 and equation (7) of the PDF edition with the eight rows in §3.1 below.

### 2.1　Finite tests

`verify.py` is a self-contained implementation for this edition. It uses ordered triples of positive integers and no network access. The two lists `EXTRA_SCAN` and `EXTRA_SWEEP` give the additional cases.

- **Intervals.** Exact rational time intervals cover 729 boxes with sides 1–9, comprising 91,125 unit cubes. For a nonempty intersection, a vertex is hit if and only if one endpoint of the intersection is an endpoint in every coordinate. Vertex-only contact additionally requires the endpoints to coincide. Direct comparison with the collinearity procedure covers these 729 boxes.
- **Collinearity.** The 3,383 boxes comprise all triples with sides 1–15 and eight extras. Integer products and remainders locate lattice points. The program skips cells with empty time intersection, checks the remaining corners and samples midpoints between grid events for interior crossings.
- **Sweep.** The 13,833 boxes comprise all triples with sides 1–24 and nine extras. The product of the lengths supplies an integer time scale. Every event contributes the incident closed cubes. Midpoints capture interior crossings. The seven additional coordinate reflections are checked only for sides 1–9.

The scan and sweep share 3,376 boxes, all triples with sides 1–15 plus the cube of side 16. On this overlap the program compares the sets of vertex hits, interior crossings and closed intersections. It computes the five counts below. On all 13,840 distinct boxes it uses the gcd after enumeration to check the two formulas of Theorem 1. The difference $V-T$ counts interior crossings only among cubes with a vertex hit.

The four-symbol test fixes distinct $e,a,b,c$, which is stronger than the distinctness hypothesis $a\ne c$ in Proposition 2. The identity and two prescribed products fix nine entries. The test covers all $4^7$ completions. Each one-sided example uses all $6^3$ ordered triples. For the normalized sum the three coordinate ranges are $[-1,2]$, $[0,3]$ and $[-2,2]$ in the integers. These test domains overlap.

### 2.2　Formal checks and figures

`ThreeBranches.lean` imports `Std`. Prior runs under Lean 4.35.0 succeeded in ordinary execution, compilation with warnings treated as errors and ordinary and `--fresh` replay by `leanchecker`. The source itself enables the warning setting. An auxiliary type listing failed on an unsupported option and succeeded after correction. In `lean4lean` direct object loading failed because of an incompatible header. Importing the export succeeded. A separate checker initially reported an axiom-printing error and succeeded with adjusted display settings. Several checks share the same export.

For this edition, finite tests were rerun and declarations were checked against the existing records. There was no fresh Lean, kernel or external checker run. The optional commands below check the supplied file and replay it with the standard kernel. Only 16 declarations have an explicit `#print axioms` command. The aggregate for 27 explicit theorems in §7 includes previous auxiliary checks. The commands do not reproduce those auxiliary analyses or the external checker runs.

The original image checks concerned only the left panel of Figure 1, the original raster image. The right panel shows the two layers, and Figure 2 the planar directions. The decoded pixels embedded in both papers were compared with the original image. The layer codes and planar directions were checked separately against the tables. The Python program does not perform these graphical checks.

## 3　共通の照合表 / Shared checks

### 3.1　図の読み方 / Reading the figures

$P$ は体対角線上の内部格子点。図1では各段を左から右に読む。各ビットは $X,Y,Z$ の順である。  
Fix one interior lattice point $P$ on the diagonal. Read each row of the layers from left to right. The bits are ordered $X,Y,Z$.

| 符号 / Bits | Lean | $q-P$ | 図1右 / Layer and position | 図2 / Image |
|---|---|---|---|---|
| `000` | `outside` | $(0,0,0)$ | 上・右奥 / upper back right | $0$ |
| `100` | `xOnly` | $(-1,0,0)$ | 上・左奥 / upper back left | $u$ |
| `010` | `yOnly` | $(0,-1,0)$ | 上・右手前 / upper front right | $v$ |
| `110` | `xyOnly` | $(-1,-1,0)$ | 上・左手前 / upper front left | $-w$ |
| `001` | `zOnly` | $(0,0,-1)$ | 下・右奥 / lower back right | $w$ |
| `101` | `xzOnly` | $(-1,0,-1)$ | 下・左奥 / lower back left | $-v$ |
| `011` | `yzOnly` | $(0,-1,-1)$ | 下・右手前 / lower front right | $-u$ |
| `111` | `xyz` | $(-1,-1,-1)$ | 下・左手前 / lower front left | $0$ |

### 3.2　実行手順 / Commands

展開先で、Python 3.10 以降を最適化なしで使用する。標準ライブラリのみで動く。最初の行は `sha256sum` がある環境で任意に実行できる。Python も同じ目録を確認する。  
Run in the extracted folder with Python 3.10 or later and assertions enabled. The first command is optional. The second checks the same manifest and performs the finite tests using only the standard library.

```sh
sha256sum -c SHA256SUMS
python3 -B verify.py
```

| 13,840 箱の列合計 / Totals over 13,840 boxes | 個数 / Count |
|---|---:|
| 頂点通過 / Vertex hit $V$ | 107,798 |
| 頂点だけで接触 / Vertex-only contact $T$ | 64,284 |
| 内部通過全数 / All interior crossings | 458,891 |
| 閉立方体との交わり全数 / All closed intersections | 607,631 |
| 辺の途中だけで接触 / Isolated edge contacts | 84,456 |

検算の追加照合値は、演算表 16,384 通り、片側の例が各 216 組、正規化した和が順に 262,144、262,144、1,953,125 組である。  
The other checks cover 16,384 operation tables, 216 triples per one-sided example and 262,144, 262,144 and 1,953,125 triples for the three normalization domains.

Lean の再検査には、別の空のディレクトリへ `ThreeBranches.lean` だけをコピーし、Lean 4.35.0 を選択して実行する。  
For optional replay, use a clean directory with only a copy of `ThreeBranches.lean`. The following commands assume a POSIX shell and Lean 4.35.0.

```sh
lean --version
lean -DwarningAsError=true -o ThreeBranches.olean ThreeBranches.lean
LEAN_PATH=. leanchecker --verbose ThreeBranches
LEAN_PATH=. leanchecker --fresh --verbose ThreeBranches
```
