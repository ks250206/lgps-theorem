# LGPS の組成・Li サイト・拡散経路の形式証明

Li₁₀GeP₂S₁₂（LGPS）とその理想置換モデルを扱う Lean 4 / Mathlib ライブラリ。電荷中性と骨格の原子数から Li 量を導き、四つの Li サイトを採用したときの未占有候補位置を数える。拡散については、298 K の単結晶構造から作った周期グラフでチャネル間の切断を証明し、別の局所モデルで一回のホップに伴う占有制約を検証する。

## 3 系の比較

標準 LGPS・Ge を含まない LPSBr・LPSI の実測構造から、a・b 方向に 1 周期進む経路の最小ホップ距離上限を Lean で求めた。Li2・Li4 の両方を塞いだときは順に **3.9583、3.2945、3.7766 Å** となる。同じ比較資料に、追加アニオン数 δ と Li 補償量の関係、および Br・I 系の公称組成、精密化表の占有率行、欄外組成式の電荷収支を掲載した。[横断閾値 12 条件と電荷収支](docs/transverse-comparison.md)・[周期経路の CSV](data/transverse-thresholds.csv)

## 組成から導けること

`Framework n` は、正の自然数 `n` 個の式量単位に含まれる各元素の個数を自然数で持つ。組成係数は各個数を `n` で割って読む。`rescale k` は個数と倍率をともに正の整数 `k` 倍する。`n` は組成の規格化に使う数で、結晶学的単位胞数を指定するものではない。

以下の基本モデルはハロゲンとして Cl を扱う。F・Br・I も含む場合は、後述のハロゲン総数を使う。各元素記号を `n` 式量単位での原子数とし、`M = Ge + Si + Sn` と置く。モデルの仮定は次の三式である。

| 仮定 | 式 |
| --- | --- |
| 形式価数 Li⁺、P⁵⁺、Ge⁴⁺、Si⁴⁺、Sn⁴⁺、S²⁻、Cl⁻ での電荷中性 | Li + 5P + 4M = 2S + Cl |
| 四面体骨格カチオンの総数 | P + M = 3n |
| アニオンの総数 | S + Cl = 12n |

三式から **Li + Cl = 9n + M** および **Li + P + Cl = 12n** が従う。Cl 量を固定すると `max(0, 9n − Cl) ≤ Li ≤ 12n − Cl`。Cl = 0 なら `9n ≤ Li ≤ 12n` であり、Ge だけを四価元素とする場合は `Li = 9n + Ge` となる。追加条件 `P ≥ n` を与えた場合に限り、上限を `M ≤ 2n`、`Li + Cl ≤ 11n` に強められる。標準構造の P2（2b）完全占有は、この追加条件を満たす一例である。[Kuhn ら、表 2](https://doi.org/10.1039/C3CP51985F)

Li–P–Ge–S 部分系では、中性組成の和の中性と、原子数としての恒等式 `2 Li₃PS₄ + Li₄GeS₄ = Li₁₀GeP₂S₁₂` を証明した。置換は整数カウントを一つずつ変更し、戻り値の型 `Framework n` が電荷中性と二つの骨格制約の保存を要求する。

| 操作 | 適用条件 | 1 回の変化（規格化前） |
| --- | --- | --- |
| P → Ge | P > 0 | P を 1 減らし、Ge と Li を各 1 増やす |
| Ge → Si、Ge → Sn | Ge > 0 | Ge を 1 減らし、置換先を 1 増やす。Li は一定 |
| S → Cl | S > 0 かつ Li > 0 | S と Li を各 1 減らし、Cl を 1 増やす |

## 証明に含まれる組成例

| Lean での名称 | n | 式量単位あたりの組成 | Li 原子数（n 式量単位） |
| --- | ---: | --- | ---: |
| `Examples.standard` | 1 | Li₁₀GeP₂S₁₂ | 10 |
| `Examples.sn50` | 2 | Li₁₀Ge₀.₅Sn₀.₅P₂S₁₂ | 20 |
| `Examples.sn50Cl` | 2 | Li₉.₅Ge₀.₅Sn₀.₅P₂S₁₁.₅Cl₀.₅ | 19 |

標準組成には実験報告がある。Ge/Sn 50% 例は標準組成を 2 倍して一つの Ge を Sn に置換し、Cl 例はそこから S を一つ置換した形式例である。これらの計算で固溶限界や相の生成は判定できない。[Kamaya ら（2011）](https://doi.org/10.1038/nmat3066)

実験との比較では骨格条件も確認する必要がある。Sn/Si を含む LGPS 型固溶体で構造解析された系列 Li₁₀₊δ[SnᵧSi₁₋ᵧ]₁₊δP₂₋δS₁₂ は、四面体カチオンが式量単位あたり 3 個の例である。一方、Cl を含む報告組成 Li₉.₅₄Si₁.₇₄P₁.₄₄S₁₁.₇Cl₀.₃ は Si + P = 3.18 となり、本モデルの `P + M = 3n` の適用範囲外にある。[Sn/Si 系の中性子回折](https://doi.org/10.1021/acs.chemmater.9b00743)・[Kato らの Cl 含有系](https://doi.org/10.1038/nenergy.2016.30)

## Li の占有と未占有候補数

Kuhn らの単結晶 X 線回折による正方晶構造モデル（P4₂/nmc、Z = 2）を採用する。表の数は Wyckoff 多重度から数えた位置数である。回折で精密化された各軌道の平均占有率は、原論文の表 2 に別に記載されている。[Kuhn ら、表 1・2](https://doi.org/10.1039/C3CP51985F)

| サイト | Wyckoff 位置 | 単位胞あたりの候補数 | 式量単位あたりの候補数 |
| --- | --- | ---: | ---: |
| Li1 | 16h | 16 | 8 |
| Li2 | 4d | 4 | 2 |
| Li3 | 8f | 8 | 4 |
| Li4 | 4c | 4 | 2 |

`LiSites c` は各軌道の Li 個数が上表の上限の `n` 倍以下で、総和が組成 `c.Li` と一致する整数配分を表す。この仮定で次を証明した。

- 全軌道の未占有候補数は **16n − Li = 4n + P + Cl ≥ 4n**。標準組成は式量単位あたり 6 個、Ge/Sn 50% 例は 2 式量単位で 12 個となる。
- c 軸チャネルを構成する Li1（16h）と Li3（8f）について、未占有候補数は **P + Cl + Li(4d) + Li(4c)**。Li(4d) = 2n を仮定すれば少なくとも 2n 個である。
- 標準の整数配分例は 16h・8f・4d・4c の順に (4, 3, 2, 1)。この数は計数例として選んだ。置換組成にも同じ四軌道を使うとき、その適用は追加仮定になる。

候補位置には互いに近い対が含まれる。16n 個から Li 数を引いた値だけでは、特定の基準構造に対する欠陥濃度、同時に占有できる独立位置の数、輸送に寄与する可動空孔数は決まらない。

## 実測構造に基づく周期グラフ

298 K の単結晶解析に基づき、対称展開した 32 個の Li 候補位置と格子定数から幾何学的な辺を作った。3.30 Å 以下の候補は単位胞あたり 56 辺で、そのうち 1.80 Å 以下の近接対は 8 辺ある。Li1 と Li3 をすべて残すと、**チャネル間の経路がすべて切れる必要十分条件は、Li2 と Li4 の合計 8 位置を全周期像で塞ぐこと**。片方の軌道だけを塞いでも a・b 両方向に 1 周期進む経路がある。半径を変えた場合の反例、測定値、経路のサイト ID、証明の仮定も記載した。[周期グラフと切断定理](docs/periodic-network.md)・[全候補の CSV](data/kuhn298-hops.csv)・[構造精密化](https://doi.org/10.1039/C3CP51985F)

## O・Se の導入

`ChalcogenFramework n` は二価アニオンの総数を S²⁻、O²⁻、Se²⁻ に配分する。実際の S 数は `sulfur` で取得する。S が残るときに 1 個を O または Se で置換でき、いずれも Li 量、電荷中性、アニオン総数 `S + O + Se + Cl = 12n` を保存する。Ge/Si/Sn と Cl を含む既存の `Framework n` からも構成できる。[Lean の定義と置換例](LGPS/Chalcogen.lean)

O については Li₁₀GeP₂S₁₂₋ₓOₓ の合成と S(1) への置換選好が報告されている。Se については Se 単独および Sn–Se 共置換の実験報告がある。実装には O・Se 共置換の計数例 Li₁₀GeP₂S₁₁O₀.₅Se₀.₅ を含めた。この例の単相形成、O・Se の個別位置、置換後の経路は検証の対象外である。周期グラフには標準 LGPS の座標だけを使用した。[Sun らの O 置換](https://doi.org/10.1016/j.jpowsour.2016.05.100)・[Yang らの Se 置換](https://doi.org/10.1111/jace.13800)

## S サイトへのハロゲン置換（F・Cl・Br・I）

`HalogenFramework n` は F⁻、Cl⁻、Br⁻、I⁻ を元素別に数え、O・Se との共存も扱う。骨格カチオンを固定し、S²⁻ 一つを X⁻ 一つで置き換えると、電荷補償に必要な Li⁺ は一つ減る。実際に残っている S と Li がともに正のときだけ `subSTo` を適用できる。ハロゲン総数を H = F + Cl + Br + I とすると、**Li + H = 9n + Ge + Si + Sn**、**S + O + Se + H = 12n** が成り立つ。[置換と保存則の Lean 証明](LGPS/Halogen.lean)

| 元素 | 実験報告とモデルの対応 |
| --- | --- |
| F | バルク F ドープの報告組成 Li₉.₉₈Ge₀.₉₉Sn₀.₀₁P₂S₁₁.₉₈F₀.₀₂ を `fluorinated` として実装した。100 式量単位で Ge→Sn を 1 回、S→F を 2 回適用すると、Li は 1000 から 998 になる。[F ドープの原報](https://doi.org/10.1002/adma.202408903) |
| Cl | 従来の `Framework.dopeCl` に対応する。既存組成を `ofChalcogen` で読み込むと元の Cl 数がそのまま引き継がれる。実験で報告された Si–P–S–Cl 系には、上記の骨格カチオン総数と異なる組成もある。[Cl 含有系の原報](https://doi.org/10.1038/nenergy.2016.30) |
| Br・I | Ge を含まない LGPS 型の Li₁₀P₃S₁₂Br と Li₁₀.₂₅P₃S₁₂.₂₅I₀.₇₅ が報告されている。精密化では追加アニオン位置がそれぞれ 2a、4c にある。両組成ともアニオン総数は式量単位あたり 13 で、12 に固定した上記の単純置換式の適用範囲を超える。[Br・I 系の構造解析](https://doi.org/10.1021/acs.chemmater.2c01608) |

この実装が検証するのは置換前後の原子数と形式電荷である。各ハロゲンの Wyckoff 位置、固溶限、置換後のホップ経路は組成式だけからは決まらない。

## Br・I 系の追加アニオンサイト

Song らの試料 #8 と #18 には、公称組成と、回折で精密化した平均構造の占有率が報告されている。`LPSHalides` は原料の組成比から前者を、Wyckoff 多重度と占有率から後者を独立に計算する。[原論文](https://doi.org/10.1021/acs.chemmater.2c01608)・[補足表 S1–S3](https://doi.org/10.1021/acs.chemmater.2c01608.s001)・[Lean の実装](LGPS/LPSHalides.lean)

| 公称組成（式量単位あたり） | アニオン総数 | 正電荷 = 負電荷の絶対値（素電荷単位） |
| --- | --- | --- |
| Li₁₀P₃S₁₂Br（#8） | 12 + 1 = 13 | 10 + 5×3 = 2×12 + 1 = 25 |
| Li₁₀.₂₅P₃S₁₂.₂₅I₀.₇₅（#18） | 12.25 + 0.75 = 13 | 10.25 + 5×3 = 2×12.25 + 0.75 = 25.25 |

Lean では式量単位をそれぞれ 2 倍、4 倍し、整数個の Li₂S・P₂S₅・LiX を加算して元素数、アニオン総数、電荷中性を証明する（`nominalBr_total_and_neutral`、`nominalI_total_and_neutral`）。形式価数は Li⁺、P⁵⁺、S²⁻、Br⁻、I⁻ とした。

**サイト占有からの再計算。** Z = 2 なので、式量単位あたりの原子数への寄与は「単位胞内の多重度 × 占有率 g ÷ 2」。三つの 8g は合わせて 12 位置を占める。追加位置の寄与は 2a が g、4c が 2g となる。

| 精密化表 | 通常の 8g サイト | 追加アニオン位置 | 中心値からの再計算（式量単位あたり） |
| --- | --- | --- | --- |
| 表 S2、Br 系、放射光 X 線 | S1 は S で完全占有。S2 と S3 の S 占有率は 0.8729(12)、0.778(2)。各々の残りを Br が占める | **S4 (2a)**、g = 0.510(2) | S = 11.1136、Br = 1.3964、合計 **12.510** |
| 表 S3、I 系、中性子 | S1・S2・S3 はいずれも S で完全占有 | **I1 (4c)**、g = 0.505(8) | S = 12、I = 1.010、合計 **13.010** |

`tableS2_inventory` と `tableS3_inventory` は表中の中心値の算術を検証する。括弧内は論文の標準不確かさで、証明は不確かさを含む推定や同時占有配置を扱わない。I1 (4c) と Li4 (4c) は z 座標が異なる別の軌道である。[補足資料 p. S-5、表 S2・S3](https://doi.org/10.1021/acs.chemmater.2c01608.s001)

三つの 8g が満たされたこのモデルで総数が厳密に 13 となる条件は、Br 系では **g(S4) = 1**、I 系では **g(I1) = 1/2** である。I 系を半占有に理想化すると S₁₂I₁ となり、公称の S₁₂.₂₅I₀.₇₅ とは配分が異なる。表 S2 でも欄外の組成表記（S₁₁.₇Br₁.₁₃）と、同表の占有率行からの再計算は一致しない。サイト計算には上表の各行を用いた。[補足表 S2・S3 と図 S2](https://doi.org/10.1021/acs.chemmater.2c01608.s001)

## 局所的な拡散ネットワーク

`Diffusion.graph` は 5 頂点を次の順に結ぶ無向グラフである。Li1a と Li1b は近接する Li1 候補の代表点を表す。

```text
Li4 ─ Li1a ─ Li1b ─ Li3 ─ Li2
```

Li1–Li3 のチャネル、Li1 に近い Li4、Li3 に近い Li2、約 1.6 Å の Li1–Li1 対を参考に、各種類の辺を一つずつ採用した。Li1a と Li1b の同時占有を禁止するのは、この局所モデルの仮定である。全結晶への周期的な接続や、温度に依存するサイト分裂は組み込んでいない。[単結晶構造と Li1 対の議論](https://doi.org/10.1039/C3CP51985F)・[ジャンプ経路とサイト分裂の考察、図 1](https://doi.org/10.1021/jacs.5c10283)

`connected` は指定した辺から全頂点間の到達可能性を証明する。`LegalHop` は、始点が占有、終点が未占有、両者が隣接し、始点から Li を取り去った後の他の Li と終点が競合しないことを要求する。`hop_count` と `hop_admissible` は、この一手で粒子数と排他条件が保たれることを示す。例えば Li1a と Li3 に Li があると、空いている Li1b への Li3 からの移動は阻止される。一方、Li1a にのみ Li があると Li1b への交換は許される。

グラフは局所経路、`LiSites` は軌道ごとの総数を扱う。この 5 頂点のモデルは、上の実測 32 位置のグラフとは独立に定義している。連結性の定理から、実結晶の長距離拡散、ホップ頻度、伝導度は導けない。

## ビルドとソース

Lean **4.36.0** と同梱の Lake、Mathlib **v4.36.0** を使用する。`lean-toolchain` でツールチェーンを、`lakefile.toml` で Mathlib のコミットを、`lake-manifest.json` で推移依存を固定した。Git と elan が使える環境で次を実行する。

```sh
git clone https://github.com/ks250206/lgps-theorem.git
cd lgps-theorem
lake exe cache get Mathlib.Data.Nat.Basic Mathlib.Data.Finset.Card Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
lake build
```

`import LGPS` で全モジュールを利用できる。GitHub Actions は push と pull request ごとに証明と組成例をビルドする。ライブラリの警告はエラーとして扱う。

| ファイル | 主な定義・定理（名前空間 LGPS 以下） |
| --- | --- |
| [Composition.lean](LGPS/Composition.lean) | `Composition.add`、`Composition.from_endmembers` |
| [Framework.lean](LGPS/Framework.lean) | `Framework.ofSulfide`、`rescale`、`li_formula`、`li_bounds`、`bounds_of_p_floor` |
| [Substitution.lean](LGPS/Substitution.lean) | `Framework.subPToGe`、`subGeToSi`、`subGeToSn`、`dopeCl` |
| [Sites.lean](LGPS/Sites.lean) | `LiSites.candidate_balance`、`unoccupied_formula`、`channel_formula` |
| [Diffusion.lean](LGPS/Diffusion.lean) | `Diffusion.connected`、`close_pair_excluded`、`hop_count`、`hop_admissible` |
| [Examples.lean](LGPS/Examples.lean) | `Examples.standard`、`sn50`、`sn50Cl`、`standardSites` |
| [LPSHalides.lean](LGPS/LPSHalides.lean) | `LPSHalides.nominalBr_total_and_neutral`、`nominalI_total_and_neutral`、`Sites.thirteen_iff`、`tableS2_inventory`、`tableS3_inventory` |
