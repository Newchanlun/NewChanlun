module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Proofs.DivergenceLimitsExtremeRef

/-!
# #2556 第 1 处：创新极值参照集与出核关系的见证与数字化判例

本模块收录票 #2556 第 1 处（创新极值的参照集，对应 #2322 K-3）与出核关系的具体见证，
包含研究稿 `Part1ExtremeRef.lean` 的 9 条见证/数字化判例与独审补证 `AuditWindows.lean` 的
整列交替共端出核反例 `ChanTest.Fm2556ExtremeRefWitnesses.Poly.alternatingJoined`（真实趋势窗上的分离见证 `ChanTest.Fm2556InternalBranchWitnesses.P25.realTrendSeparation`
共用三段连接合法帧，置入 `ChanTest.Fm2556InternalBranchWitnesses`）。

## 口径说明（以 #2556 结论为准）

1. 四种参照集读法（C1 至 C4）并列，原文未定，主干现行 `Chan.Defs.Dynamics.MakesNewExtreme` 不改。
2. 数字化输入 `[15, 20, 15, 25, 18, 23]` 说明的是读法不同结果不同，原文未给该输入指定答案。
3. 四组两两分离见证（真值向量 `1000`、`1100`、`1010`、`1110`）与 C3 越界覆盖非因果反例均建在抽象
   `Chan.Defs.Dynamics.ForceWindow` 上，未由主干规范塔自动生成，亦未证明其样本数极小。
4. 第 27 课与第 61 课数字化输入仅保留原文明说的大小次序，验证创新极值分量；未重建第 27 课的 MACD 面积，
   亦未从第 61 课附图反推像素价格。
5. 三个出核反例分别检验两条蕴含：`wit_c1_not_implies_window_exit_even_polyline` 与
   `ChanTest.Fm2556ExtremeRefWitnesses.Poly.alternatingJoined` 否定 C1 创新高蕴含窗口极值越核沿（后者在整列交替共端折线上成立，连接段由多段合并）；
   `wit_all_four_not_implies_firstExit_endpoint` 否定四档创新极值且窗口极值越核沿蕴含收束端价出核
   `Chan.Defs.Signal.firstExit`。
-/

@[expose] public section

namespace ChanTest.Fm2556ExtremeRefWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Proofs.DivergenceLimitsExtremeRef

/-- 抽象窗口：锚覆盖 `[4, 4]` 右端越过后段 `[2, 3]` 的右端 `3`。 -/
def wFutureCover : ForceWindow :=
  ⟨⟨0, 1, by decide⟩, ⟨2, 3, by decide⟩, some (⟨4, 4, by decide⟩, ⟨1, 2, by decide⟩), by decide⟩

/-- 反例：当抽象窗口的锚覆盖右端越过后段右端（`cov.last > w.later.last`）时，
C3（`.earlierAndCover`）读到 `w.later` 之后的价格并改变结果。
该反例说明 `cov.last ≤ w.later.last` 不可省，不声称每个越界窗都会改变结果。 -/
theorem wit_c3_noncausal_future_cover :
    let h₁ : List ℚ := [0, 5, 2, 10, 8]
    let h₂ : List ℚ := [0, 5, 2, 10, 20]
    h₁.take (wFutureCover.later.last + 1) = h₂.take (wFutureCover.later.last + 1) ∧
    makesNewExtremeWith .earlierAndCover 0 h₁ .up wFutureCover = true ∧
    makesNewExtremeWith .earlierAndCover 0 h₂ .up wFutureCover = false := by
  decide +kernel

/-- 分歧见证 1 价格序列：`b = [0, 1]` 高点 20，锚覆盖 `[1, 4]` 内高点 25，`c = [4, 5]` 到达 23。 -/
def hK3 : List ℚ := [15, 20, 15, 25, 18, 23]

/-- 分歧见证 1 抽象比较窗。 -/
def wK3 : ForceWindow :=
  ⟨⟨0, 1, by decide⟩, ⟨4, 5, by decide⟩, some (⟨1, 4, by decide⟩, ⟨18, 20, by decide⟩), by decide⟩

/-- 见证 1（分离 C1 与 C2、C3、C4，真值向量 `1000`）：
输入 `[15, 20, 15, 25, 18, 23]` 上 C1 为真而 C2、C3、C4 均为假。
本例说明四种参照集读法产生不同结果；原文 `037:20` 未给该输入指定结果，四种读法并列登记。 -/
theorem wit_sep_c1_vs_c2_c3_c4 :
    makesNewExtremeWith .earlierOnly     0 hK3 .up wK3 = true  ∧
    makesNewExtremeWith .betweenSegments 0 hK3 .up wK3 = false ∧
    makesNewExtremeWith .earlierAndCover 0 hK3 .up wK3 = false ∧
    makesNewExtremeWith .sinceTrendStart 0 hK3 .up wK3 = false := by
  decide +kernel

/-- 分歧见证 2 价格序列：锚覆盖 `[0, 3]` 含高点 25，前比较段 `[2, 3]` 高点 22，后比较段 `[4, 5]` 高点 24。 -/
def hRepeat : List ℚ := [18, 25, 18, 22, 19, 24]

/-- 分歧见证 2 抽象比较窗（锚覆盖起点早于前比较段）。 -/
def wRepeat : ForceWindow :=
  ⟨⟨2, 3, by decide⟩, ⟨4, 5, by decide⟩, some (⟨0, 3, by decide⟩, ⟨18, 20, by decide⟩), by decide⟩

/-- 见证 2（分离 C2 与 C3，真值向量 `1100`）：
在抽象窗口 `wRepeat` 上 C1、C2 为真而 C3、C4 为假。 -/
theorem wit_sep_c2_true_c3_false :
    makesNewExtremeWith .earlierOnly     0 hRepeat .up wRepeat = true  ∧
    makesNewExtremeWith .betweenSegments 0 hRepeat .up wRepeat = true  ∧
    makesNewExtremeWith .earlierAndCover 0 hRepeat .up wRepeat = false ∧
    makesNewExtremeWith .sinceTrendStart 0 hRepeat .up wRepeat = false := by
  decide +kernel

/-- 分歧见证 3 价格序列：前比较段 `[0, 1]` 高点 20，未覆盖过渡位置 2 含高点 25，锚覆盖 `[3, 5]` 高点 21，后比较段 `[5, 6]` 高点 23。 -/
def hGap : List ℚ := [15, 20, 25, 18, 21, 19, 23]

/-- 分歧见证 3 抽象比较窗（前比较段与锚覆盖之间存在未覆盖过渡位置）。 -/
def wGap : ForceWindow :=
  ⟨⟨0, 1, by decide⟩, ⟨5, 6, by decide⟩, some (⟨3, 5, by decide⟩, ⟨19, 20, by decide⟩), by decide⟩

/-- 见证 3（分离 C3 与 C2，方向与见证 2 相反，真值向量 `1010`）：
在抽象窗口 `wGap` 上 C1、C3 为真而 C2、C4 为假。结合见证 2 说明抽象 `ForceWindow` 上 C2 与 C3 互不蕴含
（未证明两个方向均经真实再离窗产生）。 -/
theorem wit_sep_c3_true_c2_false :
    makesNewExtremeWith .earlierOnly     0 hGap .up wGap = true  ∧
    makesNewExtremeWith .betweenSegments 0 hGap .up wGap = false ∧
    makesNewExtremeWith .earlierAndCover 0 hGap .up wGap = true  ∧
    makesNewExtremeWith .sinceTrendStart 0 hGap .up wGap = false := by
  decide +kernel

/-- 分歧见证 4 价格序列：`trendStart = 0` 处含高点 30，前比较段 `[2, 3]` 高点 20，锚覆盖 `[3, 5]` 高点 21，后比较段 `[5, 6]` 高点 24。 -/
def hEarlyTrend : List ℚ := [30, 10, 15, 20, 18, 21, 24]

/-- 分歧见证 4 抽象比较窗。 -/
def wEarlyTrend : ForceWindow :=
  ⟨⟨2, 3, by decide⟩, ⟨5, 6, by decide⟩, some (⟨3, 5, by decide⟩, ⟨18, 20, by decide⟩), by decide⟩

/-- 见证 4（分离 C1、C2、C3 与 C4，真值向量 `1110`）：
在抽象窗口 `wEarlyTrend` 上，走势起点 `0` 处的高点 30 使 C1、C2、C3 为真而 C4 为假。 -/
theorem wit_sep_c123_true_c4_false :
    makesNewExtremeWith .earlierOnly     0 hEarlyTrend .up wEarlyTrend = true  ∧
    makesNewExtremeWith .betweenSegments 0 hEarlyTrend .up wEarlyTrend = true  ∧
    makesNewExtremeWith .earlierAndCover 0 hEarlyTrend .up wEarlyTrend = true  ∧
    makesNewExtremeWith .sinceTrendStart 0 hEarlyTrend .up wEarlyTrend = false := by
  decide +kernel

/-- 人工价格序列（对应 `027:32`「第三段跌破第一段」的大小次序，单位 0.1 元，锚核 `[35, 45]`）。
仅保留极值次序，非第 27 课原价逐点转录，未复算 MACD 面积。 -/
def hVanke027 : List ℚ := [60, 32, 50, 35, 45, 30]

/-- 对应 `hVanke027` 的抽象比较窗（前段 `[0, 1]`、锚覆盖 `[1, 4]`、锚核 `[35, 45]`、后段 `[4, 5]`）。 -/
def wVanke027 : ForceWindow :=
  ⟨⟨0, 1, by decide⟩, ⟨4, 5, by decide⟩, some (⟨1, 4, by decide⟩, ⟨35, 45, by decide⟩), by decide⟩

/-- 数字化求值（`hVanke027`）：在此人工价格与闭区间上，四种读法的创新新低分量均为真
（未复算第 27 课的其余背驰条件或 MACD 面积）。 -/
theorem case_027_32_vanke_all_true :
    makesNewExtremeWith .earlierOnly     0 hVanke027 .down wVanke027 = true ∧
    makesNewExtremeWith .betweenSegments 0 hVanke027 .down wVanke027 = true ∧
    makesNewExtremeWith .earlierAndCover 0 hVanke027 .down wVanke027 = true ∧
    makesNewExtremeWith .sinceTrendStart 0 hVanke027 .down wVanke027 = true := by
  decide +kernel

/-- 人工七点价格序列（对应 `061:28` 未创新高与创新高对比的抽象窗口求值）。
未按第 61 课附图反推价格次序，两处窗口通过跨度截取求值。 -/
def hLesson061 : List ℚ := [10, 20, 16, 19, 17, 18, 22]

/-- `hLesson061` 上未创新高的后段截取窗 `[4, 5]`。 -/
def w061At69 : ForceWindow :=
  ⟨⟨0, 1, by decide⟩, ⟨4, 5, by decide⟩, some (⟨1, 4, by decide⟩, ⟨16, 19, by decide⟩), by decide⟩

/-- `hLesson061` 上创新高的后段截取窗 `[4, 6]`。 -/
def w061At70 : ForceWindow :=
  ⟨⟨0, 1, by decide⟩, ⟨4, 6, by decide⟩, some (⟨1, 4, by decide⟩, ⟨16, 19, by decide⟩), by decide⟩

/-- 数字化求值（`hLesson061`）：在此人工价格序列的窗口截取上，四档在 `w061At69` 全为假、
在 `w061At70` 全为真（仅验证创新高分量，不代表已确认背驰，亦非第 61 课图示价格复刻）。 -/
theorem case_061_28_at69_all_false_at70_all_true :
    (makesNewExtremeWith .earlierOnly     0 hLesson061 .up w061At69 = false ∧
     makesNewExtremeWith .betweenSegments 0 hLesson061 .up w061At69 = false ∧
     makesNewExtremeWith .earlierAndCover 0 hLesson061 .up w061At69 = false ∧
     makesNewExtremeWith .sinceTrendStart 0 hLesson061 .up w061At69 = false) ∧
    (makesNewExtremeWith .earlierOnly     0 hLesson061 .up w061At70 = true  ∧
     makesNewExtremeWith .betweenSegments 0 hLesson061 .up w061At70 = true  ∧
     makesNewExtremeWith .earlierAndCover 0 hLesson061 .up w061At70 = true  ∧
     makesNewExtremeWith .sinceTrendStart 0 hLesson061 .up w061At70 = true) := by
  decide +kernel

/-! ### 创新极值与出核的反例见证 -/

/-- 构造有理数段 `Chan.Defs.Alt.Seg ℚ` 的局部辅助函数。 -/
def mkSegP (d : Dir) (lo hi en ex : ℚ) (f l : Nat)
    (hle : lo ≤ hi) (hfl : f ≤ l) (hen : lo ≤ en ∧ en ≤ hi) (hex : lo ≤ ex ∧ ex ≤ hi) : Seg ℚ :=
  Seg.ofBounds d ⟨lo, hi, hle⟩ ⟨f, l, hfl⟩ en ex hen hex

/-- 窗口极值未越核沿反例 1 价格序列（核 `[18, 22]`，前段高 10，后段高 19）。 -/
def hPoly : List ℚ := [0, 10, 25, 18, 22, 18, 19]

/-- `hPoly` 的前段 `b`（`0 -> 10`，与首成核段同向）。 -/
def sB_poly : Seg ℚ := mkSegP .up   0  10 0  10 0 1 (by decide) (by decide) (by decide) (by decide)
/-- `hPoly` 的首成核段 `z.a`（`10 -> 25`）。 -/
def sA_poly : Seg ℚ := mkSegP .up   10 25 10 25 1 2 (by decide) (by decide) (by decide) (by decide)
/-- `hPoly` 的次成核段 `z.b`（`25 -> 18`）。 -/
def sM_poly : Seg ℚ := mkSegP .down 18 25 25 18 2 3 (by decide) (by decide) (by decide) (by decide)
/-- `hPoly` 的末成核段 `z.c`（`18 -> 22`，止于索引 4）。 -/
def sN_poly : Seg ℚ := mkSegP .up   18 22 18 22 3 4 (by decide) (by decide) (by decide) (by decide)

/-- `hPoly` 对应的中枢，核为 `[18, 22]`。 -/
def zPoly : Center ℚ := ⟨1, sA_poly, sM_poly, sN_poly, [], by decide, by simp⟩

/-- `hPoly` 对应的抽象比较窗（前段 `[0, 1]`，后段 `[5, 6]`）。 -/
def wPoly : ForceWindow :=
  ⟨⟨0, 1, by decide⟩, ⟨5, 6, by decide⟩, some (⟨1, 4, by decide⟩, zPoly.core), by decide⟩

/-- 出核反例 1（否定窗口极值越核沿）：验证所列三处共端（`sB_poly` 与首成核段同向，
末成核段止于索引 4，后窗始于 5）下，C1 为真而窗口极值 19 未越过核上沿 22（`windowExtremeExitsCore = false`、
`firstExit = false`），同时 C2、C3 为假。整列交替共端反例见 `ChanTest.Fm2556ExtremeRefWitnesses.Poly.alternatingJoined`。 -/
theorem wit_c1_not_implies_window_exit_even_polyline :
    zPoly.core = ⟨18, 22, by decide⟩ ∧
    sB_poly.exit = sA_poly.entry ∧ sA_poly.exit = sM_poly.entry ∧ sM_poly.exit = sN_poly.entry ∧
    makesNewExtremeWith .earlierOnly     0 hPoly .up wPoly = true  ∧
    makesNewExtremeWith .betweenSegments 0 hPoly .up wPoly = false ∧
    makesNewExtremeWith .earlierAndCover 0 hPoly .up wPoly = false ∧
    windowExtremeExitsCore hPoly zPoly .up wPoly.later = false ∧
    firstExit zPoly .up 19 = false := by
  decide +kernel

/-- 出核反例 2 价格序列：离开段 `[4, 6]` 经高点 30 后收束回核 `[18, 20]` 内的 19。 -/
def hOvershootBack : List ℚ := [0, 20, 15, 25, 18, 30, 19]

/-- `hOvershootBack` 的首成核段 `20 -> 15`。 -/
def sZA_ob : Seg ℚ := mkSegP .down 15 20 20 15 1 2 (by decide) (by decide) (by decide) (by decide)
/-- `hOvershootBack` 的次成核段 `15 -> 25`。 -/
def sZB_ob : Seg ℚ := mkSegP .up   15 25 15 25 2 3 (by decide) (by decide) (by decide) (by decide)
/-- `hOvershootBack` 的末成核段 `25 -> 18`。 -/
def sZC_ob : Seg ℚ := mkSegP .down 18 25 25 18 3 4 (by decide) (by decide) (by decide) (by decide)

/-- `hOvershootBack` 对应的中枢，核为 `[18, 20]`。 -/
def zOB : Center ℚ := ⟨1, sZA_ob, sZB_ob, sZC_ob, [], by decide, by simp⟩

/-- `hOvershootBack` 对应的抽象比较窗。 -/
def wOB : ForceWindow :=
  ⟨⟨0, 1, by decide⟩, ⟨4, 6, by decide⟩, some (⟨1, 4, by decide⟩, zOB.core), by decide⟩

/-- 出核反例 2（否定收束端价出核 `Chan.Defs.Signal.firstExit`）：
四档参照集（C1 至 C4）均为真，且窗口极值 30 越过核上沿 20（`windowExtremeExitsCore = true`），
但离开段收束端价为 19 仍在核 `[18, 20]` 内，故 `firstExit zOB .up 19 = false`。 -/
theorem wit_all_four_not_implies_firstExit_endpoint :
    zOB.core = ⟨18, 20, by decide⟩ ∧
    makesNewExtremeWith .earlierOnly     0 hOvershootBack .up wOB = true ∧
    makesNewExtremeWith .betweenSegments 0 hOvershootBack .up wOB = true ∧
    makesNewExtremeWith .earlierAndCover 0 hOvershootBack .up wOB = true ∧
    makesNewExtremeWith .sinceTrendStart 0 hOvershootBack .up wOB = true ∧
    windowExtremeExitsCore hOvershootBack zOB .up wOB.later = true ∧
    hOvershootBack[wOB.later.last]? = some 19 ∧
    firstExit zOB .up 19 = false := by
  decide +kernel

/-! ### 独审补证：整列交替共端折线上的窗口极值未越核沿反例 -/

namespace Poly

/-- 整列交替共端反例价格序列（来源：`AuditWindows.lean`）：`b` 合并前两段 `0 -> 10 -> 8`，
中枢核 `[18, 22]` 延伸至 18，后段 `18 -> 19`。 -/
def h : List ℚ := [0, 10, 8, 25, 18, 22, 18, 19]

/-- 段 0：`0 -> 10`（升）。 -/
def t0 : Seg ℚ := mkSegP .up 0 10 0 10 0 1 (by decide) (by decide) (by decide) (by decide)
/-- 段 1：`10 -> 8`（降）。 -/
def t1 : Seg ℚ := mkSegP .down 8 10 10 8 1 2 (by decide) (by decide) (by decide) (by decide)
/-- 段 2：`8 -> 25`（升）。 -/
def t2 : Seg ℚ := mkSegP .up 8 25 8 25 2 3 (by decide) (by decide) (by decide) (by decide)
/-- 段 3：`25 -> 18`（降）。 -/
def t3 : Seg ℚ := mkSegP .down 18 25 25 18 3 4 (by decide) (by decide) (by decide) (by decide)
/-- 段 4：`18 -> 22`（升）。 -/
def t4 : Seg ℚ := mkSegP .up 18 22 18 22 4 5 (by decide) (by decide) (by decide) (by decide)
/-- 段 5：`22 -> 18`（降，延伸入核）。 -/
def t5 : Seg ℚ := mkSegP .down 18 22 22 18 5 6 (by decide) (by decide) (by decide) (by decide)
/-- 段 6：`18 -> 19`（升）。 -/
def t6 : Seg ℚ := mkSegP .up 18 19 18 19 6 7 (by decide) (by decide) (by decide) (by decide)

/-- 整列交替共端段表。 -/
def steps : List (Seg ℚ) := [t0, t1, t2, t3, t4, t5, t6]

/-- 核为 `[18, 22]`、含延伸段 `t5` 的中枢。 -/
def z : Center ℚ := ⟨2, t2, t3, t4, [t5], by decide, by intro s hs; simp at hs; subst s; decide⟩

/-- 前段合并 `t0`、`t1`（跨度 `[0, 2]`），后段取 `t6`（跨度 `[6, 7]`）的比较窗。 -/
def w : ForceWindow := ⟨⟨0, 2, by decide⟩, t6.source, some (⟨2, 6, by decide⟩, z.core), by decide⟩

/-- 独审补证（整列交替共端反例，来源 `AuditWindows.lean`）：
全段表方向交替、逐对端价与原始坐标相接，且前后窗均满足 `progresses`；
当连接段由多段合并（`[0, 2]`，高点 10）时，`MakesNewExtreme`（C1）为真而窗口高点 19
未越过核上沿 22（`windowExtremeExitsCore = false`）。 -/
theorem alternatingJoined :
    (steps.zip steps.tail).all (fun (a, b) => a.dir != b.dir && a.exit == b.entry && a.source.last == b.source.first) = true ∧
    z.core = ⟨18, 22, by decide⟩ ∧ progresses h w.earlier .up = true ∧ progresses h w.later .up = true ∧
    MakesNewExtreme h .up w.earlier w.later = true ∧ windowExtremeExitsCore h z .up w.later = false := by
  decide +kernel

end Poly

end ChanTest.Fm2556ExtremeRefWitnesses
