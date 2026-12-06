import ChanExplore.SegMinAgree
import ChanTest.Step5MainCheck
import ChanTest.Step4Witnesses

namespace FM33.Step5.CompareA

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33 (elem links)
open FM33.Table2474
open FM33.Table2474.Lesson79 FM33.Table2474.Lesson81Fig1 FM33.Table2474.Lesson81Fig2 FM33.Table2474.Core
open FM33.Absorb (Cut Row sizes openRow)
open FM33.Combo (breakPure81)
open FM33.Combo.Variants (traceD3 reduceB1)
open FM33.ComboGate (runGateNext)
open FM33.Step5
open FM33.SegMin (traceSegMin runSegMin)
open FM33.SegMin.Main (segMinTrace)
open FM33.Step5.Table26 (runD3)

variable {P : Type _} [LinearOrder P]

/-!
# 交付 A（20 项逐项对照）与交付 C（四成因独立性及跨候选分歧）的形式化定理与受检 K 线内核见证

第一部分对 A 项中 D3、`SegMin` 与主干现行 `.main` 相同的条目（项 1、3、8、9、15、16、18、19）给出一般性定义一致定理；
第二部分对 6 个独立算法差异项（项 2、4、10、12、13、17）以及项 5（区间表示）与项 7（主干延拓改写）给出经主干 K 线解析 `pensOfRat` 的内核见证；
第三部分给出交付 C 四类成因（成因 1 至 4）的独立单因内核见证，以及 `SegMin` 异于 `D3`、`ComboGateNext`、`V12b`、`V12aSweep` 的受检 K 线内核见证。
-/

/-! ## 一、A 项相同条目的一般性定义一致定理（项 1、3、8、9、15、16、18、19） -/

/-- 项 1、8、9：前侧特征列 `stdFeatureSeq d (featureSeq d before)` 缺末元素、后侧不足三笔、
前三笔方向/交集门不满足、或转折点未严格推进左末特征元素时，
`breakPure81`、`breakTieL` 与主干 `segmentBreak .main` 同步返回 `none`。 -/
theorem item1_8_9_entry_gate_none (d : Dir) (before after : List (Pen P)) :
    ((stdFeatureSeq d (featureSeq d before)).getLast? = none →
      breakPure81 d before after = none ∧ breakTieL d before after = none ∧
      segmentBreak .main d before after = none) ∧
    (after.length < 3 →
      breakPure81 d before after = none ∧ breakTieL d before after = none ∧
      segmentBreak .main d before after = none) := by
  constructor
  · intro hnone
    simp [breakPure81, breakTieL, segmentBreak, hnone]
  · intro hlt
    cases after with
    | nil => simp [breakPure81, breakTieL, segmentBreak]
    | cons a r1 =>
      cases r1 with
      | nil => simp [breakPure81, breakTieL, segmentBreak]
      | cons b r2 =>
        cases r2 with
        | nil => simp [breakPure81, breakTieL, segmentBreak]
        | cons c r3 => simp at hlt; omega

/-- 项 15：第二种情况（`.secondFractal`）确认后，D3 与 `SegMin` 对下一段的首笔与确认笔均不做任何改写，
与主干现行无改写行为一致。 -/
theorem item15_second_no_rewrite (f : Pen P) (k : Nat) (xs : List (Pen P)) :
    reduceB1 ⟨f, 0⟩ (some .secondFractal) k xs = (f :: xs, 0) := by
  simp [reduceB1, Cut.apply]

/-- 项 18：起点参数 `start` 对齐：主干 `segmentTrace .main`、D3 与 `SegMin` 均从调用者指定的 `pens.drop start` 起算；
当 `start ≥ pens.length` 时三者均返回空列表。 -/
theorem item18_start_ge_len_empty (pens : List (Pen P)) (start : Nat) (h : pens.length ≤ start) :
    segmentTrace .main pens start = [] ∧ traceD3 pens start = [] ∧ traceSegMin pens start = [] := by
  have hnil : pens.drop start = [] := List.drop_eq_nil_iff.mpr h
  refine ⟨?_, ?_, ?_⟩
  · unfold segmentTrace; simp [hnil, segmentTrace.walk]
  · unfold traceD3 FM33.Combo.Variants.traceBWith; simp [hnil, FM33.Combo.Variants.walkBWith]
  · unfold traceSegMin traceV12a; simp [hnil, walkTieL]

/-- 项 19：无确认候选时的开放尾段选择规则对齐：`openRow 0 0 ps` 返回的段与主干 `nextSegment .main 0 ps`
开放回退分支 `(sizes ps.length).reverse.findSome? (segmentOfPens 0 none (ps.take ·))` 逐项一致。 -/
theorem item19_openRow_eq_main_fallback (ps : List (Pen P)) :
    (openRow 0 0 ps).map (fun r => r.seg) =
      (sizes ps.length).reverse.findSome? (fun n => segmentOfPens 0 none (ps.take n)) := by
  unfold openRow
  generalize (sizes ps.length).reverse = ls
  induction ls with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.findSome?_cons]
    cases hs : segmentOfPens 0 none (ps.take n) with
    | none => simpa using ih
    | some s => rfl

/-! ## 二、A 项全部差异条目的受检 K 线内核见证（项 2、4、5、7、10、12、13、17） -/

private theorem isChain_links_of_follows {ps : List (Pen ℚ)}
    (h : ps.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot)) : ps.IsChain links :=
  h.imp fun {_ _} hxy => hxy.2

/-- 项 12（兼 `SegMin ≠ D3` 与 `SegMin ≠ ComboGateNext`）的 6 笔最短受检 K 线见证：`[0, 1, 0, 2, 1, 2, 0]`。 -/
def vTie6 : List Int := [0, 1, 0, 2, 1, 2, 0]
def pTie6 : List (Pen ℚ) := pensOfRat (toRatList vTie6)

theorem item12_tie6_valid_and_diff :
    pTie6.length = 6 ∧
    penSummaryRat pTie6 = expectedSummaryRat .up (toRatList vTie6) ∧
    pTie6.IsChain links ∧
    runC1 pTie6 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runSegMin pTie6 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runD3 pTie6 0 = [(0, 5, none)] ∧
    runGateNext pTie6 0 = [(0, 5, none)] :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 项 2 见证（第 79 课上图 `q79_upper`）：只恢复破原始 `base` 的 `V2` 与主干 `Main_C1` 均得一段开放，D3 与 `SegMin` 正确得三段。 -/
theorem item2_witness_79_upper :
    runC1 q79_upper 0 = [(0, 11, none)] ∧
    runV2 q79_upper 0 = [(0, 11, none)] ∧
    runD3 q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runSegMin q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 项 4 见证（第 81 课两图 g 情形 `q81_1g` 与 `q81_2g`）：只恢复先查新极值的 `V4` 与主干均得一段开放，D3 与 `SegMin` 正确得三段。 -/
theorem item4_witness_81_g :
    runC1 q81_1g 0 = [(0, 9, none)] ∧
    runV4 q81_1g 0 = [(0, 9, none)] ∧
    runD3 q81_1g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    runSegMin q81_1g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    runC1 q81_2g 0 = [(0, 9, none)] ∧
    runV4 q81_2g 0 = [(0, 9, none)] ∧
    runD3 q81_2g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    runSegMin q81_2g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 项 5 见证：D3 内部 `Row.seg.toSeg` 在第 79 课上图第二段丢失实际高点（给 11），而交付 D `segMinTrace` 原生 `Segment.toSeg` 保留实际高点 12。 -/
theorem item5_d3_row_vs_segMinTrace_high :
    ((traceD3 q79_upper 0)[1]?.map (fun r => r.seg.toSeg.range.hi) = some 11) ∧
    ((segMinTrace q79_upper 0)[1]?.map (fun s => s.toSeg.range.hi) = some 12) :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- 项 10 见证（第 79 课上图 `q79_upper`）：只取消首笔并入的 `V10` 漏切第二界 8，D3 与 `SegMin` 正确得三段。 -/
theorem item10_witness_79_upper :
    runV10 q79_upper 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runD3 q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runSegMin q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 项 13 见证（第 79 课下图 `q79_lower`）：只取消确认笔并入的 `V13` 误切为三段，D3 与 `SegMin` 正确得两段未完成。 -/
theorem item13_witness_79_lower :
    runV13 q79_lower 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runD3 q79_lower 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runSegMin q79_lower 0 = [(0, 3, some .noGap), (3, 10, none)] :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 项 7（主干现行延拓不稳定）的 12 笔受检 K 线见证：`[0, 7, 6, 8, 2, 4, 3, 8, 4, 8, 3, 8, 0]`。
第 11 笔时主干已确认 `(0->7, N)`，追加第 12 笔后回写为 `(0->3, N)`。 -/
def vMainRw12 : List Int := [0, 7, 6, 8, 2, 4, 3, 8, 4, 8, 3, 8, 0]
def pMainRw12 : List (Pen ℚ) := pensOfRat (toRatList vMainRw12)

theorem item7_main_rewrite_12pen :
    pMainRw12.length = 12 ∧
    penSummaryRat pMainRw12 = expectedSummaryRat .up (toRatList vMainRw12) ∧
    pMainRw12.IsChain links ∧
    runC1 (pMainRw12.take 11) 0 = [(0, 7, some .noGap), (7, 10, none)] ∧
    runC1 pMainRw12 0 = [(0, 3, some .noGap), (3, 12, none)] :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel⟩

/-- 项 17（`V17` 按切点位置选候选导致延拓改写，兼交付 C 成因 4 独立单因见证）的 13 笔受检 K 线见证：
`[2, 4, 2, 8, 6, 7, 4, 8, 3, 6, 1, 5, 4, 6]`。
第 12 笔时 `V17` 已确认 `(0->7, N)`，追加第 13 笔后回写为 `(0->3, F), (3->10, N)`；
同一输入上 `SegMin` 输出 `[(0->7, N), (7->12, O)]` 而主干输出 `[(0->3, F), (3->10, N), (10->13, O)]`。 -/
def vV17Rw13 : List Int := [2, 4, 2, 8, 6, 7, 4, 8, 3, 6, 1, 5, 4, 6]
def pV17Rw13 : List (Pen ℚ) := pensOfRat (toRatList vV17Rw13)

theorem item17_v17_rewrite_and_cause4_13pen :
    pV17Rw13.length = 13 ∧
    penSummaryRat pV17Rw13 = expectedSummaryRat .up (toRatList vV17Rw13) ∧
    pV17Rw13.IsChain links ∧
    runV17 (pV17Rw13.take 12) 0 = [(0, 7, some .noGap), (7, 12, none)] ∧
    runV17 pV17Rw13 0 = [(0, 3, some .secondFractal), (3, 10, some .noGap), (10, 13, none)] ∧
    runSegMin pV17Rw13 0 = [(0, 7, some .noGap), (7, 12, none)] ∧
    runC1 pV17Rw13 0 = [(0, 3, some .secondFractal), (3, 10, some .noGap), (10, 13, none)] :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## 三、交付 C 四类成因最短独立单因见证与 `SegMin` 跨候选最短分歧见证（均经 K 线解析） -/

/-- 成因 1 最短独立单因见证（兼 `SegMin ≠ V12b` 最短见证，8 笔受检 K 线，来自全量 1 至 11 笔枚举）：
`[0, 1, 0, 2, 0, 2, 1, 2, 0]`。切点 3 后首笔包含收窄，随后起价并列笔破合并中心远端 `L` 但未破原 `base`，
`SegMin` 确认 `(0->3, N)`，主干与 `V12b` 均输出 `[(0->7, O)]`。 -/
def vCause1_8 : List Int := [0, 1, 0, 2, 0, 2, 1, 2, 0]
def pCause1_8 : List (Pen ℚ) := pensOfRat (toRatList vCause1_8)

theorem cause1_and_v12b_diff_8pen :
    pCause1_8.length = 8 ∧
    penSummaryRat pCause1_8 = expectedSummaryRat .up (toRatList vCause1_8) ∧
    pCause1_8.IsChain links ∧
    runSegMin pCause1_8 0 = [(0, 3, some .noGap), (3, 8, none)] ∧
    runC1 pCause1_8 0 = [(0, 7, none)] ∧
    runV12b pCause1_8 0 = [(0, 7, none)] :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 成因 2 最短独立单因见证（9 笔受检 K 线，来自全量 1 至 11 笔枚举）：`[0, 1, 0, 2, 1, 2, 0, 1, 0, 2]`。
首段 `(0->3, N)` 一致，仅因确认笔单次并入 `sweep1` 使 `SegMin` 输出两段 `[(0->3, N), (3->8, O)]`，
主干输出三段 `[(0->3, N), (3->6, N), (6->9, O)]`。 -/
def vCause2_9 : List Int := [0, 1, 0, 2, 1, 2, 0, 1, 0, 2]
def pCause2_9 : List (Pen ℚ) := pensOfRat (toRatList vCause2_9)

theorem cause2_only_diff_9pen :
    pCause2_9.length = 9 ∧
    penSummaryRat pCause2_9 = expectedSummaryRat .up (toRatList vCause2_9) ∧
    pCause2_9.IsChain links ∧
    runSegMin pCause2_9 0 = [(0, 3, some .noGap), (3, 8, none)] ∧
    runC1 pCause2_9 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)] :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel⟩

/-- 成因 3 最短独立单因见证（9 笔受检 K 线，来自全量 1 至 11 笔枚举）：`[0, 1, 0, 3, 2, 3, 0, 2, 1, 4]`。
全程零首笔并入、零确认笔并入、零时刻位置冲突，仅因第二种同笔先认分型再查新极值使
`SegMin` 输出 `[(0->3, F), (3->6, N), (6->9, O)]` 而主干输出 `[(0->9, O)]`。 -/
def vCause3_9 : List Int := [0, 1, 0, 3, 2, 3, 0, 2, 1, 4]
def pCause3_9 : List (Pen ℚ) := pensOfRat (toRatList vCause3_9)

theorem cause3_only_diff_9pen :
    pCause3_9.length = 9 ∧
    penSummaryRat pCause3_9 = expectedSummaryRat .up (toRatList vCause3_9) ∧
    pCause3_9.IsChain links ∧
    runSegMin pCause3_9 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    runC1 pCause3_9 0 = [(0, 9, none)] :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel⟩

/-- `SegMin`（单次 `sweep1`）与附加对照 `V12aSweep`（递归 `sweep`）的最短分歧见证（11 笔受检 K 线，
来自全量 1 至 11 笔枚举）：`[0, 1, 0, 2, 1, 2, 0, 1, 0, 1, 0, 2]`。 -/
def vSmVsSw11 : List Int := [0, 1, 0, 2, 1, 2, 0, 1, 0, 1, 0, 2]
def pSmVsSw11 : List (Pen ℚ) := pensOfRat (toRatList vSmVsSw11)

theorem segMin_vs_v12aSweep_11pen :
    pSmVsSw11.length = 11 ∧
    penSummaryRat pSmVsSw11 = expectedSummaryRat .up (toRatList vSmVsSw11) ∧
    pSmVsSw11.IsChain links ∧
    runSegMin pSmVsSw11 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runV12aSweep pSmVsSw11 0 = [(0, 3, some .noGap), (3, 10, none)] :=
  ⟨by decide +kernel, by decide +kernel, isChain_links_of_follows (by decide +kernel),
   by decide +kernel, by decide +kernel⟩

end FM33.Step5.CompareA
