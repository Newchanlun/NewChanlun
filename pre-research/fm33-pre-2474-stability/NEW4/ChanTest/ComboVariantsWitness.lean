import ChanExplore.ComboVariantsAgree
import ChanTest.Table2474Input
import ChanTest.ClosedFixtures

namespace FM33.Combo.Variants.Witness

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33 (links geometry fits near far)
open FM33.Absorb (confirmedRows)
open FM33.Combo (traceB81)
open FM33.Combo.Variants (traceD1 traceD2 traceD3)
open FM33.Table2474 (SegRow projRows pensOfInt penSummaryInt expectedSummaryInt)

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

local instance {P : Type _} [LinearOrder P] (p q : Pen P) : Decidable (links p q) :=
  inferInstanceAs (Decidable (p.stop.pivot = q.start.pivot))

local instance {P : Type _} [LinearOrder P] (d : Dir) (p : Pen P) : Decidable (fits d p) :=
  inferInstanceAs (Decidable (near d p.range = p.start.pivot.extreme ∧ far d p.range = p.stop.pivot.extreme))

local instance {P : Type _} [LinearOrder P] (d : Dir) (ps : List (Pen P)) : Decidable (geometry d ps) :=
  inferInstanceAs (Decidable (∀ p ∈ ps, p.dir ≠ d → fits d p))

/-!
# D 项三处分歧变体的最短分歧内核见证

每一处变体同时给出枚举模型（`fromDir`）与受检真实 K 线解析（`pensOfInt`，经 `klineNormalize ⟨.up⟩` 与
`parsePens oldPenRule`）两套 `decide +kernel` 定理，并核对解析忠实度与共端双向几何前提：
1. D1（分界前特征序列：固定方向带回溯 vs K 线式方向）：最短 10 笔（精确匹配下界 `traceD1_eq_combo_short` `≤ 9`）。
2. D2（有无缺口：按原始首笔判 vs 按并入后中心元素判）：最短 8 笔（精确匹配下界 `traceD2_eq_combo_short` `≤ 7`）。
3. D3（确认笔并入范围：连续吞并 `sweep` vs 只并紧邻一根 `sweep1`）：
   - 完整 `Row`（内部约化笔数）差异最短 10 笔（精确匹配下界 `traceD3_eq_combo_short` `≤ 9`）；
   - 线段端点与已确认段（`SegRow`）实质分歧 11 笔（在 `0..5` 价位与 `0..8` 价位均给出内核见证）。
-/

def runC {P : Type _} [LinearOrder P] (ps : List (Pen P)) : List SegRow := projRows (traceB81 ps 0)
def runD1 {P : Type _} [LinearOrder P] (ps : List (Pen P)) : List SegRow := projRows (traceD1 ps 0)
def runD2 {P : Type _} [LinearOrder P] (ps : List (Pen P)) : List SegRow := projRows (traceD2 ps 0)
def runD3 {P : Type _} [LinearOrder P] (ps : List (Pen P)) : List SegRow := projRows (traceD3 ps 0)

/-! ## 一、D1 最短分歧见证（10 笔，价位 0..4） -/

def vD1_10 : List Int := [0, 3, 1, 2, 0, 1, 0, 4, 2, 3, 0]
def pD1_10_dir : List (Pen Int) := FM33.Eval.fromDir .up vD1_10
def pD1_10_raw : List (Pen Int) := pensOfInt vD1_10

theorem d1_10_raw_faithful :
    penSummaryInt pD1_10_raw = expectedSummaryInt .up vD1_10 := by decide +kernel

theorem d1_10_raw_valid :
    pD1_10_raw.IsChain links ∧ (∀ d, geometry d pD1_10_raw) := by
  refine ⟨by decide +kernel, ?_⟩
  intro d; cases d <;> decide +kernel

theorem d1_10_dir_diverge :
    runC pD1_10_dir = [(0, 7, some .noGap), (7, 10, none)] ∧
    runD1 pD1_10_dir = [(0, 9, none)] ∧
    runC pD1_10_dir ≠ runD1 pD1_10_dir := by decide +kernel

theorem d1_10_raw_diverge :
    runC pD1_10_raw = [(0, 7, some .noGap), (7, 10, none)] ∧
    runD1 pD1_10_raw = [(0, 9, none)] ∧
    projRows (confirmedRows (traceB81 pD1_10_raw 0)) ≠
      projRows (confirmedRows (traceD1 pD1_10_raw 0)) := by decide +kernel

/-! ## 二、D2 最短分歧见证（8 笔，价位 0..4） -/

def vD2_8 : List Int := [0, 1, 0, 4, 0, 3, 2, 3, 0]
def pD2_8_dir : List (Pen Int) := FM33.Eval.fromDir .up vD2_8
def pD2_8_raw : List (Pen Int) := pensOfInt vD2_8

theorem d2_8_raw_faithful :
    penSummaryInt pD2_8_raw = expectedSummaryInt .up vD2_8 := by decide +kernel

theorem d2_8_raw_valid :
    pD2_8_raw.IsChain links ∧ (∀ d, geometry d pD2_8_raw) := by
  refine ⟨by decide +kernel, ?_⟩
  intro d; cases d <;> decide +kernel

theorem d2_8_dir_diverge :
    runC pD2_8_dir = [(0, 3, some .noGap), (3, 8, none)] ∧
    runD2 pD2_8_dir = [(0, 7, none)] ∧
    runC pD2_8_dir ≠ runD2 pD2_8_dir := by decide +kernel

theorem d2_8_raw_diverge :
    runC pD2_8_raw = [(0, 3, some .noGap), (3, 8, none)] ∧
    runD2 pD2_8_raw = [(0, 7, none)] ∧
    projRows (confirmedRows (traceB81 pD2_8_raw 0)) ≠
      projRows (confirmedRows (traceD2 pD2_8_raw 0)) := by decide +kernel

/-! ## 三、D3 最短分歧见证（10 笔内部 `Row` 差异 + 11 笔 `SegRow` 实质分歧） -/

/-- 10 笔内部 `Row` 差异见证（价位 0..3）：`Combo` 连续吞并两次使第 2 段内部为 3 笔，
`D3` 只吞并一次使第 2 段内部为 5 笔；两端点摘要此时同为 `[(0→3 N), (3→10 O)]`。 -/
def vD3_row10 : List Int := [0, 1, 0, 3, 1, 2, 0, 1, 0, 1, 0]
def pD3_row10_dir : List (Pen Int) := FM33.Eval.fromDir .up vD3_row10
def pD3_row10_raw : List (Pen Int) := pensOfInt vD3_row10

theorem d3_row10_raw_faithful :
    penSummaryInt pD3_row10_raw = expectedSummaryInt .up vD3_row10 := by decide +kernel

theorem d3_row10_dir_diff :
    runC pD3_row10_dir = [(0, 3, some .noGap), (3, 10, none)] ∧
    runD3 pD3_row10_dir = [(0, 3, some .noGap), (3, 10, none)] ∧
    (traceB81 pD3_row10_dir 0).map (fun r => 3 + r.seg.more.length) = [3, 3] ∧
    (traceD3 pD3_row10_dir 0).map (fun r => 3 + r.seg.more.length) = [3, 5] := by decide +kernel

theorem d3_row10_raw_diff :
    runC pD3_row10_raw = [(0, 3, some .noGap), (3, 10, none)] ∧
    runD3 pD3_row10_raw = [(0, 3, some .noGap), (3, 10, none)] ∧
    (traceB81 pD3_row10_raw 0).map (fun r => 3 + r.seg.more.length) = [3, 3] ∧
    (traceD3 pD3_row10_raw 0).map (fun r => 3 + r.seg.more.length) = [3, 5] := by decide +kernel

/-- 11 笔实质端点与段数分歧见证（来自 `ENUM.log` 随机样本，价位 0..8）。 -/
def vD3_seg11 : List Int := [4, 6, 5, 8, 2, 6, 0, 3, 0, 2, 1, 6]
def pD3_seg11_raw : List (Pen Int) := pensOfInt vD3_seg11

theorem d3_seg11_raw_faithful :
    penSummaryInt pD3_seg11_raw = expectedSummaryInt .up vD3_seg11 := by decide +kernel

theorem d3_seg11_raw_valid :
    pD3_seg11_raw.IsChain links ∧ (∀ d, geometry d pD3_seg11_raw) := by
  refine ⟨by decide +kernel, ?_⟩
  intro d; cases d <;> decide +kernel

theorem d3_seg11_raw_diverge :
    runC pD3_seg11_raw = [(0, 3, some .noGap), (3, 10, none)] ∧
    runD3 pD3_seg11_raw = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    projRows (confirmedRows (traceB81 pD3_seg11_raw 0)) ≠
      projRows (confirmedRows (traceD3 pD3_seg11_raw 0)) := by decide +kernel

/-- 11 笔价位压缩至 0..5 的实质端点与段数分歧见证。 -/
def vD3_seg11_p5 : List Int := [2, 4, 3, 5, 1, 4, 0, 3, 0, 2, 1, 5]
def pD3_seg11_p5_dir : List (Pen Int) := FM33.Eval.fromDir .up vD3_seg11_p5
def pD3_seg11_p5_raw : List (Pen Int) := pensOfInt vD3_seg11_p5

theorem d3_seg11_p5_raw_faithful :
    penSummaryInt pD3_seg11_p5_raw = expectedSummaryInt .up vD3_seg11_p5 := by decide +kernel

theorem d3_seg11_p5_dir_diverge :
    runC pD3_seg11_p5_dir = [(0, 3, some .noGap), (3, 10, none)] ∧
    runD3 pD3_seg11_p5_dir = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel

theorem d3_seg11_p5_raw_diverge :
    runC pD3_seg11_p5_raw = [(0, 3, some .noGap), (3, 10, none)] ∧
    runD3 pD3_seg11_p5_raw = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel

end FM33.Combo.Variants.Witness
