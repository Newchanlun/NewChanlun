import ChanExplore.ComboStable
import ChanTest.Table2474Input
import ChanTest.ClosedFixtures

namespace FM33.Combo.ExtremaWitness

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33 (links geometry fits near far)
open FM33.Absorb (Row confirmedRows)
open FM33.Combo (traceB81)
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
# C 项：组合候选线段端点与覆盖原始笔区间实际高低点的关系

结论：无论是已确认线段还是未完成末段，组合候选 `FM33.Combo.traceB81` 的线段端点均**不恒为**
其覆盖原始笔区间 `[firstPen, endVertex)` 内的实际最高点或最低点（起点与终点均存在内核反例）。

本文件用 `decide +kernel` 给出：
1. 已确认段起点非极值最短反例（6 笔，`[1, 2, 0, 3, 1, 2, 0]`），含 `fromDir` 与真实 K 线解析 `pensOfInt` 两版；
2. 已确认段终点非极值最短反例（8 笔，`[0, 4, 1, 2, 0, 3, 1, 2, 0]`），含 `fromDir` 与真实 K 线解析 `pensOfInt` 两版；
3. 已确认段双端同时非极值反例（8 笔，`[1, 4, 1, 2, 0, 3, 1, 2, 0]`），含真实 K 线解析 `pensOfInt` 版；
4. 未完成末段非极值最短反例（3 笔，起点 `[1, 2, 0, 2]`、终点 `[0, 2, 0, 1]`，与已确认段分开单列）；
5. 否定全称命题定理：`confirmed_start_not_always_extreme` 与 `confirmed_end_not_always_extreme`
   （即使限定输入满足共端链与双向几何，甚至来自受检 `klineNormalize` + `parsePens`，全称命题均不成立）。
-/

/-- 给定原始笔列 `ps` 与一段输出行 `r`，取其覆盖的原始笔切片 `[r.seg.firstPen, r.endVertex)`。 -/
def coveredSlice {P : Type _} [LinearOrder P] (ps : List (Pen P)) (r : Row P) : List (Pen P) :=
  (ps.drop r.seg.firstPen).take (r.endVertex - r.seg.firstPen)

/-- 判定段起点是否为其覆盖原始笔区间内的实际极值（向上段取全切片下界，向下段取全切片上界）。 -/
def segStartIsExtreme {P : Type _} [LinearOrder P] (ps : List (Pen P)) (r : Row P) : Prop :=
  let slice := coveredSlice ps r
  match slice.head? with
  | none => False
  | some pFirst =>
    let vStart := pFirst.start.pivot.extreme
    if r.seg.a.dir = .up then
      ∀ p ∈ slice, vStart ≤ p.range.lo
    else
      ∀ p ∈ slice, p.range.hi ≤ vStart

/-- 判定段终点是否为其覆盖原始笔区间内的实际极值（向上段取全切片上界，向下段取全切片下界）。 -/
def segEndIsExtreme {P : Type _} [LinearOrder P] (ps : List (Pen P)) (r : Row P) : Prop :=
  let slice := coveredSlice ps r
  match slice.getLast? with
  | none => False
  | some pLast =>
    let vEnd := pLast.stop.pivot.extreme
    if r.seg.a.dir = .up then
      ∀ p ∈ slice, p.range.hi ≤ vEnd
    else
      ∀ p ∈ slice, vEnd ≤ p.range.lo

instance {P : Type _} [LinearOrder P] (ps : List (Pen P)) (r : Row P) :
    Decidable (segStartIsExtreme ps r) :=
  match h : (coveredSlice ps r).head? with
  | none => isFalse (by simp [segStartIsExtreme, h])
  | some pFirst =>
    decidable_of_iff
      (if r.seg.a.dir = .up then ∀ p ∈ coveredSlice ps r, pFirst.start.pivot.extreme ≤ p.range.lo
       else ∀ p ∈ coveredSlice ps r, p.range.hi ≤ pFirst.start.pivot.extreme)
      (by simp [segStartIsExtreme, h])

instance {P : Type _} [LinearOrder P] (ps : List (Pen P)) (r : Row P) :
    Decidable (segEndIsExtreme ps r) :=
  match h : (coveredSlice ps r).getLast? with
  | none => isFalse (by simp [segEndIsExtreme, h])
  | some pLast =>
    decidable_of_iff
      (if r.seg.a.dir = .up then ∀ p ∈ coveredSlice ps r, p.range.hi ≤ pLast.stop.pivot.extreme
       else ∀ p ∈ coveredSlice ps r, pLast.stop.pivot.extreme ≤ p.range.lo)
      (by simp [segEndIsExtreme, h])

def segEndpointsAreExtrema {P : Type _} [LinearOrder P] (ps : List (Pen P)) (r : Row P) : Prop :=
  segStartIsExtreme ps r ∧ segEndIsExtreme ps r

/-! ## 一、已确认段起点非极值最短反例（6 笔） -/

def vConfStart6 : List Int := [1, 2, 0, 3, 1, 2, 0]
def pConfStart6_dir : List (Pen Int) := FM33.Eval.fromDir .up vConfStart6
def pConfStart6_raw : List (Pen Int) := pensOfInt vConfStart6

theorem confStart6_raw_faithful :
    penSummaryInt pConfStart6_raw = expectedSummaryInt .up vConfStart6 := by decide +kernel

theorem confStart6_dir_valid :
    pConfStart6_dir.IsChain links ∧ (∀ d, geometry d pConfStart6_dir) := by
  refine ⟨by decide +kernel, ?_⟩
  intro d; cases d <;> decide +kernel

theorem confStart6_raw_valid :
    pConfStart6_raw.IsChain links ∧ (∀ d, geometry d pConfStart6_raw) := by
  refine ⟨by decide +kernel, ?_⟩
  intro d; cases d <;> decide +kernel

theorem confStart6_dir_trace :
    projRows (traceB81 pConfStart6_dir 0) = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel

theorem confStart6_raw_trace :
    projRows (traceB81 pConfStart6_raw 0) = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel

theorem confStart6_dir_violates_start :
    ∃ r ∈ confirmedRows (traceB81 pConfStart6_dir 0),
      ¬ segStartIsExtreme pConfStart6_dir r ∧ segEndIsExtreme pConfStart6_dir r := by decide +kernel

theorem confStart6_raw_violates_start :
    ∃ r ∈ confirmedRows (traceB81 pConfStart6_raw 0),
      ¬ segStartIsExtreme pConfStart6_raw r ∧ segEndIsExtreme pConfStart6_raw r := by decide +kernel

/-! ## 二、已确认段终点非极值最短反例（8 笔） -/

def vConfEnd8 : List Int := [0, 4, 1, 2, 0, 3, 1, 2, 0]
def pConfEnd8_dir : List (Pen Int) := FM33.Eval.fromDir .up vConfEnd8
def pConfEnd8_raw : List (Pen Int) := pensOfInt vConfEnd8

theorem confEnd8_raw_faithful :
    penSummaryInt pConfEnd8_raw = expectedSummaryInt .up vConfEnd8 := by decide +kernel

theorem confEnd8_dir_valid :
    pConfEnd8_dir.IsChain links ∧ (∀ d, geometry d pConfEnd8_dir) := by
  refine ⟨by decide +kernel, ?_⟩
  intro d; cases d <;> decide +kernel

theorem confEnd8_raw_valid :
    pConfEnd8_raw.IsChain links ∧ (∀ d, geometry d pConfEnd8_raw) := by
  refine ⟨by decide +kernel, ?_⟩
  intro d; cases d <;> decide +kernel

theorem confEnd8_dir_trace :
    projRows (traceB81 pConfEnd8_dir 0) = [(0, 5, some .noGap), (5, 8, none)] := by decide +kernel

theorem confEnd8_raw_trace :
    projRows (traceB81 pConfEnd8_raw 0) = [(0, 5, some .noGap), (5, 8, none)] := by decide +kernel

theorem confEnd8_dir_violates_end :
    ∃ r ∈ confirmedRows (traceB81 pConfEnd8_dir 0),
      segStartIsExtreme pConfEnd8_dir r ∧ ¬ segEndIsExtreme pConfEnd8_dir r := by decide +kernel

theorem confEnd8_raw_violates_end :
    ∃ r ∈ confirmedRows (traceB81 pConfEnd8_raw 0),
      segStartIsExtreme pConfEnd8_raw r ∧ ¬ segEndIsExtreme pConfEnd8_raw r := by decide +kernel

/-! ## 三、已确认段双端同时非极值反例（8 笔） -/

def vConfBoth8 : List Int := [1, 4, 1, 2, 0, 3, 1, 2, 0]
def pConfBoth8_raw : List (Pen Int) := pensOfInt vConfBoth8

theorem confBoth8_raw_faithful :
    penSummaryInt pConfBoth8_raw = expectedSummaryInt .up vConfBoth8 := by decide +kernel

theorem confBoth8_raw_trace :
    projRows (traceB81 pConfBoth8_raw 0) = [(0, 5, some .noGap), (5, 8, none)] := by decide +kernel

theorem confBoth8_raw_violates_both :
    ∃ r ∈ confirmedRows (traceB81 pConfBoth8_raw 0),
      ¬ segStartIsExtreme pConfBoth8_raw r ∧ ¬ segEndIsExtreme pConfBoth8_raw r := by decide +kernel

/-! ## 四、未完成末段非极值最短反例（3 笔，与已确认段分开统计） -/

def vOpenStart3 : List Int := [1, 2, 0, 2]
def pOpenStart3_raw : List (Pen Int) := pensOfInt vOpenStart3

def vOpenEnd3 : List Int := [0, 2, 0, 1]
def pOpenEnd3_raw : List (Pen Int) := pensOfInt vOpenEnd3

theorem openStart3_raw_faithful :
    penSummaryInt pOpenStart3_raw = expectedSummaryInt .up vOpenStart3 := by decide +kernel

theorem openStart3_raw_violates_start :
    projRows (traceB81 pOpenStart3_raw 0) = [(0, 3, none)] ∧
    ∃ r ∈ traceB81 pOpenStart3_raw 0, r.seg.endedBy = none ∧ ¬ segStartIsExtreme pOpenStart3_raw r := by
  decide +kernel

theorem openEnd3_raw_faithful :
    penSummaryInt pOpenEnd3_raw = expectedSummaryInt .up vOpenEnd3 := by decide +kernel

theorem openEnd3_raw_violates_end :
    projRows (traceB81 pOpenEnd3_raw 0) = [(0, 3, none)] ∧
    ∃ r ∈ traceB81 pOpenEnd3_raw 0, r.seg.endedBy = none ∧ ¬ segEndIsExtreme pOpenEnd3_raw r := by
  decide +kernel

/-! ## 五、否定全称命题定理（即使在受检真实 K 线解析、共端链与双向几何下仍不成立） -/

theorem confirmed_start_not_always_extreme :
    ¬ (∀ (pens : List (Pen Int)), pens.IsChain links → (∀ d, geometry d pens) →
      ∀ r ∈ confirmedRows (traceB81 pens 0), segStartIsExtreme pens r) := by
  intro hall
  obtain ⟨r, hr, hnot, _⟩ := confStart6_raw_violates_start
  exact hnot (hall pConfStart6_raw confStart6_raw_valid.1 confStart6_raw_valid.2 r hr)

theorem confirmed_end_not_always_extreme :
    ¬ (∀ (pens : List (Pen Int)), pens.IsChain links → (∀ d, geometry d pens) →
      ∀ r ∈ confirmedRows (traceB81 pens 0), segEndIsExtreme pens r) := by
  intro hall
  obtain ⟨r, hr, _, hnot⟩ := confEnd8_raw_violates_end
  exact hnot (hall pConfEnd8_raw confEnd8_raw_valid.1 confEnd8_raw_valid.2 r hr)

end FM33.Combo.ExtremaWitness
