module

import Chan.Defs.Base.Instance

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base

namespace CloseoutKernelChecks

def mkBars (rows : List (Int × Int)) : List (Bar Int) :=
  rows.map fun (lo, hi) => ⟨lo, max lo hi, le_max_left _ _⟩

def mkZ (ss : List Int) : List (MergedBar Int) :=
  (ss.zipIdx).map fun (s, i) =>
    MergedBar.singleton ⟨s, s + 3, by omega⟩ i

def mergedView (b : MergedBar Int) : Int × Int × Nat × Nat × Nat × Nat × Nat :=
  (b.range.lo, b.range.hi, b.source.first, b.source.last, b.lowAt, b.highAt, b.rawCount)

def pivotView (f : LocalFractal Int) : FractalKind × Nat × Int :=
  (f.kind, f.center, f.extreme)

/-! ## 第 2 项 (a)：M10 方向未定的初始包含（主干内核求值） -/

/-- 例 1：开头 3 根互相包含（0 包含 1，且 0 也包含 2），方向尚未确定。 -/
def m10Ex1 : List (Bar Int) := mkBars [(10, 20), (12, 18), (11, 19)]

/-- 例 2：开头连续 3 根层层包含（0 包含 1 包含 2），直到第 4 根 `[15, 22]` 才出现首个非包含步。 -/
def m10Ex2 : List (Bar Int) := mkBars [(10, 20), (12, 18), (13, 17), (15, 22)]

theorem m10_ex1_up :
    (klineNormalize ⟨.up⟩ m10Ex1).map mergedView =
      [(12, 20, 0, 1, 1, 0, 2), (11, 19, 2, 2, 2, 2, 1)] := by rfl

theorem m10_ex1_down :
    (klineNormalize ⟨.down⟩ m10Ex1).map mergedView =
      [(10, 18, 0, 1, 0, 1, 2), (11, 19, 2, 2, 2, 2, 1)] := by rfl

theorem m10_ex1_free :
    IsInclusionFree (klineNormalize ⟨.up⟩ m10Ex1) ∧
    IsInclusionFree (klineNormalize ⟨.down⟩ m10Ex1) := by
  constructor <;> (simp only [IsInclusionFree, klineNormalize, klineNormalize.loop, m10Ex1, mkBars,
    hasInclusion, Bar.contains, mergePair, MergedBar.singleton, Span.join, List.map]; decide)

theorem m10_ex2_up :
    (klineNormalize ⟨.up⟩ m10Ex2).map mergedView =
      [(13, 20, 0, 2, 2, 0, 3), (15, 22, 3, 3, 3, 3, 1)] := by rfl

theorem m10_ex2_down :
    (klineNormalize ⟨.down⟩ m10Ex2).map mergedView =
      [(10, 17, 0, 2, 0, 2, 3), (15, 22, 3, 3, 3, 3, 1)] := by rfl

theorem m10_ex2_free :
    IsInclusionFree (klineNormalize ⟨.up⟩ m10Ex2) ∧
    IsInclusionFree (klineNormalize ⟨.down⟩ m10Ex2) := by
  constructor <;> (simp only [IsInclusionFree, klineNormalize, klineNormalize.loop, m10Ex2, mkBars,
    hasInclusion, Bar.contains, mergePair, MergedBar.singleton, Span.join, List.map]; decide)

/-! ## 第 4 项 R-5：`saturatePivots` 预算 `2n²+1` 小规模（n ≤ 6）内核求值 -/

def initialAnchor (r : PenRule) (bars : List (MergedBar Int)) : List (LocalFractal Int) :=
  let allPivots := scanLocalFractals bars
  let edge := fun a b => decide (ValidPenPair r bars a b)
  let stack := allPivots.foldl (penPivots.stepPivots edge) []
  (stack.head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []

/-- 在预算 `fuel` 内统计 `penRepair` 到达不动点（返回 `none`）所需的步数；若耗尽仍可修补则返回 `none`。 -/
def repairStepsToFixpoint (tie : PenTiePolicy) (edge : LocalFractal Int → LocalFractal Int → Bool)
    (allPivots : List (LocalFractal Int)) : Nat → List (LocalFractal Int) → Option Nat
  | 0, xs =>
    match penPivots.penRepair tie edge allPivots none xs with
    | none => some 0
    | some _ => none
  | fuel + 1, xs =>
    match penPivots.penRepair tie edge allPivots none xs with
    | none => some 0
    | some ys =>
      (repairStepsToFixpoint tie edge allPivots fuel ys).map (· + 1)

def r5Summary (r : PenRule) (tie : PenTiePolicy) (bars : List (MergedBar Int)) :
    Nat × Nat × Option Nat × Bool :=
  let allPivots := scanLocalFractals bars
  let n := allPivots.length
  let budget := 2 * n ^ 2 + 1
  let edge := fun a b => decide (ValidPenPair r bars a b)
  let init := initialAnchor r bars
  let steps := repairStepsToFixpoint tie edge allPivots budget init
  let out := penPivots r bars tie
  let sat := penChoicesSaturated r bars allPivots none out && penChainUndominated r bars allPivots out
  (n, budget, steps, sat)

def exEmpty : List (MergedBar Int) := []
def exW6a : List (MergedBar Int) :=
  (mkBars [(0,5),(2,10),(1,8)]).zipIdx.map fun (b, i) => MergedBar.singleton b i
def exN2 : List (MergedBar Int) := mkZ [1, 0, 1, 2, 3, 4, 3]
def exTieDropEarlier : List (MergedBar Int) := mkZ [1, 0, 8, 7, 6, 5, 0, 1]
def exTieDropLater : List (MergedBar Int) := mkZ [1, 0, 8, 0, 1, 8, 7]
def exW6b : List (MergedBar Int) :=
  (mkBars [(4,6),(0,2),(3,5),(6,8),(9,11),(12,14),(10,12),(8,10),(6,8),(4,6),
    (8,10),(12,14),(16,18),(20,22),(18,20)]).zipIdx.map fun (b, i) => MergedBar.singleton b i
def exW7a : List (MergedBar Int) :=
  (mkBars [(2,12),(0,10),(1,11),(2,12),(1,11),(0,10),(1,11),(2,12),(3,13),(4,14),(3,13)]).zipIdx.map
    fun (b, i) => MergedBar.singleton b i
def exW7b : List (MergedBar Int) :=
  (mkBars [(18,19),(19,20),(16,18),(14,16),(12,14),(10,12),(15,18),(23,25),(20,22),
    (17,19),(14,16),(12,13),(14,15)]).zipIdx.map fun (b, i) => MergedBar.singleton b i
def exW7c : List (MergedBar Int) :=
  (mkBars [(2,4),(0,2),(8,10),(13,15),(11,13),(9,11),(7,9),(5,7),(9,11),(12,14),
    (15,17),(18,20),(16,18)]).zipIdx.map fun (b, i) => MergedBar.singleton b i
def exF6 : List (MergedBar Int) := mkZ [1, 0, 1, 2, 3, 8, 7, 6, 5, 0, 16, 15]
def exF7 : List (MergedBar Int) := mkZ [39, 40, 39, 38, 37, 0, 1, 16, 15, 0, 1]
def exF3a : List (MergedBar Int) :=
  mkZ [17, 16, 17, 18, 19, 32, 31, 30, 29, 8, 48, 47, 46, 45, 24, 25]
def exF9 : List (MergedBar Int) := mkZ [1, 0, 16, 0, 1, 2, 3, 8, 0, 1]
def exF1 : List (MergedBar Int) :=
  mkZ [1, 0, 48, 47, 46, 45, 8, 9, 10, 11, 40, 39, 38, 37, 16, 17, 18, 19, 32, 31]
def exF3b : List (MergedBar Int) :=
  mkZ [39, 40, 39, 38, 37, 16, 17, 18, 19, 32, 31, 30, 29, 8, 48, 47, 46, 45, 24, 25]
def exF4 : List (MergedBar Int) := mkZ [1, 0, 8, 0, 1, 8, 0, 1, 2, 3, 8, 7]

theorem r5_small_old_earlier_part1 :
    r5Summary oldPenRule .preferEarlier exEmpty = (0, 1, some 0, true) ∧
    r5Summary oldPenRule .preferEarlier exW6a = (1, 3, some 0, true) ∧
    r5Summary oldPenRule .preferEarlier exN2 = (2, 9, some 0, true) ∧
    r5Summary oldPenRule .preferEarlier exTieDropEarlier = (3, 19, some 1, true) ∧
    r5Summary oldPenRule .preferEarlier exTieDropLater = (4, 33, some 0, true) ∧
    r5Summary oldPenRule .preferEarlier exW6b = (4, 33, some 0, true) ∧
    r5Summary oldPenRule .preferEarlier exW7a = (4, 33, some 0, true) ∧
    r5Summary oldPenRule .preferEarlier exW7b = (4, 33, some 0, true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem r5_small_old_earlier_part2 :
    r5Summary oldPenRule .preferEarlier exW7c = (4, 33, some 0, true) ∧
    r5Summary oldPenRule .preferEarlier exF6 = (4, 33, some 0, true) ∧
    r5Summary oldPenRule .preferEarlier exF7 = (4, 33, some 0, true) ∧
    r5Summary oldPenRule .preferEarlier exF3a = (5, 51, some 0, true) ∧
    r5Summary oldPenRule .preferEarlier exF9 = (5, 51, some 0, true) ∧
    r5Summary oldPenRule .preferEarlier exF1 = (6, 73, some 0, true) ∧
    r5Summary oldPenRule .preferEarlier exF3b = (6, 73, some 0, true) ∧
    r5Summary oldPenRule .preferEarlier exF4 = (6, 73, some 0, true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem r5_small_old_later :
    r5Summary oldPenRule .preferLater exTieDropEarlier = (3, 19, some 1, true) ∧
    r5Summary oldPenRule .preferLater exTieDropLater = (4, 33, some 0, true) ∧
    r5Summary oldPenRule .preferLater exW7a = (4, 33, some 1, true) ∧
    r5Summary oldPenRule .preferLater exF7 = (4, 33, some 1, true) ∧
    r5Summary oldPenRule .preferLater exF9 = (5, 51, some 0, true) ∧
    r5Summary oldPenRule .preferLater exF4 = (6, 73, some 2, true) := by
  decide

theorem r5_small_other_rules :
    r5Summary newPenRule .preferEarlier exF4 = (6, 73, some 0, true) ∧
    r5Summary newPenRule .preferLater exF4 = (6, 73, some 2, true) ∧
    r5Summary sixBarPenRule .preferEarlier exF4 = (6, 73, some 0, true) ∧
    r5Summary sixBarPenRule .preferLater exF4 = (6, 73, some 1, true) ∧
    r5Summary (disjointFractalPenRule newPenRule) .preferEarlier exF4 = (6, 73, some 0, true) ∧
    r5Summary (disjointFractalPenRule newPenRule) .preferLater exF4 = (6, 73, some 2, true) := by
  decide

/-! ## 第 4 项 R-1、R-2、R-3、R-4、R-7、R-9 主干内核见证 -/

def exF2 : List (MergedBar Int) :=
  mkZ [55, 56, 55, 54, 53, 16, 17, 18, 19, 32, 31, 30, 29, 8, 48, 47, 46, 45, 24, 25,
       26, 27, 40, 39, 38, 37, 24, 25, 26, 27, 40, 39]

def exW8a : List (MergedBar Int) :=
  (mkBars [(0, 10), (2, 12)]).zipIdx.map fun (b, i) => MergedBar.singleton b i

def exW8c : List (MergedBar Int) :=
  (mkBars [(0, 10), (2, 12), (1, 11), (3, 13)]).zipIdx.map fun (b, i) => MergedBar.singleton b i

theorem witness_r1_head_stall :
    (penPivots oldPenRule exF1 .preferEarlier).map pivotView = [(.bottom, 1, 0)] ∧
    (parsePens oldPenRule exF1 .preferEarlier).length = 0 ∧
    let fs := scanLocalFractals exF1
    let alt := fs.drop 1
    alt.length = 5 ∧
    alt.IsChain (ValidPenPair oldPenRule exF1) ∧
    penChoicesSaturated oldPenRule exF1 fs none alt = true ∧
    penChainUndominated oldPenRule exF1 fs alt = true := by
  decide

theorem witness_r2_tail_stall :
    (penPivots oldPenRule exF2 .preferEarlier).map pivotView =
      [(.top, 1, 59), (.bottom, 5, 16), (.top, 9, 35), (.bottom, 13, 8)] ∧
    (parsePens oldPenRule exF2 .preferEarlier).length = 3 ∧
    let fs := scanLocalFractals exF2
    let tailChain := fs.drop 4
    tailChain.length = 5 ∧
    tailChain.IsChain (ValidPenPair oldPenRule exF2) ∧
    penChainUndominated oldPenRule exF2 fs tailChain = false := by
  decide

theorem witness_r3_start_polarity :
    (penPivots oldPenRule exF3a .preferEarlier).map pivotView =
      [(.bottom, 1, 16), (.top, 5, 35), (.bottom, 9, 8)] ∧
    (penPivots oldPenRule exF3b .preferEarlier).map pivotView =
      [(.top, 14, 51), (.bottom, 18, 24)] := by
  decide

theorem witness_r4_tie_changes_count :
    (parsePens oldPenRule exF4 .preferEarlier).length = 1 ∧
    (parsePens oldPenRule exF4 .preferLater).length = 2 ∧
    (penPivots oldPenRule exF4 .preferEarlier).map pivotView = [(.bottom, 1, 0), (.top, 5, 11)] ∧
    (penPivots oldPenRule exF4 .preferLater).map pivotView =
      [(.top, 2, 11), (.bottom, 6, 0), (.top, 10, 11)] := by
  decide

theorem witness_r7_w7c_nonunique :
    let fs7c := scanLocalFractals exW7c
    let c1 := [fs7c[0]'(by decide), fs7c[3]'(by decide)]
    let c2 := [fs7c[1]'(by decide), fs7c[2]'(by decide), fs7c[3]'(by decide)]
    c1 ≠ c2 ∧
    c1.IsChain (ValidPenPair oldPenRule exW7c) ∧
    penChoicesSaturated oldPenRule exW7c fs7c none c1 = true ∧
    penChainUndominated oldPenRule exW7c fs7c c1 = true ∧
    c2.IsChain (ValidPenPair oldPenRule exW7c) ∧
    penChoicesSaturated oldPenRule exW7c fs7c none c2 = true ∧
    penChainUndominated oldPenRule exW7c fs7c c2 = true := by
  decide

theorem witness_r7_f6_and_w8a :
    let fs6 := scanLocalFractals exF6
    let d1 := [fs6[0]'(by decide), fs6[1]'(by decide), fs6[2]'(by decide)]
    let d2 := [fs6[0]'(by decide), fs6[3]'(by decide)]
    d1 ≠ d2 ∧
    d1.IsChain (ValidPenPair oldPenRule exF6) ∧
    penChoicesSaturated oldPenRule exF6 fs6 none d1 = true ∧
    penChainUndominated oldPenRule exF6 fs6 d1 = true ∧
    d2.IsChain (ValidPenPair oldPenRule exF6) ∧
    penChoicesSaturated oldPenRule exF6 fs6 none d2 = true ∧
    penChainUndominated oldPenRule exF6 fs6 d2 = true ∧
    penOnlineState oldPenRule exW8a = none ∧
    penOnlineState oldPenRule exW8c = some ⟨.up, .extending⟩ := by
  decide

/-- R-9：在 `disjointFractalPenRule ⟨3, 0, false⟩` 下，尾端为 `B@13(4)`（`ahead = .up, back = .down`），
后续出现更低底分型 `B@17(0)` 严格突破尾端极值 4，但因与前驱 `T@9(23)` 不满足分型区间不重合条件且仅与栈底 `B@6(0)` 等值而被 K5 放弃；
此时 `penOnlineState` 仍按第 2 条约定返回 `back = .down`（阶段 `.forming`）。 -/
def exR9 : List (MergedBar Int) :=
  mkZ [28, 16, 8, 24, 0, 16, 0, 8, 12, 20, 8, 4, 8, 4, 16, 4, 20, 0, 16, 20, 8, 16, 24]

def r9Rule : PenRule := disjointFractalPenRule ⟨3, 0, false⟩

theorem witness_r9_broken_tail_abandoned :
    (penPivots r9Rule exR9 .preferEarlier).map pivotView =
      [(.bottom, 6, 0), (.top, 9, 23), (.bottom, 13, 4)] ∧
    (scanLocalFractals exR9).any (fun f => f.center = 17 && f.kind = .bottom && f.extreme = 0) = true ∧
    penOnlineState r9Rule exR9 .preferEarlier = some ⟨.down, .forming⟩ := by
  decide

end CloseoutKernelChecks
