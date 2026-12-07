module

public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.NoCap
public import Chan.Defs.Level.SameLevel
public import Chan.Proofs.Fm10bExpandBranch

/-!
# 扫描器循环收紧与现行定义的全域等价定理

本模块承接 `#2480`（`proof` 角色）。主干 `Chan.Defs.Level.firstBreakOrExpand?`、
`Chan.Defs.Level.firstOnlineBreakOrExpand?`、`Chan.Defs.Level.completesUncapped`、
`Chan.Defs.Level.noCapRule`、`Chan.Defs.Level.sameLevelRule` 的定义体均未改动，
本模块证明生产扫描器收紧到 `[z.stop - 1, z.stop]` 后与主干逐点相等。对一般结构化扫描器，扩展门控在 `k > z.stop` 时恒假是收紧的充分条件；无门控 S0 有反例。

主要内容：
1. 一般结构化等价定理 `scanHitWith?_tight_eq`：只要扩展门控在 `k > z.stop` 时恒为 `false`，
   收紧外层循环后的结构化扫描器与原循环版本在任意输入上逐点相等，覆盖全部返回分量。
2. 生产扫描器与结构化扫描器的全域等价：`firstBreakOrExpandTight?_eq_firstBreakOrExpand?`、
   `firstOnlineBreakOrExpandTight?_eq_firstOnlineBreakOrExpand?`、
   `firstBreakOrExpandTightNoUpper?_eq_firstBreakOrExpand?`（在收紧循环下省去扩展分支
   `decide (k ≤ z.stop)` 仍全域相等）、`scanHitBTight?_eq_scanHitB?`、
   `onlineScanHitBTight?_eq_onlineScanHitB?`、`scanHitATight?_eq_scanHitA?` 及桥接定理。
3. 调用方恒等：`completesUncappedTight_eq`、`noCapRuleTight_rank_eq`、
   `noCapRuleTight_confirmed_eq`、`noCapRuleTight_eq_noCapRule`、
   `sameLevelRule_noCapRuleTight_eq`。
4. 不可收紧反例：`scanHitS0_tight_ne` 说明无门控对照扫描器 `scanHitS0?` 不可收紧到两个位置。

宇宙层级说明：结构化扫描器的对照定义与 4 条纯结构化等价定理（`scanHitWith?_tight_eq`、
`scanHitBTight?_eq_scanHitB?`、`onlineScanHitBTight?_eq_onlineScanHitB?`、
`scanHitATight?_eq_scanHitA?`）对任意 `P : Type u`（`[LinearOrder P]`）成立；
生产扫描器和 `completesUncapped` 的价格载体为 `P : Type`；`noCapRule` 的类型为 `BlockRule.{0}`。本模块的生产对照沿用这些类型。
-/

@[expose] public section

namespace Chan.Proofs.ScanLoopTight

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.Fm10bExpandBranch

section StructDefs

universe u
variable {P : Type u} [LinearOrder P]

/-- 对照定义（结构化扫描器收紧版）：与 `Fm10bExpandBranch.scanHitWith?` 相比仅将外层循环
收紧为 `[z.stop - 1, z.stop]`，保留全部返回分量。 -/
def scanHitWithTight? (gate : Center P → Nat → Bool) (xs : List (Seg P)) (seed : Nat)
    (requireThird : Bool) : Option (ScanHit P) := do
  let z ← Center.window? xs seed (seed + extRun xs seed)
  let next ← xs[z.stop]?
  if decide (z.extendsWith next) then none else
    [z.stop - 1, z.stop].findSome? (scanStep gate xs z requireThird)

/-- 对照定义（生产乙方案结构化扫描器收紧版）。 -/
def scanHitBTight? (xs : List (Seg P)) (seed : Nat) (req : Bool) : Option (ScanHit P) :=
  scanHitWithTight? gateB xs seed req

/-- 对照定义（方案甲结构化扫描器收紧版）。 -/
def scanHitATight? (xs : List (Seg P)) (seed : Nat) (req : Bool) : Option (ScanHit P) :=
  scanHitWithTight? gateA xs seed req

/-- 对照定义（无门控 S0 结构化扫描器收紧版）。 -/
def scanHitS0Tight? (xs : List (Seg P)) (seed : Nat) (req : Bool) : Option (ScanHit P) :=
  scanHitWithTight? gateS0 xs seed req

/-- 对照定义（带门控的在线结构化扫描器）：与主干外层前缀扫描同形，保留全部返回分量。 -/
def onlineScanHitWith? (gate : Center P → Nat → Bool) (xs : List (Seg P)) (seed : Nat)
    (requireThird : Bool) : Option (ScanHit P) :=
  (List.range (xs.length + 1)).findSome? fun t =>
    scanHitWith? gate (xs.take t) seed requireThird

/-- 对照定义（带门控的在线结构化扫描器收紧版）。 -/
def onlineScanHitWithTight? (gate : Center P → Nat → Bool) (xs : List (Seg P)) (seed : Nat)
    (requireThird : Bool) : Option (ScanHit P) :=
  (List.range (xs.length + 1)).findSome? fun t =>
    scanHitWithTight? gate (xs.take t) seed requireThird

/-- 对照定义（生产乙方案在线结构化扫描器）。 -/
def onlineScanHitB? (xs : List (Seg P)) (seed : Nat) (req : Bool) : Option (ScanHit P) :=
  onlineScanHitWith? gateB xs seed req

/-- 对照定义（生产乙方案在线结构化扫描器收紧版）。 -/
def onlineScanHitBTight? (xs : List (Seg P)) (seed : Nat) (req : Bool) : Option (ScanHit P) :=
  onlineScanHitWithTight? gateB xs seed req

end StructDefs

section ProdDefs

variable {P : Type} [LinearOrder P]

/-- 对照定义（离线扫描器收紧版）：与主干 `Chan.Defs.Level.firstBreakOrExpand?` 相比，可执行代码只把外层候选位置改为 `[z.stop - 1, z.stop]`；不替代主干定义。 -/
def firstBreakOrExpandTight? (xs : List (Seg P)) (seed : Nat)
    (requireThird : Bool) : Option (Nat × Bool) := do
  let z ← Center.window? xs seed (seed + extRun xs seed)
  let next ← xs[z.stop]?
  if decide (z.extendsWith next) then none else
    [z.stop - 1, z.stop].findSome? fun k => do
      let leave ← xs[k]?
      let back ← xs[k+1]?
      let (crosses, gap) := match back.dir.flip with
        | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
        | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))
      let third := z.thirdAt back.dir.flip xs k
      let cutEnd := if gap then k else k + 1
      if third then some (cutEnd, hasExpansionAfter xs z k)
      else if !requireThird && decide (k ≤ z.stop) && decide (z.start + 3 ≤ k) &&
          crosses && hasExpansionAfter xs z k then
        some (cutEnd, true)
      else none

/-- 对照定义（在线扫描器收紧版）：逐前缀调用 `firstBreakOrExpandTight?`，其余与主干
`Chan.Defs.Level.firstOnlineBreakOrExpand?` 逐字相同；不替代主干定义。 -/
def firstOnlineBreakOrExpandTight? (xs : List (Seg P)) (seed : Nat)
    (requireThird : Bool) : Option (Nat × Bool) :=
  (List.range (xs.length + 1)).findSome? fun t =>
    firstBreakOrExpandTight? (xs.take t) seed requireThird

/-- 对照定义（去冗余上界门变体）：在 `[z.stop - 1, z.stop]` 循环下省去扩展分支的
`decide (k ≤ z.stop)`，仅作对照。 -/
def firstBreakOrExpandTightNoUpper? (xs : List (Seg P)) (seed : Nat)
    (requireThird : Bool) : Option (Nat × Bool) := do
  let z ← Center.window? xs seed (seed + extRun xs seed)
  let next ← xs[z.stop]?
  if decide (z.extendsWith next) then none else
    [z.stop - 1, z.stop].findSome? fun k => do
      let leave ← xs[k]?
      let back ← xs[k+1]?
      let (crosses, gap) := match back.dir.flip with
        | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
        | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))
      let third := z.thirdAt back.dir.flip xs k
      let cutEnd := if gap then k else k + 1
      if third then some (cutEnd, hasExpansionAfter xs z k)
      else if !requireThird && decide (z.start + 3 ≤ k) &&
          crosses && hasExpansionAfter xs z k then
        some (cutEnd, true)
      else none

/-- 对照定义：把主干 `Chan.Defs.Level.completesUncapped` 中的在线扫描器替换为收紧版。 -/
def completesUncappedTight (xs : List (Seg P)) (i j : Nat) : Bool :=
  match firstSeedFrom xs i with
  | none => false
  | some seed => (firstOnlineBreakOrExpandTight? xs seed false).map Prod.fst == some j

/-- 对照定义：把主干 `Chan.Defs.Level.noCapRule` 中的 `completesUncapped` 替换为收紧版；
与主干 `noCapRule` 的类型同为 `BlockRule.{0}`。 -/
def noCapRuleTight : BlockRule where
  rank _ xs _ i j := if completesUncappedTight xs i j then some 0 else none
  confirmed _ xs _ i j := completesUncappedTight xs i j

end ProdDefs

section Helpers

universe u v w
variable {P : Type u} [LinearOrder P]

private theorem center_stop_ge_three (z : Center P) : 3 ≤ z.stop := by
  have hlen : 3 ≤ z.cover.length := by simp [Center.cover]
  have hstop : z.stop = z.start + z.cover.length := rfl
  omega

private theorem range_add_succ_aux (start n : Nat) :
    (List.range (n + 1)).map (start + ·) =
      start :: (List.range n).map (fun i => start + 1 + i) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero, Function.comp_def, List.cons.injEq, true_and]
  congr 1
  funext i
  omega

private theorem range_map_split_two {start len : Nat} (h : 2 ≤ len) :
    (List.range len).map (start + ·) =
      [start, start + 1] ++ (List.range (len - 2)).map (fun i => start + 2 + i) := by
  obtain ⟨m, rfl⟩ : ∃ m, len = m + 2 := ⟨len - 2, by omega⟩
  have h1 := range_add_succ_aux start (m + 1)
  have h2 := range_add_succ_aux (start + 1) m
  rw [h1, h2]
  simp only [Nat.add_sub_cancel, List.cons_append, List.nil_append]

private theorem findSome?_append_none {α : Type u} {β : Type v}
    (l₁ l₂ : List α) (f : α → Option β) (h : ∀ x ∈ l₂, f x = none) :
    (l₁ ++ l₂).findSome? f = l₁.findSome? f := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, List.findSome?_nil]
    induction l₂ with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.findSome?_cons, h a List.mem_cons_self]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
  | cons a rest ih =>
    simp only [List.cons_append, List.findSome?_cons]
    cases f a with
    | none => exact ih
    | some v => rfl

private theorem findSome?_map_opt_local {α : Type u} {β : Type v} {γ : Type w}
    (l : List α) (g : α → Option β) (f : β → γ) :
    l.findSome? (fun x => (g x).map f) = (l.findSome? g).map f := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.findSome?_cons]
    cases g a with
    | none => exact ih
    | some b => rfl

private theorem findSome?_congr_local {α : Type u} {β : Type v}
    (l : List α) (f g : α → Option β) (h : ∀ x ∈ l, f x = g x) :
    l.findSome? f = l.findSome? g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.findSome?_cons, h a List.mem_cons_self]
    cases g a with
    | none => exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    | some b => rfl

private theorem thirdAt_eq_false_of_gt_stop {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (hk : z.stop < k) : z.thirdAt d xs k = false := by
  cases h : z.thirdAt d xs k with
  | false => rfl
  | true =>
    unfold Center.thirdAt at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    have hmem : k ∈ [z.stop - 1, z.stop] := List.mem_of_find?_eq_some h.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    omega

private theorem scanStep_eq_none_of_gt_stop {gate : Center P → Nat → Bool}
    (hgate : ∀ (z : Center P) (k : Nat), z.stop < k → gate z k = false)
    {xs : List (Seg P)} {z : Center P} {req : Bool} {k : Nat} (hk : z.stop < k) :
    scanStep gate xs z req k = none := by
  unfold scanStep
  simp only [Bind.bind, Option.bind]
  cases xs[k]? with
  | none => rfl
  | some leave =>
    dsimp only
    cases xs[k + 1]? with
    | none => rfl
    | some back =>
      dsimp only
      have hthird : z.thirdAt back.dir.flip xs k = false :=
        thirdAt_eq_false_of_gt_stop hk
      have hg : gate z k = false := hgate z k hk
      cases hside : back.dir.flip <;> rw [hside] at hthird <;> simp [hthird, hg]

private theorem gateB_eq_false_of_gt_stop (z : Center P) (k : Nat) (hk : z.stop < k) :
    gateB z k = false := by
  unfold gateB
  have hnot : ¬ k ≤ z.stop := by omega
  simp [hnot]

private theorem gateA_eq_false_of_gt_stop (z : Center P) (k : Nat) (hk : z.stop < k) :
    gateA z k = false := by
  unfold gateA
  have hnot : ¬ k ≤ z.stop := by omega
  simp [hnot]

end Helpers

section StructEquivalenceTheorems

universe u
variable {P : Type u} [LinearOrder P]

/-- 一般结构化等价定理：只要扩展门控对 `k > z.stop` 恒为 `false`，将 `scanHitWith?`
的外层循环收紧为 `[z.stop - 1, z.stop]` 后，在任意宇宙 `u` 的线序价格、任意段列、
任意起点与 `requireThird` 档位下完整返回值逐点相等。 -/
theorem scanHitWith?_tight_eq (gate : Center P → Nat → Bool)
    (hgate : ∀ (z : Center P) (k : Nat), z.stop < k → gate z k = false)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    scanHitWithTight? gate xs seed req = scanHitWith? gate xs seed req := by
  unfold scanHitWithTight? scanHitWith?
  simp only [Bind.bind, Option.bind]
  cases Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    dsimp only
    cases hnext : xs[z.stop]? with
    | none => rfl
    | some next =>
      dsimp only
      split
      · rfl
      · have hlt : z.stop < xs.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnext
          cases hnext
        have hstop3 : 3 ≤ z.stop := center_stop_ge_three z
        have hlen2 : 2 ≤ xs.length - (z.stop - 1) := by omega
        have hsplit := range_map_split_two (start := z.stop - 1) hlen2
        have hsucc : z.stop - 1 + 1 = z.stop := by omega
        rw [hsucc] at hsplit
        rw [hsplit]
        symm
        apply findSome?_append_none
        intro k hk
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hk
        exact scanStep_eq_none_of_gt_stop hgate (by omega)

/-- 生产乙方案结构化扫描器全域等价定理：覆盖全部返回分量
（是否命中、前枢 `z`、离开下标 `k`、离开侧 `side`、块尾 `cutEnd`、扩展标志 `hasExp`、分支种类 `branch`）。 -/
theorem scanHitBTight?_eq_scanHitB? (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    scanHitBTight? xs seed req = scanHitB? xs seed req :=
  scanHitWith?_tight_eq gateB gateB_eq_false_of_gt_stop xs seed req

/-- 生产乙方案在线结构化扫描器全域等价定理：覆盖在线扫描全部返回分量。 -/
theorem onlineScanHitBTight?_eq_onlineScanHitB? (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    onlineScanHitBTight? xs seed req = onlineScanHitB? xs seed req := by
  unfold onlineScanHitBTight? onlineScanHitB? onlineScanHitWithTight? onlineScanHitWith?
  congr 1
  funext t
  exact scanHitBTight?_eq_scanHitB? (xs.take t) seed req

/-- 对照定理（方案甲）：`scanHitATight?` 与 `scanHitA?` 全域逐点相等。 -/
theorem scanHitATight?_eq_scanHitA? (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    scanHitATight? xs seed req = scanHitA? xs seed req :=
  scanHitWith?_tight_eq gateA gateA_eq_false_of_gt_stop xs seed req

end StructEquivalenceTheorems

section ProdEquivalenceTheorems

variable {P : Type} [LinearOrder P]

/-- 桥接定理：离线收紧版 `firstBreakOrExpandTight?` 与 `scanHitBTight?` 投影
`(h.cutEnd, h.hasExp)` 逐点相等。 -/
theorem firstBreakOrExpandTight?_eq_scanHitBTight? (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    firstBreakOrExpandTight? xs seed req =
      (scanHitBTight? xs seed req).map (fun h => (h.cutEnd, h.hasExp)) := by
  unfold firstBreakOrExpandTight? scanHitBTight? scanHitWithTight?
  simp only [Bind.bind, Option.bind]
  cases Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    dsimp only
    cases xs[z.stop]? with
    | none => rfl
    | some next =>
      dsimp only
      by_cases hext : decide (z.extendsWith next) = true
      · simp only [hext, ↓reduceIte]; rfl
      · simp only [hext, Bool.false_eq_true, ↓reduceIte]
        rw [← findSome?_map_opt_local]
        congr 1
        funext k
        unfold scanStep gateB
        simp only [Bind.bind, Option.bind]
        cases xs[k]? with
        | none => rfl
        | some leave =>
          dsimp only
          cases xs[k + 1]? with
          | none => rfl
          | some back =>
            dsimp only
            cases back.dir.flip <;> dsimp only <;> simp only [Bool.and_assoc] <;> split <;> split <;> rfl

/-- 离线扫描器全域等价定理：对照收紧版 `firstBreakOrExpandTight?` 与未改动的主干
`Chan.Defs.Level.firstBreakOrExpand?` 在全部输入上逐点相等。 -/
theorem firstBreakOrExpandTight?_eq_firstBreakOrExpand? (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    firstBreakOrExpandTight? xs seed req = firstBreakOrExpand? xs seed req := by
  rw [firstBreakOrExpandTight?_eq_scanHitBTight?, scanHitBTight?_eq_scanHitB?,
    ← firstBreakOrExpandB_eq_scanHitB]

/-- 在线扫描器全域等价定理：对照收紧版 `firstOnlineBreakOrExpandTight?` 与未改动的主干
`Chan.Defs.Level.firstOnlineBreakOrExpand?` 在全部输入上逐点相等。 -/
theorem firstOnlineBreakOrExpandTight?_eq_firstOnlineBreakOrExpand?
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpandTight? xs seed req = firstOnlineBreakOrExpand? xs seed req := by
  unfold firstOnlineBreakOrExpandTight? firstOnlineBreakOrExpand?
  congr 1
  funext t
  exact firstBreakOrExpandTight?_eq_firstBreakOrExpand? (xs.take t) seed req

/-- 桥接定理（在线主干）：主干 `firstOnlineBreakOrExpand?` 与 `onlineScanHitB?` 投影逐点相等。 -/
theorem firstOnlineBreakOrExpand?_eq_onlineScanHitB? (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpand? xs seed req =
      (onlineScanHitB? xs seed req).map (fun h => (h.cutEnd, h.hasExp)) := by
  unfold firstOnlineBreakOrExpand? onlineScanHitB? onlineScanHitWith?
  rw [← findSome?_map_opt_local]
  congr 1
  funext t
  exact firstBreakOrExpandB_eq_scanHitB (xs.take t) seed req

/-- 桥接定理（在线收紧版）：对照收紧版 `firstOnlineBreakOrExpandTight?` 与
`onlineScanHitBTight?` 投影逐点相等。 -/
theorem firstOnlineBreakOrExpandTight?_eq_onlineScanHitBTight?
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpandTight? xs seed req =
      (onlineScanHitBTight? xs seed req).map (fun h => (h.cutEnd, h.hasExp)) := by
  rw [firstOnlineBreakOrExpandTight?_eq_firstOnlineBreakOrExpand?,
    firstOnlineBreakOrExpand?_eq_onlineScanHitB?, onlineScanHitBTight?_eq_onlineScanHitB?]

/-- 去冗余上界门等价定理：在 `[z.stop - 1, z.stop]` 循环下，省去扩展分支的
`decide (k ≤ z.stop)` 仍与主干 `firstBreakOrExpand?` 全域逐点相等。 -/
theorem firstBreakOrExpandTightNoUpper?_eq_firstBreakOrExpand?
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    firstBreakOrExpandTightNoUpper? xs seed req = firstBreakOrExpand? xs seed req := by
  rw [← firstBreakOrExpandTight?_eq_firstBreakOrExpand?]
  unfold firstBreakOrExpandTightNoUpper? firstBreakOrExpandTight?
  simp only [Bind.bind, Option.bind]
  cases Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    dsimp only
    cases xs[z.stop]? with
    | none => rfl
    | some next =>
      dsimp only
      split
      · rfl
      · apply findSome?_congr_local
        intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        have hle : k ≤ z.stop := by omega
        cases xs[k]? with
        | none => rfl
        | some leave =>
          dsimp only
          cases xs[k + 1]? with
          | none => rfl
          | some back =>
            dsimp only
            cases back.dir.flip <;> simp [hle]

/-- 对照反例（无门控 S0）：无门控扩展分支不受 `k ≤ z.stop` 约束，收紧到 `[z.stop - 1, z.stop]`
会改变结果（`ceS0_P1P2` 在 `k = 6 > z.stop = 3` 处命中扩展分支，收紧版返回 `none`）。 -/
theorem scanHitS0_tight_ne :
    scanHitS0Tight? ceS0_P1P2 0 false = none ∧
    (∃ hit, scanHitS0? ceS0_P1P2 0 false = some hit ∧
      hit.branch = .viaExpand ∧ hit.z.stop = 3 ∧ hit.k = 6) ∧
    scanHitS0Tight? ceS0_P1P2 0 false ≠ scanHitS0? ceS0_P1P2 0 false := by
  have htight : scanHitS0Tight? ceS0_P1P2 0 false = none := by decide
  let hit := (scanHitS0? ceS0_P1P2 0 false).get (by decide)
  have hsome : scanHitS0? ceS0_P1P2 0 false = some hit := by simp [hit]
  have hbr : hit.branch = .viaExpand := by decide
  have hstop : hit.z.stop = 3 := by decide
  have hk : hit.k = 6 := by decide
  refine ⟨htight, ⟨hit, hsome, hbr, hstop, hk⟩, ?_⟩
  rw [htight, hsome]
  intro h
  cases h

end ProdEquivalenceTheorems

section CallerImpact

variable {P : Type} [LinearOrder P]

/-- 调用方等价定理 1：`completesUncappedTight` 与主干 `completesUncapped` 逐点相等。 -/
theorem completesUncappedTight_eq (xs : List (Seg P)) (i j : Nat) :
    completesUncappedTight xs i j = completesUncapped xs i j := by
  unfold completesUncappedTight completesUncapped
  cases firstSeedFrom xs i with
  | none => rfl
  | some seed =>
    dsimp only
    rw [firstOnlineBreakOrExpandTight?_eq_firstOnlineBreakOrExpand?]

/-- 调用方等价定理 2：`noCapRuleTight.rank` 与主干 `noCapRule.rank` 逐点相等。 -/
theorem noCapRuleTight_rank_eq (d : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    noCapRuleTight.rank d xs past i j = noCapRule.rank d xs past i j := by
  change (if completesUncappedTight xs i j then some 0 else none) =
    (if completesUncapped xs i j then some 0 else none)
  rw [completesUncappedTight_eq]

/-- 调用方等价定理 3：`noCapRuleTight.confirmed` 与主干 `noCapRule.confirmed` 逐点相等。 -/
theorem noCapRuleTight_confirmed_eq (d : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    noCapRuleTight.confirmed d xs past i j = noCapRule.confirmed d xs past i j :=
  completesUncappedTight_eq xs i j

/-- 调用方等价定理 4：`noCapRuleTight` 与主干 `noCapRule` 作为 `BlockRule` 严格相等。 -/
theorem noCapRuleTight_eq_noCapRule : noCapRuleTight = noCapRule := by
  unfold noCapRuleTight noCapRule
  congr 1
  · funext Q _ _ xs _ i j
    rw [completesUncappedTight_eq]
  · funext Q _ _ xs _ i j
    exact completesUncappedTight_eq xs i j

/-- 调用方等价定理 5：`sameLevelRule d noCapRuleTight` 与主干 `sameLevelRule d noCapRule` 严格相等。 -/
theorem sameLevelRule_noCapRuleTight_eq (d : Nat) :
    sameLevelRule d noCapRuleTight = sameLevelRule d noCapRule := by
  rw [noCapRuleTight_eq_noCapRule]

end CallerImpact

end Chan.Proofs.ScanLoopTight
