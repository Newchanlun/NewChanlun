import ChanExplore.Nine
import ChanExplore.NineK6
import ChanExplore.TopZero

namespace ChanExplore.Regroup

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open ChanExplore.Nine ChanExplore.NineK6 PreTower PreTower.TopZero

/-!
# 九段重切三块原型（第一部分：原型定义、G1、G2、G4、G5）

将「成核后首次出现奇数三分法 (a,b,c)（每组 ≥ 3、每组内含中枢、三凸包有公共交）时切成三块
`[i, s+a)`、`[s+a, s+a+b)`、`[s+a+b, s+a+b+c)`」落为一条真正的 `BlockRule`（利用 `past`
参数重建重切三块状态机），使既有 `LevelTower` / `TopZero` / `InterfaceLaws` 接口直接适用。
-/

section Prototype

universe u
variable {P : Type u} [LinearOrder P]

/-- 从成核起点 `s` 出发，找最小单核延伸长度 `n` 使得存在合法奇数三分法 `(a, b, c) ∈ validTriSplits n`
    满足三组各自内含中枢（`hasSeedIn`）且三组凸包有公共交（`triHullsOverlap`）。
    返回该最小 `n` 下 `validTriSplits n` 中首个满足条件的三元组：
    - `n = 9` 时唯一为 `(3, 3, 3)`；
    - `Zigzag` 上 `n = 11` 时 `validTriSplits 11 = [(3,3,5), (3,5,3), (5,3,3)]`，首选 `(3, 3, 5)`。 -/
def firstRegroupSplit? (xs : List (Seg P)) (s : Nat) : Option (Nat × Nat × Nat) :=
  (List.range (xs.length - s + 1)).findSome? fun n =>
    if (Center.window? xs s (s + n)).isSome then
      (validTriSplits n).find? fun (a, b, c) =>
        hasSeedIn xs s (s + a) &&
        hasSeedIn xs (s + a) (s + a + b) &&
        hasSeedIn xs (s + a + b) (s + a + b + c) &&
        triHullsOverlap xs s a b c
    else none

/-- 重切三块状态机：由 `past` 重建当前块首 `i` 处于三块中的哪一段。 -/
inductive RegroupState where
  | fresh
  | mid (e2 e3 : Nat)
  | last (e3 : Nat)
  | invalid
  deriving DecidableEq

/-- 沿一条块首步进 `cur → next` 更新重切状态。
    注：当 `cur` 在当前前缀 `xs` 中尚未脱核（`s + extRun xs s ≥ xs.length`）且尚未触发重切时，
    合法执行绝不会从 `cur` 发出块尾 `next`，故转入 `.invalid`；这保证任意非 `.invalid` 状态在
    前缀延拓 `xs <+: ys` 下完全不变。 -/
def stepRegroupState (xs : List (Seg P)) (st : RegroupState) (cur next : Nat) : RegroupState :=
  if !(cur < next && next ≤ xs.length) then .invalid
  else match st with
  | .invalid => .invalid
  | .mid e2 e3 => if next == e2 then .last e3 else .invalid
  | .last e3 => if next == e3 then .fresh else .invalid
  | .fresh =>
    match firstSeedFrom xs cur with
    | none => .invalid
    | some s =>
      match firstRegroupSplit? xs s with
      | some (a, b, c) =>
        if next == s + a then .mid (s + a + b) (s + a + b + c) else .invalid
      | none =>
        if s + extRun xs s < xs.length then .fresh else .invalid

/-- 沿升序块首链 `p_0, p_1, ..., i` 推进状态机。 -/
def walkRegroupState (xs : List (Seg P)) : RegroupState → List Nat → RegroupState
  | st, [] => st
  | st, [_] => st
  | st, cur :: next :: rest =>
    walkRegroupState xs (stepRegroupState xs st cur next) (next :: rest)

/-- 由 `BlockRule` 的 `past`（逆序既往块首）和当前块首 `i` 计算状态。 -/
def evalRegroupState (xs : List (Seg P)) (past : List Nat) (i : Nat) : RegroupState :=
  walkRegroupState xs .fresh (past.reverse ++ [i])

/-- 重切三块原型的块类别：
    - `some 1`：重切三块中的任一块，或途径二（`earlyTimingPullback && blockExtWithin 9`）；
    - `some 0`：未触发重切前发生普通脱核截块；
    - `none`：非合法块尾。 -/
def regroupClass (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  if j > xs.length || j ≤ i then none
  else match evalRegroupState xs past i with
  | .invalid => none
  | .mid e2 _ => if j == e2 then some 1 else none
  | .last e3 => if j == e3 then some 1 else none
  | .fresh =>
    match firstSeedFrom xs i with
    | none => none
    | some s =>
      if j < s + 3 then none
      else match firstRegroupSplit? xs s with
      | some (a, _, _) => if j == s + a then some 1 else none
      | none =>
        if earlyTimingPullback xs s j && blockExtWithin 9 (xs.extract i j) then some 1
        else
          match Center.window? xs s j, xs[j]? with
          | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
          | _, _ => none

/-- 优先级打分（与 `carryScore` 同构）：首个 `some 1` 得 2，后续 `some 1` 得 1，`some 0` 得 0。 -/
def regroupScore (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  match regroupClass xs past i j with
  | some 1 => some (if (List.range j).any (fun t => regroupClass xs past i t == some 1) then 1 else 2)
  | some 0 => some 0
  | _ => none

/-- 确认标志：得分 2（重切三块触发后的三块全部得 2，或最早途径二得 2）；普通脱核不先确认。 -/
def regroupConfirmed (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Bool :=
  regroupScore xs past i j == some 2

/-- 重切三块原型 `BlockRule`：可直接接入既有 `LevelTower`、`TopZero` 与 `InterfaceLaws`。 -/
def regroupRule : BlockRule.{u} where
  rank _ xs past i j := regroupScore xs past i j
  confirmed _ xs past i j := regroupConfirmed xs past i j

end Prototype

/-! ## G1（上层中枢核 = 三个三段凸包的公共交） -/

section G1

variable {P : Type _} [LinearOrder P]

private theorem coarsen_three_range (xs : List (Seg P)) {k : Nat} (hk : k + 3 ≤ xs.length) :
    ∃ g : Seg P,
      BlockRule.coarsen xs k (k + 3) .firstSegment = some g ∧
      g.range = hullInterval (xs[k]'(by omega)).range
        [(xs[k + 1]'(by omega)).range, (xs[k + 2]'(by omega)).range] := by
  have hlen : (xs.extract k (k + 3)).length = 3 := by
    rw [length_extract_eq]; omega
  have hext : xs.extract k (k + 3) =
      [xs[k]'(by omega), xs[k + 1]'(by omega), xs[k + 2]'(by omega)] := by
    apply List.ext_getElem (by simpa using hlen)
    intro m hm1 hm2
    rw [getElem_extract_eq]
    match m with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  unfold BlockRule.coarsen
  simp only [show k < k + 3 by omega, hk, and_self, ↓reduceIte, hext]
  exact ⟨_, rfl, rfl⟩

/-- G1 主定理：在交替共端的底层 `Zigzag P` 上，九段同核且位置 `s + 6` 成核时：
    1. `firstRegroupSplit?` 恰好返回 `some (3, 3, 3)`；
    2. 按 `[s, s+3, s+6, s+9]` 上升一层得到的三个上层段 `[g1, g2, g3]` 在上层成核，
       `Center.window? up.items 0 3 = some upper`；
    3. 该上层中枢的核 `upper.core` 等于 `seedBounds g1 g2 g3`，也即三个三段凸包
       `h1, h2, h3` 的公共交 `[max (max h1.lo h2.lo) h3.lo, min (min h1.hi h2.hi) h3.hi]`。 -/
theorem g1_zigzag_nine_upper_core (z : Zigzag P) {s : Nat}
    (hw : (Center.window? z.val.items s (s + 9)).isSome = true)
    (h6 : Center.CanSeedCenter z.val.items (s + 6) = true)
    (dir : CoarseDirPolicy) :
    ∃ (g1 g2 g3 : Seg P) (up : Stage P) (upper : Center P),
      BlockRule.coarsen z.val.items s (s + 3) dir = some g1 ∧
      BlockRule.coarsen z.val.items (s + 3) (s + 6) dir = some g2 ∧
      BlockRule.coarsen z.val.items (s + 6) (s + 9) dir = some g3 ∧
      (Stage.bottom z.val).ascend dir [s, s + 3, s + 6, s + 9] = some ([s, s + 3, s + 6, s + 9], up) ∧
      up.items = [g1, g2, g3] ∧
      Center.window? up.items 0 3 = some upper ∧
      upper.core.lo = (Center.seedBounds g1 g2 g3).1 ∧
      upper.core.hi = (Center.seedBounds g1 g2 g3).2 ∧
      (let hlen : s + 9 ≤ z.val.items.length := (window?_some_iff_bounds _ _ _).mp hw |>.2.1
       let h1 := hullInterval (z.val.items[s]'(by omega)).range
         [(z.val.items[s + 1]'(by omega)).range, (z.val.items[s + 2]'(by omega)).range]
       let h2 := hullInterval (z.val.items[s + 3]'(by omega)).range
         [(z.val.items[s + 4]'(by omega)).range, (z.val.items[s + 5]'(by omega)).range]
       let h3 := hullInterval (z.val.items[s + 6]'(by omega)).range
         [(z.val.items[s + 7]'(by omega)).range, (z.val.items[s + 8]'(by omega)).range]
       g1.range = h1 ∧ g2.range = h2 ∧ g3.range = h3 ∧
       upper.core.lo = max (max h1.lo h2.lo) h3.lo ∧
       upper.core.hi = min (min h1.hi h2.hi) h3.hi) := by
  have _ := h6
  cases dir
  obtain ⟨_, hlen, _⟩ := (window?_some_iff_bounds z.val.items s (s + 9)).mp hw
  obtain ⟨g1, hg1, hr1⟩ := coarsen_three_range z.val.items (k := s) (by omega)
  obtain ⟨g2, hg2, hr2⟩ := coarsen_three_range z.val.items (k := s + 3) (by omega)
  obtain ⟨g3, hg3, hr3⟩ := coarsen_three_range z.val.items (k := s + 6) (by omega)
  obtain ⟨up, hasc, _, hwin3⟩ := k5_stage_bottom_ascend_eq_nineAtSecond z.val (i := s) hlen .firstSegment
  have hov : overlapsList g1.range [g2.range, g3.range] := by
    have h2 := k2_zigzag_window9_imp_overlaps z s hw
    simp only [hg1, hg2, hg3] at h2
    exact h2
  have hup_items : up.items = [g1, g2, g3] := by
    have hmem : ∀ k ≤ z.val.items.length, (List.range (z.val.items.length + 1)).contains k = true := by
      intro k hk; simp [List.mem_range]; omega
    have hidx : ∀ k ≤ z.val.items.length, (List.range (z.val.items.length + 1)).idxOf k = k := by
      intro k hk
      have hlt : k < (List.range (z.val.items.length + 1)).length := by simp; omega
      simpa [List.getElem_range] using (List.nodup_range (n := z.val.items.length + 1)).idxOf_getElem k hlt
    unfold Stage.ascend Stage.bottom at hasc
    simp only [List.length_cons, List.length_nil, List.all_cons, List.all_nil,
      hmem s (by omega), hmem (s + 3) (by omega), hmem (s + 6) (by omega), hmem (s + 9) (by omega),
      Bool.and_self, Bool.not_true, Bool.or_false,
      List.map_cons, List.map_nil,
      hidx s (by omega), hidx (s + 3) (by omega), hidx (s + 6) (by omega), hidx (s + 9) (by omega),
      List.tail_cons, List.zip_cons_cons, List.zip_nil_right] at hasc
    change (List.mapM (fun p => BlockRule.coarsen z.val.items p.1 p.2 .firstSegment)
      [(s, s + 3), (s + 3, s + 6), (s + 6, s + 9)]).bind
      (fun blocks => some ([s, s + 3, s + 6, s + 9], Stage.mk blocks [s, s + 3, s + 6, s + 9])) =
      some ([s, s + 3, s + 6, s + 9], up) at hasc
    simp [hg1, hg2, hg3] at hasc
    rw [← hasc]
  have hseed : (Center.seedBounds g1 g2 g3).1 ≤ (Center.seedBounds g1 g2 g3).2 := hov
  have hwin_eq : Center.window? [g1, g2, g3] 0 3 =
      some ⟨0, g1, g2, g3, [], hseed, fun _ h => by simp at h⟩ := by
    unfold Center.window?
    simp [List.extract, hseed]
  refine ⟨g1, g2, g3, up, ⟨0, g1, g2, g3, [], hseed, fun _ h => by simp at h⟩,
    hg1, hg2, hg3, hasc, hup_items, ?_, rfl, rfl, hr1, hr2, hr3, ?_, ?_⟩
  · rw [hup_items]; exact hwin_eq
  · simp only [Center.core, Center.seedBounds, hr1, hr2, hr3]
  · simp only [Center.core, Center.seedBounds, hr1, hr2, hr3]

/-- G1 配套：在 `Zigzag P` 上九段同核且位置 `s + 6` 成核时，`firstRegroupSplit?` 必返回 `some (3, 3, 3)`。 -/
theorem g1_firstRegroupSplit_nine (z : Zigzag P) {s : Nat}
    (hw : (Center.window? z.val.items s (s + 9)).isSome = true)
    (h6 : Center.CanSeedCenter z.val.items (s + 6) = true) :
    firstRegroupSplit? z.val.items s = some (3, 3, 3) := by
  obtain ⟨_, hlen, _⟩ := (window?_some_iff_bounds z.val.items s (s + 9)).mp hw
  have h333 := (k4_nine_tri333_iff_pos6 z hw).mpr h6
  have hs0 : hasSeedIn z.val.items s (s + 3) = true :=
    (hasSeedIn_eq_true_iff _ _ _).mpr ⟨s, le_refl _, le_refl _, h333.1⟩
  have hs3 : hasSeedIn z.val.items (s + 3) (s + 3 + 3) = true :=
    (hasSeedIn_eq_true_iff _ _ _).mpr ⟨s + 3, le_refl _, by omega, h333.2.1⟩
  have hs6 : hasSeedIn z.val.items (s + 3 + 3) (s + 3 + 3 + 3) = true :=
    (hasSeedIn_eq_true_iff _ _ _).mpr ⟨s + 6, by omega, by omega, h6⟩
  have hsplit9 :
      ((validTriSplits 9).find? fun (a, b, c) =>
        hasSeedIn z.val.items s (s + a) &&
        hasSeedIn z.val.items (s + a) (s + a + b) &&
        hasSeedIn z.val.items (s + a + b) (s + a + b + c) &&
        triHullsOverlap z.val.items s a b c) = some (3, 3, 3) := by
    rw [k1_validTriSplits_nine]
    simp [hs0, hs3, hs6, h333.2.2.2]
  have hlt9 : ∀ k < 9,
      (if (Center.window? z.val.items s (s + k)).isSome then
        (validTriSplits k).find? fun (a, b, c) =>
          hasSeedIn z.val.items s (s + a) &&
          hasSeedIn z.val.items (s + a) (s + a + b) &&
          hasSeedIn z.val.items (s + a + b) (s + a + b + c) &&
          triHullsOverlap z.val.items s a b c
      else none) = none := by
    intro k hk
    have hempty : validTriSplits k = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro t ht
      exact k1_no_split_of_lt_nine hk ⟨t, mem_validTriSplits.mp ht⟩
    simp [hempty]
  unfold firstRegroupSplit?
  have hsplit_range : List.range (z.val.items.length - s + 1) =
      List.range 9 ++ 9 :: (List.range (z.val.items.length - s - 9)).map (10 + ·) := by
    have hadd : z.val.items.length - s + 1 = 9 + (1 + (z.val.items.length - s - 9)) := by omega
    rw [hadd, List.range_add, List.range_add, List.range_one]
    simp only [List.map_cons, Nat.add_zero, List.cons_append,
      List.nil_append, List.map_map]
    congr 2
    apply List.map_congr_left
    intro x _
    dsimp only [Function.comp_def]
    omega
  rw [hsplit_range, List.findSome?_append]
  have hnone9 : (List.range 9).findSome? (fun n =>
      if (Center.window? z.val.items s (s + n)).isSome then
        (validTriSplits n).find? fun (a, b, c) =>
          hasSeedIn z.val.items s (s + a) &&
          hasSeedIn z.val.items (s + a) (s + a + b) &&
          hasSeedIn z.val.items (s + a + b) (s + a + b + c) &&
          triHullsOverlap z.val.items s a b c
      else none) = none := by
    rw [List.findSome?_eq_none_iff]
    intro k hk
    exact hlt9 k (List.mem_range.mp hk)
  rw [hnone9, Option.none_or, List.findSome?_cons]
  simp [hw, hsplit9]

end G1

/-! ## G2 与 G5（具体输入求值与内核核验） -/

section G2_G5

/-- G2 输入 2（11 段走 3+3+5）：`k3dWitness` 续两段触核 `[0,2,0,2,0,3,2,3,0,1,0,1]`。 -/
def g2Regroup11 : Zigzag Nat :=
  ⟨⟨segsOfPrices [0, 2, 0, 2, 0, 3, 2, 3, 0, 1, 0, 1], by decide⟩, by decide⟩

/-- G2 输入 3（九段前带一段前导段，10 段）：位置 0 不成核，位置 1 起九段同核 `[2,3,0,1,0,1,0,1,0,1,0]`。 -/
def g2Lead1Pure9 : Zigzag Nat :=
  ⟨⟨segsOfPrices [2, 3, 0, 1, 0, 1, 0, 1, 0, 1, 0], by decide⟩, by decide⟩

/-- G5 续段 1（10 段，第 10 段继续触核但 10 为偶数）：`[0,2,0,2,0,3,2,3,0,1,0]`。 -/
def g5K3dPlus10 : Zigzag Nat :=
  ⟨⟨segsOfPrices [0, 2, 0, 2, 0, 3, 2, 3, 0, 1, 0], by decide⟩, by decide⟩

/-- G5 续段 2（非共端跳空，第 10 段直接脱核）：在 `k3dWitness` 后接向下跳空段 `[3, 4]`。 -/
def g5K3dGapSeg : Seg Nat :=
  ⟨.down, ⟨3, 4, by omega⟩, ⟨9, 10, by omega⟩⟩

def g5K3dGapBreak10 : AltSeq Nat :=
  ⟨k3dWitness.val.items ++ [g5K3dGapSeg], by decide⟩

/-- G5 续段 3（`Zigzag` 上第 10 段触核、第 11 段脱核）：`k3dWitness` 整体上移 +2（保序同构）
    后接 `3→0`（触核 `[2,4]`）与 `0→1`（严格低于核 `[2,4]` 脱核）。 -/
def g5K3dShiftBreak11 : Zigzag Nat :=
  ⟨⟨segsOfPrices [2, 4, 2, 4, 2, 5, 4, 5, 2, 3, 0, 1], by decide⟩, by decide⟩

/-- G5 理论说明：由上轮任务 K4 自动触核引理，在任意 `Zigzag Nat` 延拓下，`k3dWitness` 的第 10 段
    不可能脱核（必然触及 `[0, 2]`）。 -/
theorem g5_k3d_no_zigzag_tenth_break (z : Zigzag Nat)
    (hpref : z.val.items.take 9 = k3dWitness.val.items)
    (hlen : 10 ≤ z.val.items.length) :
    (Center.window? z.val.items 0 10).isSome = true := by
  have hwin9 : (Center.window? z.val.items 0 9).isSome = true := by
    have h9 : (Center.window? k3dWitness.val.items 0 9).isSome = true := k3d_last_group_not_seed_witness.1
    rw [← hpref] at h9
    unfold Center.window? at h9 ⊢
    have hl1 : ¬ (9 > (z.val.items.take 9).length) := by simp [List.length_take]; omega
    have hl2 : ¬ (9 > z.val.items.length) := by omega
    simp only [hl1, hl2, ↓reduceIte] at h9 ⊢
    have hext : (z.val.items.take 9).extract 0 9 = z.val.items.extract 0 9 := by
      simp [List.extract]
    rwa [hext] at h9
  have h6 : Center.CanSeedCenter z.val.items 6 = false := by
    have h6' : Center.CanSeedCenter k3dWitness.val.items 6 = false := k3d_last_group_not_seed_witness.2.2.2
    rw [← hpref] at h6'
    unfold Center.CanSeedCenter at h6' ⊢
    simp only [List.getElem?_take_of_lt (show 6 < 9 by omega),
      List.getElem?_take_of_lt (show 7 < 9 by omega),
      List.getElem?_take_of_lt (show 8 < 9 by omega)] at h6'
    exact h6'
  exact k4_zigzag_window9_pos6_false_imp_window10 z hwin9 h6 hlen

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- G2 内核求值核验：Pure9、11 段 3+3+5（含 `k4Counterexample`）、前导 1 段 + 九段。 -/
theorem g2_eval_check :
    -- Pure9
    evalTower regroupRule k6Pure9.val = ([[0, 3, 6, 9]], [[(0, 1), (0, 1), (0, 1)]], false) ∧
    evalTower carryDef k6Pure9.val = ([[0, 9]], [[(0, 1)]], false) ∧
    -- 11 段 3+3+5 (g2Regroup11)
    firstRegroupSplit? g2Regroup11.val.items 0 = some (3, 3, 5) ∧
    evalTower regroupRule g2Regroup11.val = ([[0, 3, 6, 11]], [[(0, 2), (0, 3), (0, 3)]], false) ∧
    evalTower carryDef g2Regroup11.val = ([[0, 9]], [[(0, 3)]], false) ∧
    -- 11 段 3+3+5 (k4Counterexample)
    firstRegroupSplit? k4Counterexample.val.items 0 = some (3, 3, 5) ∧
    evalTower regroupRule k4Counterexample.val = ([[0, 3, 6, 11]], [[(0, 5), (0, 5), (0, 5)]], false) ∧
    evalTower carryDef k4Counterexample.val = ([[0, 9]], [[(0, 5)]], false) ∧
    -- 前导 1 段 + 九段 (g2Lead1Pure9)
    firstSeedFrom g2Lead1Pure9.val.items 0 = some 1 ∧
    firstRegroupSplit? g2Lead1Pure9.val.items 1 = some (3, 3, 3) ∧
    evalTower regroupRule g2Lead1Pure9.val = ([[0, 4, 7, 10]], [[(0, 3), (0, 1), (0, 1)]], false) ∧
    evalTower carryDef g2Lead1Pure9.val = ([[0, 10]], [[(0, 3)]], false) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- G5 内核求值核验：`k3dWitness` 本体及其各类后续。 -/
theorem g5_eval_check :
    -- 本体 9 段：原型在起点 0 不闭合（注：从起点 3 有普通脱核块 [3,6)，故顶层非零起点标志为 true），现行截 [0,9]
    evalTower regroupRule k3dWitness.val = ([], [], true) ∧
    evalTower carryDef k3dWitness.val = ([[0, 9]], [[(0, 3)]], false) ∧
    -- 接第 10 段触核：原型在起点 0 仍不闭合（10 为偶数）
    evalTower regroupRule g5K3dPlus10.val = ([], [], true) ∧
    evalTower carryDef g5K3dPlus10.val = ([[0, 9]], [[(0, 3)]], false) ∧
    -- 接第 10、11 段触核：原型走 3+3+5 切 [0,3,6,11]
    evalTower regroupRule g2Regroup11.val = ([[0, 3, 6, 11]], [[(0, 2), (0, 3), (0, 3)]], false) ∧
    -- 非共端跳空第 10 段脱核：原型按普通脱核截 [0,9]
    evalTower regroupRule g5K3dGapBreak10 = ([[0, 9]], [[(0, 3)]], false) ∧
    evalTower carryDef g5K3dGapBreak10 = ([[0, 9]], [[(0, 3)]], false) ∧
    -- 保序上移 +2 后第 10 段触核、第 11 段脱核：原型按普通脱核截 [0,10]，现行截 [0,9]
    evalTower regroupRule g5K3dShiftBreak11.val = ([[0, 10]], [[(0, 5)]], false) ∧
    evalTower carryDef g5K3dShiftBreak11.val = ([[0, 9]], [[(2, 5)]], false) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end G2_G5

/-! ## G4（性质：唯一占优、`MinThree`、`TopZeroUnique`、已确认块延拓稳定与第九段三块同时确认） -/

section G4

universe v
variable {P : Type v} [LinearOrder P]

/-- `firstRegroupSplit?` 成功时给出全部结构保证。 -/
theorem firstRegroupSplit_spec {xs : List (Seg P)} {s a b c : Nat}
    (h : firstRegroupSplit? xs s = some (a, b, c)) :
    ValidTriSplit (a + b + c) (a, b, c) ∧
    (Center.window? xs s (s + (a + b + c))).isSome = true ∧
    s + a + b + c ≤ xs.length ∧
    hasSeedIn xs s (s + a) = true ∧
    hasSeedIn xs (s + a) (s + a + b) = true ∧
    hasSeedIn xs (s + a + b) (s + a + b + c) = true ∧
    triHullsOverlap xs s a b c = true := by
  unfold firstRegroupSplit? at h
  obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some h
  split at hn
  · rename_i hw
    have hmem := List.mem_of_find?_eq_some hn
    have hpred := List.find?_some hn
    have hval := mem_validTriSplits.mp hmem
    have hsum : a + b + c = n := hval.1
    rw [← hsum] at hw hval
    obtain ⟨_, hlen, _⟩ := (window?_some_iff_bounds xs s (s + (a + b + c))).mp hw
    simp only [Bool.and_eq_true] at hpred
    exact ⟨hval, hw, by omega, hpred.1.1.1, hpred.1.1.2, hpred.1.2, hpred.2⟩
  · contradiction

/-- 状态机不变量：`.mid e2 e3` 与 `.last e3` 始终携带 `≥ 3` 长度界、总长界与 `hasSeedIn`。 -/
def RegroupState.Valid (xs : List (Seg P)) (i : Nat) : RegroupState → Prop
  | .fresh => True
  | .invalid => True
  | .mid e2 e3 =>
    i + 3 ≤ e2 ∧ e2 + 3 ≤ e3 ∧ e3 ≤ xs.length ∧
      hasSeedIn xs i e2 = true ∧ hasSeedIn xs e2 e3 = true
  | .last e3 =>
    i + 3 ≤ e3 ∧ e3 ≤ xs.length ∧ hasSeedIn xs i e3 = true

theorem stepRegroupState_valid (xs : List (Seg P)) {st : RegroupState} {cur next : Nat}
    (h : st.Valid xs cur) :
    (stepRegroupState xs st cur next).Valid xs next := by
  unfold stepRegroupState
  by_cases hguard : (!(decide (cur < next) && decide (next ≤ xs.length))) = true
  · simp [hguard, RegroupState.Valid]
  · simp only [hguard]
    cases st with
    | invalid => trivial
    | mid e2 e3 =>
      dsimp only
      by_cases heq : (next == e2) = true
      · simp only [heq, ↓reduceIte]
        have hne : next = e2 := beq_iff_eq.mp heq
        subst hne
        exact ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩
      · simp [heq, RegroupState.Valid]
    | last e3 =>
      dsimp only
      by_cases heq : (next == e3) = true <;> simp [heq, RegroupState.Valid]
    | fresh =>
      dsimp only
      cases hs : firstSeedFrom xs cur with
      | none => trivial
      | some s =>
        dsimp only
        cases hr : firstRegroupSplit? xs s with
        | none =>
          dsimp only
          by_cases hlt : s + extRun xs s < xs.length <;> simp [hlt, RegroupState.Valid]
        | some t =>
          rcases t with ⟨a, b, c⟩
          dsimp only
          by_cases heq : (next == s + a) = true
          · simp only [heq, ↓reduceIte]
            have hne : next = s + a := beq_iff_eq.mp heq
            subst hne
            obtain ⟨hval, _, hlen, _, hs2, hs3, _⟩ := firstRegroupSplit_spec hr
            dsimp only [ValidTriSplit] at hval
            exact ⟨by omega, by omega, hlen, hs2, hs3⟩
          · simp [heq, RegroupState.Valid]

theorem walkRegroupState_valid_append (xs : List (Seg P)) (st : RegroupState) (l : List Nat) (i : Nat) :
    (match l with | [] => st.Valid xs i | cur :: _ => st.Valid xs cur) →
    (walkRegroupState xs st (l ++ [i])).Valid xs i := by
  induction l generalizing st with
  | nil =>
    intro h
    simpa [walkRegroupState] using h
  | cons cur rest ih =>
    intro h
    cases rest with
    | nil =>
      simpa [walkRegroupState] using stepRegroupState_valid xs h
    | cons next tail =>
      simpa [walkRegroupState] using ih (stepRegroupState xs st cur next) (stepRegroupState_valid xs h)

theorem evalRegroupState_valid (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    (evalRegroupState xs past i).Valid xs i := by
  unfold evalRegroupState
  apply walkRegroupState_valid_append
  cases past.reverse <;> trivial

/-- 辅助：`regroupScore` 拆解为 `regroupClass`。 -/
theorem regroupScore_info {xs : List (Seg P)} {past : List Nat} {i j sc : Nat}
    (h : regroupScore xs past i j = some sc) :
    (regroupClass xs past i j = some 0 ∧ sc = 0) ∨
    (regroupClass xs past i j = some 1 ∧
      (sc = 1 ∨ (sc = 2 ∧ ∀ t < j, regroupClass xs past i t ≠ some 1))) := by
  unfold regroupScore at h
  split at h
  · rename_i hc
    right; refine ⟨hc, ?_⟩
    split at h
    · left; simpa using h.symm
    · right; constructor
      · simpa using h.symm
      · intro t ht hct
        have yes : ((List.range j).any fun q => regroupClass xs past i q == some 1) = true :=
          List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, by simp [← hct]⟩
        contradiction
  · left; exact ⟨by assumption, by simpa using h.symm⟩
  · contradiction

private theorem firstSeed_ge_local {xs : List (Seg P)} {i s : Nat}
    (h : firstSeedFrom xs i = some s) : i ≤ s := by
  obtain ⟨a, _, eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  omega

private theorem regroupClass_bounds {xs : List (Seg P)} {past : List Nat} {i j v : Nat}
    (h : regroupClass xs past i j = some v) : i < j ∧ j ≤ xs.length := by
  unfold regroupClass at h
  split at h
  · contradiction
  · rename_i hok
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hok
    exact ⟨hok.2, hok.1⟩

private theorem regroupClass_zero_unique {xs : List (Seg P)} {past : List Nat} {i j l : Nat}
    (a : regroupClass xs past i j = some 0) (b : regroupClass xs past i l = some 0) : j = l := by
  wlog le : j ≤ l generalizing j l
  · exact (this b a (by omega)).symm
  by_contra hne
  unfold regroupClass at a b
  split at a; · contradiction
  split at b; · contradiction
  cases hst : evalRegroupState xs past i with
  | invalid => simp [hst] at a
  | mid e2 e3 => simp [hst] at a
  | last e3 => simp [hst] at a
  | fresh =>
    simp only [hst] at a b
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at a
    | some s =>
      simp only [hs] at a b
      split at a; · contradiction
      split at b; · contradiction
      cases hr : firstRegroupSplit? xs s with
      | some t =>
        simp only [hr] at a
        split at a <;> contradiction
      | none =>
        simp only [hr] at a b
        split at a; · contradiction
        split at b; · contradiction
        cases hw1 : Center.window? xs s j with
        | none => simp [hw1] at a
        | some z1 =>
          cases hx1 : xs[j]? with
          | none => simp [hw1, hx1] at a
          | some v1 =>
            simp only [hw1, hx1] at a
            split at a
            · rename_i hnotext
              have hnotext' : ¬ z1.extendsWith v1 := of_decide_eq_true hnotext
              cases hw2 : Center.window? xs s l with
              | none => simp [hw2] at b
              | some z2 =>
                exact hnotext' (before_longer hw1 hw2 (by omega) hx1)
            · contradiction

private theorem regroupClass_upgraded_score {xs : List (Seg P)} {past : List Nat} {i j : Nat}
    (h : regroupClass xs past i j = some 1) :
    ∃ t, t ≤ j ∧ regroupClass xs past i t = some 1 ∧ regroupScore xs past i t = some 2 := by
  classical
  let S := fun t => regroupClass xs past i t = some 1
  have ex : ∃ t, S t := ⟨j, h⟩
  let t := Nat.find ex
  have ht : regroupClass xs past i t = some 1 := Nat.find_spec ex
  have no : ∀ l < t, ¬ S l := fun l hl => Nat.find_min ex hl
  refine ⟨t, Nat.find_min' ex h, ht, ?_⟩
  simp only [regroupScore, ht]
  have fail : ((List.range t).any fun l => regroupClass xs past i l == some 1) = false := by
    simpa [S] using no
  rw [fail]
  rfl

/-- G4(1)：原型满足规则级唯一占优（`DeterministicRule regroupRule`）。 -/
theorem regroup_det : DeterministicRule regroupRule.{v} := by
  intro A inst k xs p i
  apply det_at
  intro j l h g
  obtain ⟨a, ha, ij, bj, maxj⟩ := pref_info _ h
  obtain ⟨b, hb, il, bl, maxl⟩ := pref_info _ g
  have mj := ranked_mem regroupRule ij bj ha
  have ml := ranked_mem regroupRule il bl hb
  have same : a = b := Nat.le_antisymm (maxl _ mj) (maxj _ ml)
  subst b
  change regroupScore xs p i j = some a at ha
  change regroupScore xs p i l = some a at hb
  rcases regroupScore_info ha with ⟨cj, rfl⟩ | ⟨cj, aa⟩
  · rcases regroupScore_info hb with ⟨cl, _⟩ | ⟨_, _⟩
    · exact regroupClass_zero_unique cj cl
    · omega
  · rcases regroupScore_info hb with ⟨_, _⟩ | ⟨cl, bb⟩
    · omega
    · rcases aa with rfl | ⟨rfl, nj⟩
      · obtain ⟨t, _, ct, st⟩ := regroupClass_upgraded_score cj
        have ⟨it, bt⟩ := regroupClass_bounds ct
        have h2 : (t, 2) ∈ regroupRule.ends k xs p i := ranked_mem regroupRule it bt st
        exact False.elim (by have := maxj _ h2; omega)
      · rcases bb with bad | ⟨_, nl⟩
        · omega
        · by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hj | hl
          · exact nl _ hj cj
          · exact nj _ hl cl

/-- G4(2)：原型满足三段下界（`MinThree regroupRule`）。 -/
theorem regroup_minThree : MinThree regroupRule.{v} := by
  intro A inst k xs past i j sc h
  change regroupScore xs past i j = some sc at h
  have hcls : ∃ v, regroupClass xs past i j = some v := by
    rcases regroupScore_info h with ⟨hc, _⟩ | ⟨hc, _⟩
    · exact ⟨0, hc⟩
    · exact ⟨1, hc⟩
  obtain ⟨v, hc⟩ := hcls
  have hval := evalRegroupState_valid xs past i
  unfold regroupClass at hc
  split at hc; · contradiction
  cases hst : evalRegroupState xs past i with
  | invalid => simp [hst] at hc
  | mid e2 e3 =>
    rw [hst] at hval
    simp only [hst] at hc
    split at hc
    · rename_i heq; have hje : j = e2 := beq_iff_eq.mp heq; subst hje; exact hval.1
    · contradiction
  | last e3 =>
    rw [hst] at hval
    simp only [hst] at hc
    split at hc
    · rename_i heq; have hje : j = e3 := beq_iff_eq.mp heq; subst hje; exact hval.1
    · contradiction
  | fresh =>
    simp only [hst] at hc
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at hc
    | some s =>
      simp only [hs] at hc
      split at hc
      · contradiction
      · rename_i hge
        have his : i ≤ s := firstSeed_ge_local hs
        omega

/-- G4(3)：由 `regroup_det` 与 `regroup_minThree`，`TopZeroUnique` 直接随之成立。 -/
theorem regroup_topZeroUnique (dir : CoarseDirPolicy) (base : AltSeq P) :
    TopZeroUnique regroupRule.{v} dir base :=
  PreTower.TopZero.z3 regroup_det (regroup_minThree (A := P))

/-- G4(4a)：五项接口律之 `contracts`（合法边界）。 -/
theorem regroup_contracts (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(regroupRule.rank k xs past i j).isSome || decide (i < j ∧ j ≤ xs.length)) = true := by
  cases hr : regroupRule.rank k xs past i j with
  | none => rfl
  | some sc =>
    change regroupScore xs past i j = some sc at hr
    have hb : i < j ∧ j ≤ xs.length := by
      rcases regroupScore_info hr with ⟨hc, _⟩ | ⟨hc, _⟩
      · exact regroupClass_bounds hc
      · exact regroupClass_bounds hc
    simp [hb]

private theorem firstSeedFrom_window {xs : List (Seg P)} {i s : Nat}
    (h : firstSeedFrom xs i = some s) : (Center.window? xs s (s + 3)).isSome = true := by
  exact List.find?_some (p := fun n => (Center.window? xs n (n + 3)).isSome) h

private theorem list_any_congr_local {α : Type _} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem list_find?_congr_local {α : Type _} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.find?_cons, h a (by simp)]
    cases q a <;> [exact ih (fun x hx => h x (by simp [hx])); rfl]

private theorem window_start_local {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (h : Center.window? xs i j = some z) : z.start = i := by
  unfold Center.window? at h
  repeat' (first | split at h | contradiction)
  simp at h
  subst z
  rfl

/-- G4(4b)：五项接口律之 `seeded`（合法块必含成核三段）。 -/
theorem regroup_seeded (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(regroupRule.rank k xs past i j).isSome ||
      (decide (i + 3 ≤ j) && (List.range (j - i - 2)).any (fun n => Center.CanSeedCenter xs (i + n)))) = true := by
  cases hr : regroupRule.rank k xs past i j with
  | none => rfl
  | some sc =>
    simp only [Option.isSome_some, Bool.not_true, Bool.false_or]
    have hmin : i + 3 ≤ j := regroup_minThree k xs past i j sc hr
    change regroupScore xs past i j = some sc at hr
    have hcls : ∃ v, regroupClass xs past i j = some v := by
      rcases regroupScore_info hr with ⟨hc, _⟩ | ⟨hc, _⟩
      · exact ⟨0, hc⟩
      · exact ⟨1, hc⟩
    obtain ⟨v, hc⟩ := hcls
    have hval := evalRegroupState_valid xs past i
    suffices hhas : hasSeedIn xs i j = true by
      unfold hasSeedIn at hhas; exact hhas
    unfold regroupClass at hc
    split at hc; · contradiction
    cases hst : evalRegroupState xs past i with
    | invalid => simp [hst] at hc
    | mid e2 e3 =>
      rw [hst] at hval; simp only [hst] at hc
      split at hc
      · rename_i heq; have hje : j = e2 := beq_iff_eq.mp heq; subst hje; exact hval.2.2.2.1
      · contradiction
    | last e3 =>
      rw [hst] at hval; simp only [hst] at hc
      split at hc
      · rename_i heq; have hje : j = e3 := beq_iff_eq.mp heq; subst hje; exact hval.2.2
      · contradiction
    | fresh =>
      simp only [hst] at hc
      cases hs : firstSeedFrom xs i with
      | none => simp [hs] at hc
      | some s =>
        simp only [hs] at hc
        split at hc; · contradiction
        rename_i hge
        have his : i ≤ s := firstSeed_ge_local hs
        have hws : (Center.window? xs s (s + 3)).isSome = true := firstSeedFrom_window hs
        have hcs : Center.CanSeedCenter xs s = true := (window?_three_iff_canSeedCenter xs s).mp hws
        exact (hasSeedIn_eq_true_iff xs i j).mpr ⟨s, his, by omega, hcs⟩

/-! ### 前缀不变性引理与「已确认块延拓稳定」 -/

private theorem extract_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {l r : Nat} (hr : r ≤ xs.length) :
    ys.extract l r = xs.extract l r := by
  have hpre : xs <+: ys := List.isPrefixOf_iff_prefix.mp hp
  obtain ⟨t, rfl⟩ := hpre
  simp only [List.extract]
  by_cases hl : l ≤ xs.length
  · rw [List.drop_append_of_le_length hl, List.take_append_of_le_length (by simp; omega)]
  · have hrl : r - l = 0 := by omega
    simp [hrl]

private theorem getElem?_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {k : Nat} (hk : k < xs.length) :
    ys[k]? = xs[k]? := by
  obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.mp hp
  exact List.getElem?_append_left hk

private theorem length_le_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true) :
    xs.length ≤ ys.length :=
  (List.isPrefixOf_iff_prefix.mp hp).length_le

private theorem window?_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {i j : Nat} (hj : j ≤ xs.length) :
    Center.window? ys i j = Center.window? xs i j := by
  have hlen := length_le_of_prefix hp
  unfold Center.window?
  simp only [show ¬ (j > ys.length) by omega, show ¬ (j > xs.length) by omega, ↓reduceIte,
    extract_of_prefix hp hj]

private theorem canSeedCenter_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {k : Nat} (hk : k + 3 ≤ xs.length) :
    Center.CanSeedCenter ys k = Center.CanSeedCenter xs k := by
  unfold Center.CanSeedCenter
  rw [getElem?_of_prefix hp (by omega), getElem?_of_prefix hp (by omega),
      getElem?_of_prefix hp (by omega)]

private theorem hasSeedIn_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {l r : Nat} (hr : r ≤ xs.length) :
    hasSeedIn ys l r = hasSeedIn xs l r := by
  unfold hasSeedIn
  by_cases hlr : l + 3 ≤ r
  · simp only [hlr, decide_true, Bool.true_and]
    apply list_any_congr_local
    intro d hd
    have hdl : d < r - l - 2 := List.mem_range.mp hd
    exact canSeedCenter_of_prefix hp (by omega)
  · simp [hlr]

private theorem coarsen_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {i j : Nat} (hj : j ≤ xs.length) (dir : CoarseDirPolicy) :
    BlockRule.coarsen ys i j dir = BlockRule.coarsen xs i j dir := by
  have hlen := length_le_of_prefix hp
  unfold BlockRule.coarsen
  by_cases hij : i < j
  · simp only [hij, hj, show j ≤ ys.length by omega, and_self, ↓reduceIte,
      extract_of_prefix hp hj]
  · simp [hij]

private theorem triHullsOverlap_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {i a b c : Nat} (hr : i + a + b + c ≤ xs.length) :
    triHullsOverlap ys i a b c = triHullsOverlap xs i a b c := by
  unfold triHullsOverlap
  dsimp only
  rw [coarsen_of_prefix hp (by omega), coarsen_of_prefix hp (by omega), coarsen_of_prefix hp hr]

private theorem find?_map_range_eq_some_iff (m i s : Nat) (p : Nat → Bool) :
    ((List.range m).map (i + ·)).find? p = some s ↔
      i ≤ s ∧ s < i + m ∧ p s = true ∧ ∀ k, i ≤ k → k < s → p k = false := by
  induction m generalizing s with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.find?_nil, reduceCtorEq, Nat.add_zero, false_iff]
    omega
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.find?_append]
    cases hf : ((List.range m).map (i + ·)).find? p with
    | some r =>
      have ⟨hir, hrm, hpr, hminr⟩ := (ih r).mp hf
      simp only [Option.some_or, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨hir, by omega, hpr, hminr⟩
      · rintro ⟨his, _, hps, hmins⟩
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have := hmins r hir hlt; rw [hpr] at this; contradiction
        · have := hminr s his hgt; rw [hps] at this; contradiction
    | none =>
      have hnone : ∀ k, i ≤ k → k < i + m → p k = false := by
        intro k hk1 hk2
        exact Bool.eq_false_iff.mpr fun ht => by
          have hmem : k ∈ (List.range m).map (i + ·) :=
            List.mem_map.mpr ⟨k - i, List.mem_range.mpr (by omega), by omega⟩
          have := List.find?_eq_none.mp hf k hmem
          rw [ht] at this; contradiction
      simp only [Option.none_or, List.map_cons, List.map_nil, List.find?_cons, List.find?_nil]
      cases hpm : p (i + m) with
      | false =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨his, hsm, hps, _⟩
        by_cases hlt : s < i + m
        · have := hnone s his hlt; rw [hps] at this; contradiction
        · have heq : s = i + m := by omega
          rw [heq, hpm] at hps; contradiction
      | true =>
        simp only [Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨by omega, by omega, hpm, hnone⟩
        · rintro ⟨his, hsm, hps, _⟩
          by_contra hne
          have hlt : s < i + m := by omega
          have := hnone s his hlt; rw [hps] at this; contradiction

private theorem range_findSome?_eq_some_iff {α : Type _} (m : Nat) (f : Nat → Option α) (x : α) :
    (List.range m).findSome? f = some x ↔
      ∃ n < m, f n = some x ∧ ∀ k < n, f k = none := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.findSome?_append]
    cases hf : (List.range m).findSome? f with
    | some y =>
      obtain ⟨n, hnm, hfn, hmin⟩ := (ih y).mp hf
      simp only [Option.some_or, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨n, by omega, hfn, hmin⟩
      · rintro ⟨n', _, hfn', hmin'⟩
        by_cases heq : n = n'
        · subst heq; rw [hfn] at hfn'; exact Option.some.inj hfn'
        · rcases Nat.lt_or_gt_of_ne heq with hlt | hgt
          · have := hmin' n hlt; rw [hfn] at this; contradiction
          · have := hmin n' hgt; rw [hfn'] at this; contradiction
    | none =>
      have hnone : ∀ k < m, f k = none := fun k hk =>
        List.findSome?_eq_none_iff.mp hf k (List.mem_range.mpr hk)
      simp only [Option.none_or, List.findSome?_cons, List.findSome?_nil]
      cases hfm : f m with
      | none =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨n, hnm, hfn, _⟩
        by_cases hlt : n < m
        · have := hnone n hlt; rw [hfn] at this; contradiction
        · have heq : n = m := by omega
          rw [heq, hfm] at hfn; contradiction
      | some y =>
        simp only [Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨m, by omega, hfm, hnone⟩
        · rintro ⟨n, hnm, hfn, _⟩
          by_cases hlt : n < m
          · have := hnone n hlt; rw [hfn] at this; contradiction
          · have heq : n = m := by omega
            rw [heq, hfm] at hfn; exact Option.some.inj hfn

private theorem firstSeedFrom_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {i s : Nat} (hs : firstSeedFrom xs i = some s) :
    firstSeedFrom ys i = some s := by
  have hlen := length_le_of_prefix hp
  unfold firstSeedFrom at hs ⊢
  rw [find?_map_range_eq_some_iff] at hs ⊢
  obtain ⟨his, hsm, hws, hmin⟩ := hs
  obtain ⟨_, hs3, _⟩ := (window?_some_iff_bounds xs s (s + 3)).mp hws
  refine ⟨his, by omega, ?_, ?_⟩
  · rwa [window?_of_prefix hp hs3]
  · intro k hk1 hk2
    rw [window?_of_prefix hp (by omega)]
    exact hmin k hk1 hk2

private theorem takeWhile_append_of_lt {α : Type _} (p : α → Bool) (l r : List α)
    (hlt : (l.takeWhile p).length < l.length) :
    (l ++ r).takeWhile p = l.takeWhile p := by
  induction l with
  | nil => simp at hlt
  | cons a tail ih =>
    simp only [List.cons_append, List.takeWhile_cons]
    cases hpa : p a with
    | false => simp
    | true =>
      simp only [List.takeWhile_cons, hpa, ↓reduceIte, List.length_cons] at hlt ⊢
      congr 1
      exact ih (by omega)

private theorem takeWhile_length_ge_of_forall {α : Type _} (p : α → Bool) (l : List α) (k : Nat)
    (hk : k ≤ l.length) (hall : ∀ m (hm : m < k), p (l[m]'(by omega)) = true) :
    k ≤ (l.takeWhile p).length := by
  induction l generalizing k with
  | nil => simp at hk; omega
  | cons a tail ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      have h0 : p a = true := by simpa using hall 0 (by omega)
      simp only [List.takeWhile_cons, h0, ↓reduceIte, List.length_cons]
      have hsub := ih k' (by simp at hk; omega) (fun m hm => by
        have := hall (m + 1) (by omega)
        simpa using this)
      omega

private theorem takeWhile_length_le_of_false {α : Type _} (p : α → Bool) (l : List α) {m : Nat}
    (hm : m < l.length) (hf : p (l[m]'hm) = false) :
    (l.takeWhile p).length ≤ m := by
  induction l generalizing m with
  | nil => simp at hm
  | cons a tail ih =>
    cases m with
    | zero =>
      simp only [List.getElem_cons_zero] at hf
      simp [hf]
    | succ m' =>
      simp only [List.getElem_cons_succ] at hf
      simp only [List.takeWhile_cons]
      cases hpa : p a with
      | false => simp
      | true =>
        simp only [↓reduceIte, List.length_cons]
        have hsub := ih (m := m') (by simp at hm; omega) hf
        omega

private theorem le_extRun_of_window? {xs : List (Seg P)} {s n : Nat}
    (hw : (Center.window? xs s (s + n)).isSome = true) :
    n ≤ extRun xs s := by
  obtain ⟨h3, hlen, hseed, hext⟩ := (window?_some_iff_bounds xs s (s + n)).mp hw
  have hd : 3 ≤ (xs.drop s).length := by simp; omega
  unfold extRun
  cases hdrop : xs.drop s with
  | nil => simp [hdrop] at hd
  | cons a rest1 =>
    cases rest1 with
    | nil => simp [hdrop] at hd
    | cons b rest2 =>
      cases rest2 with
      | nil => simp [hdrop] at hd
      | cons c tail =>
        have ha : a = xs[s]'(by omega) := by
          have h0 := congrArg (fun l => l[0]?) hdrop
          simp [List.getElem?_drop, List.getElem?_eq_getElem (show s < xs.length by omega)] at h0
          exact h0.symm
        have hb : b = xs[s + 1]'(by omega) := by
          have h1 := congrArg (fun l => l[1]?) hdrop
          simp [List.getElem?_drop, List.getElem?_eq_getElem (show s + 1 < xs.length by omega)] at h1
          exact h1.symm
        have hc : c = xs[s + 2]'(by omega) := by
          have h2 := congrArg (fun l => l[2]?) hdrop
          simp [List.getElem?_drop, List.getElem?_eq_getElem (show s + 2 < xs.length by omega)] at h2
          exact h2.symm
        have hseed' : (seedBounds a b c).1 ≤ (seedBounds a b c).2 := by rwa [ha, hb, hc]
        simp only [hseed', ↓reduceDIte]
        have htail_len : tail.length = xs.length - s - 3 := by
          have hl := congrArg List.length hdrop
          simp at hl; omega
        have htw := takeWhile_length_ge_of_forall
          (fun seg => decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed'⟩ seg.range))
          tail (n - 3) (by omega) (fun m hm => by
            have hget : tail[m]'(by omega) = xs[s + 3 + m]'(by omega) := by
              have hm' := congrArg (fun l => l[m + 3]?) hdrop
              simp only [List.getElem?_drop, List.getElem?_cons_succ] at hm'
              have hidx : s + (m + 3) = s + 3 + m := by omega
              rw [hidx, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hm'
              exact Option.some.inj hm'.symm
            rw [hget]
            exact decide_eq_true (by simpa only [ha, hb, hc] using hext (s + 3 + m) (by omega) (by omega)))
        omega

private theorem extRun_le_of_not_overlaps {xs : List (Seg P)} {s k : Nat} {z : Center P} {v : Seg P}
    (hw : Center.window? xs s (s + 3) = some z)
    (hk : s + 3 ≤ k) (hv : xs[k]? = some v) (hno : ¬ overlaps z.core v.range) :
    s + extRun xs s ≤ k := by
  have hklt : k < xs.length := by
    by_contra hge
    have hnone := List.getElem?_eq_none (by omega : xs.length ≤ k)
    rw [hnone] at hv; contradiction
  obtain ⟨_, hlen3, _⟩ := win_fields hw
  have hxs3 : xs.extract s (s + 3) = [z.a, z.b, z.c] := by
    have he := (win_fields hw).1
    have hl : (xs.extract s (s + 3)).length = 3 := by rw [length_extract_eq]; omega
    rw [he] at hl
    cases hmore : z.more with
    | nil => simpa [Center.cover, hmore] using he
    | cons _ _ => simp [Center.cover, hmore] at hl
  have hd : 3 ≤ (xs.drop s).length := by simp; omega
  unfold extRun
  cases hdrop : xs.drop s with
  | nil => simp [hdrop] at hd
  | cons a rest1 =>
    cases rest1 with
    | nil => simp [hdrop] at hd
    | cons b rest2 =>
      cases rest2 with
      | nil => simp [hdrop] at hd
      | cons c tail =>
        have ha : a = z.a := by
          have h1 := congrArg (fun l => l[0]?) hdrop
          have h2 := congrArg (fun l => l[0]?) hxs3
          simp [List.getElem?_drop, List.extract] at h1 h2
          exact Option.some.inj (h1.symm.trans h2)
        have hb : b = z.b := by
          have h1 := congrArg (fun l => l[1]?) hdrop
          have h2 := congrArg (fun l => l[1]?) hxs3
          simp [List.getElem?_drop, List.extract] at h1 h2
          exact Option.some.inj (h1.symm.trans h2)
        have hc : c = z.c := by
          have h1 := congrArg (fun l => l[2]?) hdrop
          have h2 := congrArg (fun l => l[2]?) hxs3
          simp [List.getElem?_drop, List.extract] at h1 h2
          exact Option.some.inj (h1.symm.trans h2)
        subst ha; subst hb; subst hc
        simp only [z.seed, ↓reduceDIte]
        have htail_len : tail.length = xs.length - s - 3 := by
          have hl := congrArg List.length hdrop
          simp at hl; omega
        have hm_lt : k - (s + 3) < tail.length := by omega
        have hget : tail[k - (s + 3)]'hm_lt = v := by
          have hm' := congrArg (fun l => l[(k - (s + 3)) + 3]?) hdrop
          simp only [List.getElem?_drop, List.getElem?_cons_succ] at hm'
          have hidx : s + (k - (s + 3) + 3) = k := by omega
          rw [hidx, hv, List.getElem?_eq_getElem hm_lt] at hm'
          exact Option.some.inj hm'.symm
        have hf : decide (overlaps z.core (tail[k - (s + 3)]'hm_lt).range) = false := by
          rw [hget]; exact decide_eq_false hno
        have hle := takeWhile_length_le_of_false
          (fun seg => decide (overlaps z.core seg.range)) tail hm_lt hf
        change s + (3 + (tail.takeWhile (fun seg => decide (overlaps z.core seg.range))).length) ≤ k
        omega

private theorem extRun_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {s : Nat} (hws : (Center.window? xs s (s + 3)).isSome = true)
    (hlt : s + extRun xs s < xs.length) :
    extRun ys s = extRun xs s := by
  obtain ⟨rest, rfl⟩ := List.isPrefixOf_iff_prefix.mp hp
  obtain ⟨_, hs3, _⟩ := (window?_some_iff_bounds xs s (s + 3)).mp hws
  have hd : 3 ≤ (xs.drop s).length := by simp; omega
  unfold extRun at hlt ⊢
  rw [List.drop_append_of_le_length (by omega)]
  cases hdrop : xs.drop s with
  | nil => simp [hdrop] at hd
  | cons a rest1 =>
    cases rest1 with
    | nil => simp [hdrop] at hd
    | cons b rest2 =>
      cases rest2 with
      | nil => simp [hdrop] at hd
      | cons c tail =>
        simp only [hdrop, List.cons_append] at hlt ⊢
        split at hlt
        · rename_i hseed
          simp only [hseed, ↓reduceDIte]
          have htail_len : tail.length = xs.length - s - 3 := by
            have hl := congrArg List.length hdrop; simp at hl; omega
          have hlt_tw : (tail.takeWhile (fun seg => decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ seg.range))).length < tail.length := by
            omega
          rw [takeWhile_append_of_lt _ tail rest hlt_tw]
        · rename_i hnoseed
          simp only [hnoseed, ↓reduceDIte]

private theorem firstRegroupSplit_of_prefix_some {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {s a b c : Nat} (hr : firstRegroupSplit? xs s = some (a, b, c)) :
    firstRegroupSplit? ys s = some (a, b, c) := by
  have hlen := length_le_of_prefix hp
  unfold firstRegroupSplit? at hr ⊢
  rw [range_findSome?_eq_some_iff] at hr ⊢
  obtain ⟨n, hnm, hfn, hmin⟩ := hr
  have hsn : s + n ≤ xs.length := by
    split at hfn
    · rename_i hw
      exact ((window?_some_iff_bounds xs s (s + n)).mp hw).2.1
    · contradiction
  have hf_eq : ∀ k ≤ n,
      (if (Center.window? ys s (s + k)).isSome then
        (validTriSplits k).find? fun (a, b, c) =>
          hasSeedIn ys s (s + a) && hasSeedIn ys (s + a) (s + a + b) &&
          hasSeedIn ys (s + a + b) (s + a + b + c) && triHullsOverlap ys s a b c
      else none) =
      (if (Center.window? xs s (s + k)).isSome then
        (validTriSplits k).find? fun (a, b, c) =>
          hasSeedIn xs s (s + a) && hasSeedIn xs (s + a) (s + a + b) &&
          hasSeedIn xs (s + a + b) (s + a + b + c) && triHullsOverlap xs s a b c
      else none) := by
    intro k hk
    rw [window?_of_prefix hp (by omega)]
    split
    · apply list_find?_congr_local
      intro t ht
      rcases t with ⟨a', b', c'⟩
      dsimp only
      have hsum : a' + b' + c' = k := (mem_validTriSplits.mp ht).1
      rw [hasSeedIn_of_prefix hp (by omega), hasSeedIn_of_prefix hp (by omega),
          hasSeedIn_of_prefix hp (by omega), triHullsOverlap_of_prefix hp (by omega)]
    · rfl
  refine ⟨n, by omega, ?_, ?_⟩
  · rw [hf_eq n (le_refl n)]; exact hfn
  · intro k hk; rw [hf_eq k (Nat.le_of_lt hk)]; exact hmin k hk

private theorem firstRegroupSplit_of_prefix_none {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {s : Nat} (hws : (Center.window? xs s (s + 3)).isSome = true)
    (hlt : s + extRun xs s < xs.length)
    (hr : firstRegroupSplit? xs s = none) :
    firstRegroupSplit? ys s = none := by
  have hext_eq := extRun_of_prefix hp hws hlt
  unfold firstRegroupSplit? at hr ⊢
  rw [List.findSome?_eq_none_iff] at hr ⊢
  intro n hn
  split
  · rename_i hw
    have hle : n ≤ extRun ys s := le_extRun_of_window? hw
    rw [hext_eq] at hle
    have hsn : s + n < xs.length := by omega
    have hprev := hr n (List.mem_range.mpr (by omega))
    rw [window?_of_prefix hp (by omega)] at hw
    simp only [hw, ↓reduceIte] at hprev
    have hcongr :
        ((validTriSplits n).find? fun (a, b, c) =>
          hasSeedIn ys s (s + a) && hasSeedIn ys (s + a) (s + a + b) &&
          hasSeedIn ys (s + a + b) (s + a + b + c) && triHullsOverlap ys s a b c) =
        ((validTriSplits n).find? fun (a, b, c) =>
          hasSeedIn xs s (s + a) && hasSeedIn xs (s + a) (s + a + b) &&
          hasSeedIn xs (s + a + b) (s + a + b + c) && triHullsOverlap xs s a b c) := by
      apply list_find?_congr_local
      intro t ht
      rcases t with ⟨a', b', c'⟩
      dsimp only
      have hsum : a' + b' + c' = n := (mem_validTriSplits.mp ht).1
      rw [hasSeedIn_of_prefix hp (by omega), hasSeedIn_of_prefix hp (by omega),
          hasSeedIn_of_prefix hp (by omega), triHullsOverlap_of_prefix hp (by omega)]
    rw [hcongr]
    exact hprev
  · rfl

private theorem stepRegroupState_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {st : RegroupState} {cur next : Nat}
    (hne : stepRegroupState xs st cur next ≠ .invalid) :
    stepRegroupState ys st cur next = stepRegroupState xs st cur next := by
  have hlen := length_le_of_prefix hp
  unfold stepRegroupState at hne ⊢
  split at hne
  · exact (hne rfl).elim
  · rename_i hok
    have hok' : cur < next ∧ next ≤ xs.length := by
      simpa only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
        not_not] using hok
    have h1 : decide (cur < next) = true := decide_eq_true hok'.1
    have h2 : decide (next ≤ ys.length) = true := decide_eq_true (by omega)
    have hok_ys : (!(decide (cur < next) && decide (next ≤ ys.length))) = false := by
      rw [h1, h2]; rfl
    simp only [hok_ys, hok, Bool.false_eq_true, ↓reduceIte]
    cases st with
    | invalid => exact (hne rfl).elim
    | mid e2 e3 => rfl
    | last e3 => rfl
    | fresh =>
      dsimp only at hne ⊢
      cases hs : firstSeedFrom xs cur with
      | none => rw [hs] at hne; exact (hne rfl).elim
      | some s =>
        simp only [hs] at hne
        have hs_ys := firstSeedFrom_of_prefix hp hs
        rw [hs_ys]
        dsimp only
        cases hr : firstRegroupSplit? xs s with
        | some t =>
          rcases t with ⟨a, b, c⟩
          rw [firstRegroupSplit_of_prefix_some hp hr]
        | none =>
          simp only [hr] at hne
          split at hne
          · rename_i hlt
            have hws : (Center.window? xs s (s + 3)).isSome = true := firstSeedFrom_window hs
            rw [firstRegroupSplit_of_prefix_none hp hws hlt hr]
            have hext_eq := extRun_of_prefix hp hws hlt
            have hlt_ys : s + extRun ys s < ys.length := by omega
            simp [hlt, hlt_ys]
          · exact (hne rfl).elim

private theorem walkRegroupState_invalid (xs : List (Seg P)) (ms : List Nat) :
    walkRegroupState xs .invalid ms = .invalid := by
  induction ms with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      unfold walkRegroupState
      have hinv : stepRegroupState xs .invalid a b = .invalid := by
        unfold stepRegroupState; split <;> rfl
      rw [hinv]
      exact ih

private theorem walkRegroupState_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    (st : RegroupState) (ms : List Nat)
    (hne : walkRegroupState xs st ms ≠ .invalid) :
    walkRegroupState ys st ms = walkRegroupState xs st ms := by
  induction ms generalizing st with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      unfold walkRegroupState at hne ⊢
      have hstep_ne : stepRegroupState xs st a b ≠ .invalid := by
        intro hbad
        rw [hbad, walkRegroupState_invalid] at hne
        exact hne rfl
      rw [stepRegroupState_of_prefix hp hstep_ne]
      exact ih (stepRegroupState xs st a b) hne

/-- 状态机前缀稳定性：任意非 `.invalid` 状态在前缀延拓 `xs <+: ys` 下保持不变。 -/
theorem evalRegroupState_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    (past : List Nat) (i : Nat)
    (hne : evalRegroupState xs past i ≠ .invalid) :
    evalRegroupState ys past i = evalRegroupState xs past i :=
  walkRegroupState_of_prefix hp .fresh (past.reverse ++ [i]) hne

private theorem earlyTimingPullback_breaks_core {xs : List (Seg P)} {s j : Nat}
    (hj : j ≤ xs.length) (he : earlyTimingPullback xs s j = true) :
    s + extRun xs s < xs.length := by
  unfold earlyTimingPullback at he
  simp only [List.any_eq_true, List.mem_range] at he
  obtain ⟨extra, _, hex⟩ := he
  cases hw : Center.window? (xs.take j) s (s + 3 + extra) with
  | none => simp [hw] at hex
  | some z =>
    simp only [hw] at hex
    cases hdep : (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)) with
    | none => simp [hdep] at hex
    | some k =>
      have hthird : z.thirdAt .up (xs.take j) k = true ∨ z.thirdAt .down (xs.take j) k = true := by
        cases h1 : z.departureIndex? .up (xs.take j) with
        | some k1 =>
          simp only [h1] at hdep
          have hk1 : k1 = k := Option.some.inj hdep
          subst hk1
          unfold Center.departureIndex? at h1
          exact Or.inl (List.find?_some h1)
        | none =>
          simp only [h1] at hdep
          unfold Center.departureIndex? at hdep
          exact Or.inr (List.find?_some hdep)
      have hstart : z.start = s := window_start_local hw
      have hw3 : ∃ z3, Center.window? xs s (s + 3) = some z3 ∧ z3.core = z.core := by
        obtain ⟨_, _, hlj⟩ := win_fields hw
        have hw_xs : Center.window? xs s (s + 3 + extra) = some z := by
          have hpre_take : (xs.take j).isPrefixOf xs = true :=
            List.isPrefixOf_iff_prefix.mpr (List.take_prefix j xs)
          rwa [window?_of_prefix hpre_take hlj]
        have hws3 : (Center.window? xs s (s + 3)).isSome = true :=
          window?_prefix (s + 3) (by rw [hw_xs]; rfl) (le_refl _) (by omega)
        obtain ⟨z3, hz3⟩ := Option.isSome_iff_exists.mp hws3
        refine ⟨z3, hz3, ?_⟩
        obtain ⟨e3, _, _⟩ := win_fields hz3
        obtain ⟨ez, _, _⟩ := win_fields hw_xs
        have hpref : xs.extract s (s + 3) <+: xs.extract s (s + 3 + extra) := by
          have h1 : xs.extract s (s + 3) = (xs.drop s).take 3 := by
            simp [List.extract]
          have h2 : xs.extract s (s + 3 + extra) = (xs.drop s).take (3 + extra) := by
            simp [List.extract, Nat.add_assoc]
          rw [h1, h2]
          exact List.take_prefix_take_left (l := xs.drop s) (show 3 ≤ 3 + extra by omega)
        rw [e3, ez] at hpref
        rcases hpref with ⟨t, ht⟩
        simp [Center.cover] at ht
        obtain ⟨ha, hb, hc, _⟩ := ht
        cases z3; cases z; simp_all [Center.core]
      obtain ⟨z3, hz3, hcore_eq⟩ := hw3
      have hbreak : ∃ back : Seg P, (xs.take j)[k + 1]? = some back ∧ ¬ overlaps z.core back.range ∧ s + 3 ≤ k := by
        rcases hthird with htu | htd
        · unfold Center.thirdAt Center.firstShapeIndex? at htu
          obtain ⟨hk3, hsh⟩ := Bool.and_eq_true_iff.mp htu
          have hk3' : s + 3 ≤ k := by have := of_decide_eq_true hk3; omega
          have hshape : z.thirdShapeAt .up (xs.take j) k = true := List.find?_some (beq_iff_eq.mp hsh)
          unfold Center.thirdShapeAt at hshape
          have h2 := (Bool.and_eq_true_iff.mp hshape).2
          cases hl : (xs.take j)[k]? with
          | none => simp [hl] at h2
          | some leave =>
            cases hb : (xs.take j)[k + 1]? with
            | none => simp [hl, hb] at h2
            | some back =>
              have h2' : (((k + 1 == z.stop) || ((k == z.stop) && decide (z.leavesUp leave))) &&
                  decide (z.thirdBuyEvent leave back)) = true := by
                simpa only [hl, hb] using h2
              have hbuy : z.thirdBuyEvent leave back := of_decide_eq_true (Bool.and_eq_true_iff.mp h2').2
              have hno : ¬ overlaps z.core back.range := by
                intro hov
                have h1 := (overlaps_iff.mp hov).2
                exact not_lt_of_ge h1 hbuy.2.2
              exact ⟨back, rfl, hno, hk3'⟩
        · unfold Center.thirdAt Center.firstShapeIndex? at htd
          obtain ⟨hk3, hsh⟩ := Bool.and_eq_true_iff.mp htd
          have hk3' : s + 3 ≤ k := by have := of_decide_eq_true hk3; omega
          have hshape : z.thirdShapeAt .down (xs.take j) k = true := List.find?_some (beq_iff_eq.mp hsh)
          unfold Center.thirdShapeAt at hshape
          have h2 := (Bool.and_eq_true_iff.mp hshape).2
          cases hl : (xs.take j)[k]? with
          | none => simp [hl] at h2
          | some leave =>
            cases hb : (xs.take j)[k + 1]? with
            | none => simp [hl, hb] at h2
            | some back =>
              have h2' : (((k + 1 == z.stop) || ((k == z.stop) && decide (z.leavesDown leave))) &&
                  decide (z.thirdSellEvent leave back)) = true := by
                simpa only [hl, hb] using h2
              have hsell : z.thirdSellEvent leave back := of_decide_eq_true (Bool.and_eq_true_iff.mp h2').2
              have hno : ¬ overlaps z.core back.range := by
                intro hov
                have h1 := (overlaps_iff.mp hov).1
                exact not_lt_of_ge h1 hsell.2.2
              exact ⟨back, rfl, hno, hk3'⟩
      obtain ⟨back, hbk, hno, hk3'⟩ := hbreak
      have hk1_lt : k + 1 < (xs.take j).length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hbk; contradiction
      have hk1_j : k + 1 < j := by simp [List.length_take] at hk1_lt; omega
      have hxs_k1 : xs[k + 1]? = some back := by
        rwa [List.getElem?_take_of_lt hk1_j] at hbk
      have hle := extRun_le_of_not_overlaps hz3 (by omega) hxs_k1 (hcore_eq ▸ hno)
      omega

private theorem earlyTimingPullback_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {s j : Nat} (hj : j ≤ xs.length) :
    earlyTimingPullback ys s j = earlyTimingPullback xs s j := by
  obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.mp hp
  unfold earlyTimingPullback
  simp [List.take_append_of_le_length hj]

private theorem regroupScore_le_two {xs : List (Seg P)} {past : List Nat} {i j sc : Nat}
    (h : regroupScore xs past i j = some sc) : sc ≤ 2 := by
  rcases regroupScore_info h with ⟨_, rfl⟩ | ⟨_, h1 | ⟨rfl, _⟩⟩
  · omega
  · subst h1; omega
  · omega

/-- G4(4e)：五项接口律之「已确认块延拓稳定」在原型上普遍成立（对任意 `xs, ys, past, i, j`）。 -/
theorem regroup_stable (k : Nat) (xs ys : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!regroupRule.confirmed k xs past i j || !(xs.isPrefixOf ys) ||
      ((regroupRule.rank k xs past i j).isSome &&
        regroupRule.preferred k xs past i j &&
        decide (regroupRule.rank k ys past i j = regroupRule.rank k xs past i j) &&
        regroupRule.preferred k ys past i j &&
        regroupRule.confirmed k ys past i j)) = true := by
  cases hconf : regroupRule.confirmed k xs past i j with
  | false => simp
  | true =>
    cases hpref : xs.isPrefixOf ys with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      have hsc2 : regroupScore xs past i j = some 2 := beq_iff_eq.mp hconf
      have hlen := length_le_of_prefix hpref
      have hcls1 : regroupClass xs past i j = some 1 ∧
          ∀ t < j, regroupClass xs past i t ≠ some 1 := by
        rcases regroupScore_info hsc2 with ⟨_, h0⟩ | ⟨hc, h1 | ⟨_, hmin⟩⟩
        · omega
        · omega
        · exact ⟨hc, hmin⟩
      obtain ⟨hcls_j, hmin_j⟩ := hcls1
      have ⟨hij, hjlen⟩ := regroupClass_bounds hcls_j
      -- Show preferred on any list when score = some 2
      have mk_pref : ∀ (zs : List (Seg P)),
          regroupScore zs past i j = some 2 → j ≤ zs.length →
          regroupRule.preferred k zs past i j = true := by
        intro zs hzs hjz
        unfold BlockRule.preferred
        dsimp only [regroupRule]
        rw [hzs]
        simp only [hij, hjz, and_self, decide_true, Bool.true_and]
        apply List.all_eq_true.mpr
        intro p hp
        obtain ⟨_, _, hrp⟩ := mem_ends regroupRule k zs hp
        exact decide_eq_true (regroupScore_le_two hrp)
      -- Now prove regroupScore ys past i j = some 2!
      have hst_ne : evalRegroupState xs past i ≠ .invalid := by
        intro hbad
        unfold regroupClass at hcls_j
        split at hcls_j; · contradiction
        simp [hbad] at hcls_j
      have hst_eq := evalRegroupState_of_prefix hpref past i hst_ne
      -- Show regroupClass ys past i t = regroupClass xs past i t for ALL t ≤ j!
      have hcls_eq : ∀ t ≤ j, regroupClass ys past i t = regroupClass xs past i t := by
        intro t ht
        unfold regroupClass
        have hguard_xs : (decide (t > xs.length) || decide (t ≤ i)) = decide (t ≤ i) := by
          simp [show ¬ (t > xs.length) by omega]
        have hguard_ys : (decide (t > ys.length) || decide (t ≤ i)) = decide (t ≤ i) := by
          simp [show ¬ (t > ys.length) by omega]
        rw [hguard_xs, hguard_ys]
        split
        · rfl
        · rw [hst_eq]
          cases hst : evalRegroupState xs past i with
          | invalid => rfl
          | mid e2 e3 => rfl
          | last e3 => rfl
          | fresh =>
            have hs_exists : ∃ s, firstSeedFrom xs i = some s := by
              unfold regroupClass at hcls_j
              split at hcls_j; · contradiction
              simp only [hst] at hcls_j
              cases hs : firstSeedFrom xs i with
              | none => simp [hs] at hcls_j
              | some s => exact ⟨s, rfl⟩
            obtain ⟨s, hs⟩ := hs_exists
            have hs_ys := firstSeedFrom_of_prefix hpref hs
            rw [hs, hs_ys]
            dsimp only
            split
            · rfl
            · cases hr : firstRegroupSplit? xs s with
              | some sp =>
                rcases sp with ⟨a, b, c⟩
                rw [firstRegroupSplit_of_prefix_some hpref hr]
              | none =>
                have hep_both : (earlyTimingPullback xs s j && blockExtWithin 9 (xs.extract i j)) = true := by
                  unfold regroupClass at hcls_j
                  split at hcls_j; · contradiction
                  simp only [hst, hs, hr] at hcls_j
                  split at hcls_j; · contradiction
                  split at hcls_j
                  · assumption
                  · cases hw' : Center.window? xs s j <;> cases hx' : xs[j]? <;>
                      simp [hw', hx'] at hcls_j
                have hep_j : earlyTimingPullback xs s j = true := (Bool.and_eq_true_iff.mp hep_both).1
                have hbrk : s + extRun xs s < xs.length := earlyTimingPullback_breaks_core hjlen hep_j
                have hws : (Center.window? xs s (s + 3)).isSome = true := firstSeedFrom_window hs
                rw [firstRegroupSplit_of_prefix_none hpref hws hbrk hr]
                rw [earlyTimingPullback_of_prefix hpref (by omega),
                    extract_of_prefix hpref (by omega)]
                by_cases hcond : (earlyTimingPullback xs s t && blockExtWithin 9 (xs.extract i t)) = true
                · simp [hcond]
                · simp only [hcond]
                  rw [window?_of_prefix hpref (by omega)]
                  by_cases ht_lt : t < xs.length
                  · rw [getElem?_of_prefix hpref ht_lt]
                  · have htj : t = j := by omega
                    subst htj
                    exact (hcond hep_both).elim
      have hsc_ys : regroupScore ys past i j = some 2 := by
        unfold regroupScore
        rw [hcls_eq j (le_refl j), hcls_j]
        have hno : ((List.range j).any fun t => regroupClass ys past i t == some 1) = false := by
          rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
          rintro ⟨t, ht, h1⟩
          have htl : t < j := List.mem_range.mp ht
          rw [hcls_eq t (Nat.le_of_lt htl)] at h1
          exact hmin_j t htl (beq_iff_eq.mp h1)
        rw [hno]
        rfl
      have hpref_xs := mk_pref xs hsc2 hjlen
      have hpref_ys := mk_pref ys hsc_ys (by omega)
      change ((regroupScore xs past i j).isSome && regroupRule.preferred k xs past i j &&
        decide (regroupScore ys past i j = regroupScore xs past i j) &&
        regroupRule.preferred k ys past i j &&
        (regroupScore ys past i j == some 2)) = true
      simp [hsc2, hsc_ys, hpref_xs, hpref_ys]

/-- G4 特别核验（全称定理）：在任意交替共端底层 `Zigzag P` 上，若从起点 0 起九段同核且位置 6 成核，则：
    1. 在第 9 段到来之前（任意真前缀 `t < 9`），三个候选块 `([], 0)`、`([0], 3)`、`([3, 0], 6)`
       没有任何一块被确认（甚至连 `rank` 都为 `none`）；
    2. 一旦第 9 段到来（对任意 `t ≥ 9` 且 `t ≤ len`），三块 `[0,3)`、`[3,6)`、`[6,9)` 同时确认
       且各自以唯一占优分 `some 2` 胜出。 -/
theorem regroup_confirm_simultaneous_at_nine (z : Zigzag P) (k : Nat)
    (hw : (Center.window? z.val.items 0 9).isSome = true)
    (h6 : Center.CanSeedCenter z.val.items 6 = true) :
    (∀ t < 9, ∀ j,
      regroupRule.confirmed k (z.val.items.take t) [] 0 j = false ∧
      regroupRule.confirmed k (z.val.items.take t) [0] 3 j = false ∧
      regroupRule.confirmed k (z.val.items.take t) [3, 0] 6 j = false) ∧
    (∀ t, 9 ≤ t → t ≤ z.val.items.length →
      regroupRule.confirmed k (z.val.items.take t) [] 0 3 = true ∧
      regroupRule.confirmed k (z.val.items.take t) [0] 3 6 = true ∧
      regroupRule.confirmed k (z.val.items.take t) [3, 0] 6 9 = true) := by
  obtain ⟨_, hlen9, _, _⟩ := (window?_some_iff_bounds z.val.items 0 9).mp hw
  have hpre9 : ∀ t ≤ z.val.items.length, (z.val.items.take t).isPrefixOf z.val.items = true :=
    fun t _ => List.isPrefixOf_iff_prefix.mpr (List.take_prefix t z.val.items)
  have hsplit_all : ∀ t, 9 ≤ t → t ≤ z.val.items.length →
      firstRegroupSplit? (z.val.items.take t) 0 = some (3, 3, 3) := by
    intro t ht htle
    have h9 : firstRegroupSplit? (z.val.items.take 9) 0 = some (3, 3, 3) := by
      let hz9 : Zigzag P := ⟨⟨z.val.items.take 9, z.val.alternating.take 9⟩, by
        intro p hp
        apply z.property
        have hzip : (z.val.items.take 9).zip (z.val.items.take 9).tail =
            (z.val.items.zip z.val.items.tail).take 8 := by
          apply List.ext_getElem
          · simp [List.length_zip, List.length_tail]; omega
          · intro m hm1 hm2
            simp [List.getElem_zip, List.getElem_tail]
        rw [hzip] at hp
        exact List.mem_of_mem_take hp⟩
      have hlen_t9 : (z.val.items.take 9).length = 9 := List.length_take_of_le hlen9
      have hw9' : (Center.window? hz9.val.items 0 9).isSome = true := by
        change (Center.window? (z.val.items.take 9) 0 9).isSome = true
        rw [← window?_of_prefix (hpre9 9 hlen9) (by omega)]
        exact hw
      have h6' : Center.CanSeedCenter hz9.val.items 6 = true := by
        change Center.CanSeedCenter (z.val.items.take 9) 6 = true
        rw [← canSeedCenter_of_prefix (hpre9 9 hlen9) (by omega)]
        exact h6
      exact g1_firstRegroupSplit_nine hz9 hw9' h6'
    have hpre_9t : (z.val.items.take 9).isPrefixOf (z.val.items.take t) = true :=
      List.isPrefixOf_iff_prefix.mpr (List.take_prefix_take_left (l := z.val.items) ht)
    exact firstRegroupSplit_of_prefix_some hpre_9t h9
  have hseed0_ge3 : ∀ t, 3 ≤ t → t ≤ z.val.items.length →
      firstSeedFrom (z.val.items.take t) 0 = some 0 := by
    intro t ht htle
    have hlen_t : (z.val.items.take t).length = t := List.length_take_of_le htle
    have hw3 : (Center.window? (z.val.items.take t) 0 3).isSome = true := by
      have hw3z := window?_prefix 3 hw (le_refl _) (by omega)
      rw [← window?_of_prefix (hpre9 t htle) (by omega)]
      exact hw3z
    unfold firstSeedFrom
    rw [find?_map_range_eq_some_iff]
    exact ⟨Nat.zero_le _, by omega, hw3, fun k hk1 hk2 => by omega⟩
  constructor
  · intro t ht j
    set xs := z.val.items.take t
    have hlen_xs : xs.length = t := List.length_take_of_le (by omega)
    have hno_reg : firstRegroupSplit? xs 0 = none := by
      unfold firstRegroupSplit?
      rw [List.findSome?_eq_none_iff]
      intro n hn
      have hn_lt : n < 9 := by rw [List.mem_range, hlen_xs] at hn; omega
      have hempty : validTriSplits n = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro sp hsp
        exact k1_no_split_of_lt_nine hn_lt ⟨sp, mem_validTriSplits.mp hsp⟩
      simp [hempty]
    have hfull_ext : t ≥ 3 → extRun xs 0 = t := by
      intro ht3
      have hwt : (Center.window? xs 0 (0 + t)).isSome = true := by
        have hwtz := window?_prefix t hw ht3 (by omega)
        simp only [Nat.zero_add]
        rw [← window?_of_prefix (hpre9 t (by omega)) (show t ≤ xs.length by omega)]
        exact hwtz
      have hge := le_extRun_of_window? hwt
      have hle : extRun xs 0 ≤ xs.length := by
        have htw_le : ∀ {α : Type _} (p : α → Bool) (l : List α), (l.takeWhile p).length ≤ l.length := by
          intro α p l
          induction l with
          | nil => simp
          | cons a tl ih =>
            simp only [List.takeWhile_cons, List.length_cons]
            split
            · simp; omega
            · simp
        unfold extRun
        cases hdrop : xs.drop 0 with
        | nil => simp
        | cons a r1 =>
          cases r1 with
          | nil => simp
          | cons b r2 =>
            cases r2 with
            | nil => simp
            | cons c tail =>
              dsimp only
              split
              · rename_i hsd
                have htw := htw_le (fun seg => decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, hsd⟩ seg.range)) tail
                have hl := congrArg List.length hdrop
                simp at hl
                omega
              · simp
      omega
    -- Block 1: regroupClass xs [] 0 j ≠ some 1
    have h1 : regroupConfirmed xs [] 0 j = false := by
      unfold regroupConfirmed regroupScore
      by_cases hcls : regroupClass xs [] 0 j = some 1
      · exfalso
        have ⟨_, hjle⟩ := regroupClass_bounds hcls
        unfold regroupClass at hcls
        split at hcls; · contradiction
        have hst : evalRegroupState xs [] 0 = .fresh := rfl
        simp only [hst] at hcls
        cases hs : firstSeedFrom xs 0 with
        | none => simp [hs] at hcls
        | some s =>
          have ht3 : 3 ≤ t := by
            have hws : (Center.window? xs s (s + 3)).isSome = true := firstSeedFrom_window hs
            have := ((window?_some_iff_bounds xs s (s + 3)).mp hws).2.1
            omega
          have hs0 : s = 0 := Option.some.inj (hs.symm.trans (hseed0_ge3 t ht3 (by omega)))
          subst hs0
          simp only [hs, hno_reg] at hcls
          split at hcls; · contradiction
          split at hcls
          · rename_i hep
            have hbrk := earlyTimingPullback_breaks_core hjle (Bool.and_eq_true_iff.mp hep).1
            have := hfull_ext ht3
            omega
          · cases hw' : Center.window? xs 0 j <;> cases hx' : xs[j]? <;>
              simp [hw', hx'] at hcls
      · cases h : regroupClass xs [] 0 j with
        | none => rfl
        | some v =>
          match v with
          | 0 => rfl
          | 1 => exact (hcls h).elim
          | _ + 2 => rfl
    -- For blocks 2 and 3: stepRegroupState xs .fresh 0 3 = .invalid!
    have hstep03 : stepRegroupState xs .fresh 0 3 = .invalid := by
      unfold stepRegroupState
      by_cases ht3 : 3 ≤ t
      · have hg1 : decide (0 < 3) = true := by decide
        have hg2 : decide (3 ≤ xs.length) = true := decide_eq_true (by omega)
        have hg : (!(decide (0 < 3) && decide (3 ≤ xs.length))) = false := by rw [hg1, hg2]; rfl
        simp only [hg, Bool.false_eq_true, ↓reduceIte]
        have hs0 : firstSeedFrom xs 0 = some 0 := hseed0_ge3 t ht3 (by omega)
        rw [hs0]; dsimp only
        rw [hno_reg]; dsimp only
        simp [hfull_ext ht3, hlen_xs]
      · have hg2 : decide (3 ≤ xs.length) = false := decide_eq_false (by omega)
        have hg : (!(decide (0 < 3) && decide (3 ≤ xs.length))) = true := by rw [hg2]; simp
        simp only [hg, ↓reduceIte]
    have h2 : regroupConfirmed xs [0] 3 j = false := by
      have hev : evalRegroupState xs [0] 3 = .invalid := hstep03
      have hcls_none : regroupClass xs [0] 3 j = none := by
        unfold regroupClass
        by_cases hg : (decide (j > xs.length) || decide (j ≤ 3)) = true
        · simp only [hg, ↓reduceIte]
        · have hgf : (decide (j > xs.length) || decide (j ≤ 3)) = false := Bool.eq_false_iff.mpr hg
          simp only [hgf, Bool.false_eq_true, ↓reduceIte, hev]
      simp [regroupConfirmed, regroupScore, hcls_none]
    have h3 : regroupConfirmed xs [3, 0] 6 j = false := by
      have hev : evalRegroupState xs [3, 0] 6 = .invalid := by
        change walkRegroupState xs (stepRegroupState xs .fresh 0 3) [3, 6] = .invalid
        rw [hstep03]
        exact walkRegroupState_invalid xs [3, 6]
      have hcls_none : regroupClass xs [3, 0] 6 j = none := by
        unfold regroupClass
        by_cases hg : (decide (j > xs.length) || decide (j ≤ 6)) = true
        · simp only [hg, ↓reduceIte]
        · have hgf : (decide (j > xs.length) || decide (j ≤ 6)) = false := Bool.eq_false_iff.mpr hg
          simp only [hgf, Bool.false_eq_true, ↓reduceIte, hev]
      simp [regroupConfirmed, regroupScore, hcls_none]
    exact ⟨h1, h2, h3⟩
  · intro t ht htle
    set xs := z.val.items.take t
    have hlen_xs : xs.length = t := List.length_take_of_le htle
    have hs0 : firstSeedFrom xs 0 = some 0 := hseed0_ge3 t (by omega) htle
    have hsp : firstRegroupSplit? xs 0 = some (3, 3, 3) := hsplit_all t ht htle
    have hstep1 : stepRegroupState xs .fresh 0 3 = .mid 6 9 := by
      unfold stepRegroupState
      have hg1 : decide (0 < 3) = true := by decide
      have hg2 : decide (3 ≤ xs.length) = true := decide_eq_true (by omega)
      have hg : (!(decide (0 < 3) && decide (3 ≤ xs.length))) = false := by rw [hg1, hg2]; rfl
      simp only [hg, Bool.false_eq_true, ↓reduceIte]
      rw [hs0]; dsimp only; rw [hsp]; simp
    have hstep2 : stepRegroupState xs (.mid 6 9) 3 6 = .last 9 := by
      unfold stepRegroupState
      have hg1 : decide (3 < 6) = true := by decide
      have hg2 : decide (6 ≤ xs.length) = true := decide_eq_true (by omega)
      have hg : (!(decide (3 < 6) && decide (6 ≤ xs.length))) = false := by rw [hg1, hg2]; rfl
      simp only [hg, Bool.false_eq_true, ↓reduceIte]; simp
    have hc1 : ∀ j', regroupClass xs [] 0 j' = if j' == 3 then some 1 else none := by
      intro j'
      unfold regroupClass
      by_cases h3 : j' = 3
      · subst h3
        have hg1 : decide (3 > xs.length) = false := decide_eq_false (by omega)
        have hg2 : decide (3 ≤ 0) = false := by decide
        have hg : (decide (3 > xs.length) || decide (3 ≤ 0)) = false := by rw [hg1, hg2]; rfl
        have hev : evalRegroupState xs [] 0 = .fresh := rfl
        simp only [hg, Bool.false_eq_true, ↓reduceIte, hev]
        rw [hs0]; dsimp only
        simp only [show ¬ (3 < 0 + 3) by omega, ↓reduceIte]
        rw [hsp]
      · by_cases hg : (decide (j' > xs.length) || decide (j' ≤ 0)) = true
        · simp only [hg, ↓reduceIte, beq_iff_eq, h3]
        · have hgf : (decide (j' > xs.length) || decide (j' ≤ 0)) = false := Bool.eq_false_iff.mpr hg
          have hev : evalRegroupState xs [] 0 = .fresh := rfl
          simp only [hgf, Bool.false_eq_true, ↓reduceIte, hev]
          rw [hs0]; dsimp only
          by_cases hlt3 : j' < 0 + 3
          · simp only [hlt3, ↓reduceIte, beq_iff_eq, h3]
          · simp only [hlt3, ↓reduceIte]
            rw [hsp]
    have hc2 : ∀ j', regroupClass xs [0] 3 j' = if j' == 6 then some 1 else none := by
      intro j'
      unfold regroupClass
      have hev : evalRegroupState xs [0] 3 = .mid 6 9 := hstep1
      by_cases h6' : j' = 6
      · subst h6'
        have hg1 : decide (6 > xs.length) = false := decide_eq_false (by omega)
        have hg2 : decide (6 ≤ 3) = false := by decide
        have hg : (decide (6 > xs.length) || decide (6 ≤ 3)) = false := by rw [hg1, hg2]; rfl
        simp only [hg, Bool.false_eq_true, ↓reduceIte, hev]
      · by_cases hg : (decide (j' > xs.length) || decide (j' ≤ 3)) = true
        · simp only [hg, ↓reduceIte, beq_iff_eq, h6']
        · have hgf : (decide (j' > xs.length) || decide (j' ≤ 3)) = false := Bool.eq_false_iff.mpr hg
          simp only [hgf, Bool.false_eq_true, ↓reduceIte, hev]
    have hc3 : ∀ j', regroupClass xs [3, 0] 6 j' = if j' == 9 then some 1 else none := by
      intro j'
      unfold regroupClass
      have hev : evalRegroupState xs [3, 0] 6 = .last 9 := by
        change stepRegroupState xs (stepRegroupState xs .fresh 0 3) 3 6 = .last 9
        rw [hstep1]; exact hstep2
      by_cases h9' : j' = 9
      · subst h9'
        have hg1 : decide (9 > xs.length) = false := decide_eq_false (by omega)
        have hg2 : decide (9 ≤ 6) = false := by decide
        have hg : (decide (9 > xs.length) || decide (9 ≤ 6)) = false := by rw [hg1, hg2]; rfl
        simp only [hg, Bool.false_eq_true, ↓reduceIte, hev]
      · by_cases hg : (decide (j' > xs.length) || decide (j' ≤ 6)) = true
        · simp only [hg, ↓reduceIte, beq_iff_eq, h9']
        · have hgf : (decide (j' > xs.length) || decide (j' ≤ 6)) = false := Bool.eq_false_iff.mpr hg
          simp only [hgf, Bool.false_eq_true, ↓reduceIte, hev]
    refine ⟨?_, ?_, ?_⟩
    · unfold regroupRule regroupConfirmed regroupScore
      simp [hc1]
    · unfold regroupRule regroupConfirmed regroupScore
      simp [hc2]
    · unfold regroupRule regroupConfirmed regroupScore
      simp [hc3]

#eval ("G2 Pure9 regroup vs carry",
  evalTower regroupRule k6Pure9.val, evalTower carryDef k6Pure9.val)
#eval ("G2 Regroup11 (3+3+5) regroup vs carry",
  evalTower regroupRule g2Regroup11.val, evalTower carryDef g2Regroup11.val)
#eval ("G2 K4Counterexample (3+3+5) regroup vs carry",
  evalTower regroupRule k4Counterexample.val, evalTower carryDef k4Counterexample.val)
#eval ("G2 Lead1Pure9 regroup vs carry",
  evalTower regroupRule g2Lead1Pure9.val, evalTower carryDef g2Lead1Pure9.val)
#eval ("G5 k3dWitness regroup vs carry",
  evalTower regroupRule k3dWitness.val, evalTower carryDef k3dWitness.val)
#eval ("G5 k3d+10 regroup vs carry",
  evalTower regroupRule g5K3dPlus10.val, evalTower carryDef g5K3dPlus10.val)
#eval ("G5 k3dGapBreak10 regroup vs carry",
  evalTower regroupRule g5K3dGapBreak10, evalTower carryDef g5K3dGapBreak10)
#eval ("G5 k3dShiftBreak11 regroup vs carry",
  evalTower regroupRule g5K3dShiftBreak11.val, evalTower carryDef g5K3dShiftBreak11.val)

end G4

end ChanExplore.Regroup
