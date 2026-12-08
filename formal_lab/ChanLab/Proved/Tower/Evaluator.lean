module

public import Chan.Defs.Level.Canonical
public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.NoCap
public import Chan.Defs.Level.SameLevel
public import Chan.Proofs.CanonicalTowerBase
import Chan.Proofs.CanonicalTowerExistence

/-!
# 规范级别塔求值器与正确性证明

本模块定义可直接求值的逐层切点行走器 `walkRow` 与整塔切点求值器 `canonicalCuts`，
并证明在 `DeterministicRule` 与 `MinThree` 下：
1. 燃料不少于当前层段数时，求值结果与燃料无关；
2. 存在局部规范塔，其切点逐层等于 `canonicalCuts`；
3. 结合主线唯一性定理，任意局部规范塔的切点都等于 `canonicalCuts`，并给出三条现行规则的实例推论。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level
open Chan.Proofs.CanonicalTower

universe u

@[expose] public section

/-- 单层贪心走法：若当前起点恰有唯一占优块尾 `j`，则输出 `j` 并把原起点前插进历史后继续；否则停止。 -/
def walkRow {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (k : Nat)
    (xs : List (Seg P)) (past : List Nat) (i : Nat) : List Nat :=
  match _h : winners r k xs past i with
  | [j] => j :: walkRow r k xs (i :: past) j
  | _ => []
termination_by xs.length - i
decreasing_by
  obtain ⟨_, hm⟩ := winner_mem r k xs _h
  obtain ⟨hij, hjlen, _⟩ := mem_ends r k xs hm
  omega

/-- 带层深燃料的整塔切点求值器：每层先算出局部切点，映射回底层原始坐标，再经 `Stage.ascend` 粗化上升。 -/
def canonicalCutsGo {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (dir : CoarseDirPolicy)
    (k : Nat) (s : Stage P) : Nat → List (List Nat)
  | 0 => []
  | fuel + 1 =>
    match walkRow r k s.items [] 0 with
    | [] => []
    | j :: js =>
      let raw := (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0)
      match s.ascend dir raw with
      | some (_, up) => raw :: canonicalCutsGo r dir (k + 1) up fuel
      | none => []

/-- 整座规范级别塔的切点求值器：从 `Stage.bottom base`、层深 0 起算，层深燃料取 `base.items.length`。 -/
def canonicalCuts {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (dir : CoarseDirPolicy)
    (base : AltSeq P) : List (List Nat) :=
  canonicalCutsGo r dir 0 (Stage.bottom base) base.items.length

end

public section

/-- 辅助引理：规则满足 `DeterministicRule` 时，`walkRow` 产出的块尾序列构成合法占优行走 `Walk`。 -/
theorem walkRow_walk {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (k : Nat)
    (xs : List (Seg P)) (hd : DeterministicRule r) (past : List Nat) (i : Nat) :
    Walk r k xs past i (walkRow r k xs past i) := by
  rw [walkRow]
  by_cases he : r.ends k xs past i = []
  · have hw : winners r k xs past i = [] := by simp [winners, he]
    split
    · rename_i j h
      rw [hw] at h
      cases h
    · exact .stop he
  · have hl : (winners r k xs past i).length = 1 := by
      simpa [winners] using hd k xs past i he
    obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨_, hm⟩ := winner_mem r k xs hj
    obtain ⟨hij, hjlen, _⟩ := mem_ends r k xs hm
    split
    · rename_i j' h
      rw [hj] at h
      simp only [List.cons.injEq, and_true] at h
      subst h
      exact .step hj (walkRow_walk r k xs hd (i :: past) j)
    · rename_i hne
      exact False.elim (hne j hj)
termination_by xs.length - i

/-- 辅助引理：任意合法占优行走 `Walk` 的轨迹必等于 `walkRow` 的求值结果。 -/
theorem walkRow_eq_of_walk {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (k : Nat)
    (xs : List (Seg P)) {past : List Nat} {i : Nat} {tail : List Nat}
    (w : Walk r k xs past i tail) :
    walkRow r k xs past i = tail := by
  induction w with
  | @stop p i he =>
    rw [walkRow]
    have hw : winners r k xs p i = [] := by simp [winners, he]
    split
    · rename_i j h
      rw [hw] at h
      cases h
    · rfl
  | @step p i j js hw _ ih =>
    rw [walkRow]
    split
    · rename_i j' h
      rw [hw] at h
      simp only [List.cons.injEq, and_true] at h
      subst h
      exact congrArg (j :: ·) ih
    · rename_i hne
      exact False.elim (hne j hw)

/-- 辅助引理：在 `DeterministicRule`、`MinThree` 与良构阶段下，燃料不少于当前层段数时，
`canonicalCutsGo` 给出一组与 `realize`、局部确定性及塔顶穷尽相容的嵌套切点链。 -/
theorem canonicalCutsGo_construct {P : Type u} [LinearOrder P] {r : BlockRule.{u}}
    {dir : CoarseDirPolicy} {n : Nat} (hd : DeterministicRule r) (hm : MinThree r)
    (k : Nat) (s : Stage P) (g : Good n s) (fuel : Nat) (hfuel : s.items.length ≤ fuel) :
    ∃ (rows : List (CutChain n)) (lv : List (Stage P × List Nat)) (top : Stage P),
      rows.map CutChain.marks = canonicalCutsGo r dir k s fuel ∧
      Fit s.raw rows ∧
      realize dir s (rows.map CutChain.marks) = some (lv, top) ∧
      (lv.zipIdx k).all (okR r) = true ∧
      (lv.zipIdx k).all (okV r) = true ∧
      r.ends (k + lv.length) top.items [] 0 = [] := by
  have hw : Walk r k s.items [] 0 (walkRow r k s.items [] 0) :=
    walkRow_walk r k s.items hd [] 0
  cases hrow : walkRow r k s.items [] 0 with
  | nil =>
    rw [hrow] at hw
    cases hw with
    | stop he =>
      have hgo : canonicalCutsGo r dir k s fuel = [] := by
        cases fuel with
        | zero => rfl
        | succ f => simp [canonicalCutsGo, hrow]
      exact ⟨[], [], s, by simp [hgo], .nil, rfl, rfl, rfl, he⟩
  | cons j js =>
    rw [hrow] at hw
    obtain ⟨row, up, anch, sub, asc, good, raw, len⟩ := lift_row r k dir g hw
    have sz := walk_size r k s.items hw (hm k s.items) (Nat.zero_le _)
    have hpos : 0 < s.items.length := by simp at sz; omega
    have smaller : up.items.length < s.items.length := by
      rw [len]; simp at sz ⊢; omega
    cases fuel with
    | zero => omega
    | succ f =>
      have hraw : row.marks = (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0) :=
        (ascend_info s row.marks (0 :: j :: js) up asc).2
      have hstep : canonicalCutsGo r dir k s (f + 1) =
          row.marks :: canonicalCutsGo r dir (k + 1) up f := by
        simp [canonicalCutsGo, hrow, ← hraw, asc]
      obtain ⟨rows, lv, top, hcuts, fit, real, det, valid, done⟩ :=
        canonicalCutsGo_construct (dir := dir) hd hm (k + 1) up good f (by omega)
      have chk := blocks_of_walk r k s.items hw
      refine ⟨row :: rows, (s, 0 :: j :: js) :: lv, top, ?_, .cons anch sub (raw ▸ fit),
        ?_, ?_, ?_, ?_⟩
      · simp [hstep, hcuts]
      · simp [realize, asc, real]
      · exact Bool.and_eq_true_iff.mpr ⟨chk, det⟩
      · exact Bool.and_eq_true_iff.mpr ⟨rank_valid r k s.items chk, valid⟩
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using done
termination_by s.items.length

/-- 燃料无关性：在 `DeterministicRule`、`MinThree` 与良构阶段下，只要燃料不少于当前层段数，
`canonicalCutsGo` 的求值结果与所给燃料无关。 -/
theorem canonicalCutsGo_fuel_indep {P : Type u} [LinearOrder P] {r : BlockRule.{u}}
    {dir : CoarseDirPolicy} {n : Nat} (hd : DeterministicRule r) (hm : MinThree r)
    (k : Nat) (s : Stage P) (g : Good n s) {fuel1 fuel2 : Nat}
    (hf1 : s.items.length ≤ fuel1) (hf2 : s.items.length ≤ fuel2) :
    canonicalCutsGo r dir k s fuel1 = canonicalCutsGo r dir k s fuel2 := by
  have hw : Walk r k s.items [] 0 (walkRow r k s.items [] 0) :=
    walkRow_walk r k s.items hd [] 0
  cases hrow : walkRow r k s.items [] 0 with
  | nil =>
    cases fuel1 <;> cases fuel2 <;> simp [canonicalCutsGo, hrow]
  | cons j js =>
    rw [hrow] at hw
    obtain ⟨row, up, _, _, asc, good, _, len⟩ := lift_row r k dir g hw
    have sz := walk_size r k s.items hw (hm k s.items) (Nat.zero_le _)
    have smaller : up.items.length < s.items.length := by
      rw [len]; simp at sz ⊢; omega
    have hraw : row.marks = (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0) :=
      (ascend_info s row.marks (0 :: j :: js) up asc).2
    cases fuel1 with
    | zero => simp at sz; omega
    | succ f1 =>
      cases fuel2 with
      | zero => simp at sz; omega
      | succ f2 =>
        simp only [canonicalCutsGo, hrow, ← hraw, asc, List.cons.injEq, true_and]
        exact canonicalCutsGo_fuel_indep hd hm (k + 1) up good (by omega) (by omega)
termination_by s.items.length

/-- 核心正确性：对满足 `DeterministicRule` 与 `MinThree` 的规则与任意底层交替段列，
存在局部规范级别塔，其切点表等于 `canonicalCuts` 的求值结果。 -/
theorem canonicalCuts_exists_localCanonical {P : Type u} [LinearOrder P]
    {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    (hd : DeterministicRule r) (hm : MinThree r) (base : AltSeq P) :
    ∃ t : LevelTower r dir base, IsLocalCanonical t = true ∧ t.cuts = canonicalCuts r dir base := by
  have gb : Good base.items.length (Stage.bottom base) := by
    constructor <;> simp [Stage.bottom, List.pairwise_lt_range]
    omega
  obtain ⟨rows, lv, top, hcuts, fit, he, det, _, htop⟩ :=
    canonicalCutsGo_construct (dir := dir) hd hm 0 (Stage.bottom base) gb base.items.length le_rfl
  let t : LevelTower r dir base := ⟨⟨rows, fit.nest⟩, fit.anch, by simp [he]⟩
  have st : t.stages? = some (lv, top) := he
  have ct : IsLocalCanonical t = true := by
    simp only [IsLocalCanonical, st, Bool.and_eq_true_iff]
    exact ⟨det, by simpa using htop⟩
  exact ⟨t, ct, hcuts⟩

/-- 核心推论：对满足 `DeterministicRule` 与 `MinThree` 的规则，任意局部规范塔的切点表都等于 `canonicalCuts`。 -/
theorem localCanonical_cuts_eq_canonicalCuts {P : Type u} [LinearOrder P]
    {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    (hd : DeterministicRule r) (hm : MinThree r) {base : AltSeq P}
    (t : LevelTower r dir base) (hc : IsLocalCanonical t = true) :
    t.cuts = canonicalCuts r dir base := by
  obtain ⟨t0, ht0, hcuts⟩ := canonicalCuts_exists_localCanonical (dir := dir) hd hm base
  exact (sameCuts_of_localCanonical t t0 hc ht0).trans hcuts

/-- 实例推论（默认九段规则）：任意局部规范塔的切点表等于 `canonicalCuts`。 -/
theorem localCanonical_carry_default_cuts_eq {P : Type u} [LinearOrder P]
    {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower (carryNineRule CarryNineParams.default) dir base)
    (hc : IsLocalCanonical t = true) :
    t.cuts = canonicalCuts (carryNineRule CarryNineParams.default) dir base :=
  localCanonical_cuts_eq_canonicalCuts carry_det carry_minThree t hc

/-- 实例推论（无上限规则，`Type 0`）：任意局部规范塔的切点表等于 `canonicalCuts`。 -/
theorem localCanonical_nocap_cuts_eq {P : Type} [LinearOrder P]
    {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower noCapRule dir base) (hc : IsLocalCanonical t = true) :
    t.cuts = canonicalCuts noCapRule dir base :=
  localCanonical_cuts_eq_canonicalCuts nocap_det nocap_minThree t hc

/-- 实例推论（0 级同级别规则）：任意局部规范塔的切点表等于 `canonicalCuts`。 -/
theorem localCanonical_sameLevel_zero_cuts_eq {P : Type u} [LinearOrder P]
    {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower (sameLevelRule 0 (carryNineRule CarryNineParams.default)) dir base)
    (hc : IsLocalCanonical t = true) :
    t.cuts = canonicalCuts (sameLevelRule 0 (carryNineRule CarryNineParams.default)) dir base :=
  localCanonical_cuts_eq_canonicalCuts
    (sameLevel_zero_det (carryNineRule CarryNineParams.default))
    (sameLevel_zero_minThree (carryNineRule CarryNineParams.default)) t hc

end

end ChanLab.Tower
