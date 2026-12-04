import ChanExplore.TopZero
import Chan.Defs.Alt.Zigzag

namespace AuditChecks
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Order
open PreTower PreTower.TopZero

universe u
variable {P : Type u} [LinearOrder P] {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}

/-! ### 1. Checklist #2: sameCuts vs LevelTower / TopZeroDecomp equality -/

theorem cutChain_eq_of_marks {n : Nat} {a b : CutChain n} (h : a.marks = b.marks) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

theorem nestedCuts_eq_of_map_marks {n : Nat} {a b : NestedCuts n}
    (h : a.rows.map CutChain.marks = b.rows.map CutChain.marks) : a = b := by
  cases a with | mk ra na =>
  cases b with | mk rb nb =>
  dsimp only at h
  have hrows : ra = rb := by
    clear na nb
    induction ra generalizing rb with
    | nil => cases rb with | nil => rfl | cons _ _ => simp at h
    | cons x xs ih =>
      cases rb with
      | nil => simp at h
      | cons y ys =>
        simp at h
        rw [cutChain_eq_of_marks h.1, ih ys h.2]
  subst hrows; rfl

theorem levelTower_eq_of_sameCuts {a b : LevelTower r dir base} (h : a.sameCuts b) : a = b := by
  cases a with | mk pa aa ra =>
  cases b with | mk pb ab rb =>
  have hp := nestedCuts_eq_of_map_marks h
  subst hp; rfl

theorem topZeroDecomp_eq_of_sameCuts {a b : TopZeroDecomp r dir base}
    (h : a.val.sameCuts b.val) : a = b :=
  Subtype.ext (levelTower_eq_of_sameCuts h)

theorem coarseDirPolicy_eq (d1 d2 : CoarseDirPolicy) : d1 = d2 := by
  cases d1; cases d2; rfl

#print axioms levelTower_eq_of_sameCuts
#print axioms topZeroDecomp_eq_of_sameCuts
#print axioms coarseDirPolicy_eq

/-! ### 2. Checklist #1: CanonicalUniqueSpec allows trivial predicate `cuts = []` -/

theorem spec_trivial_empty (r : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extract : Chan.Defs.Path.History P → AltSeq P) :
    CanonicalUniqueSpec r dir extract (fun _ t => t.cuts = []) := by
  intro _laws h
  let a : LevelTower r dir (extract h) := emptyTower r dir (extract h)
  have hv : ValidDecomp a = true := by
    simp [a, emptyTower, ValidDecomp, LevelTower.stages?, LevelTower.cuts, realize]
  refine ⟨⟨a, hv, rfl⟩, fun b => ?_⟩
  exact b.property.2.symm

#print axioms spec_trivial_empty

/-! ### 3. Checklist #3: Non-vacuity of IsTopZeroCanonical & emptyTower rejection -/

theorem emptyTower_rejected (h : r.ends 0 base.items [] 0 ≠ []) :
    IsTopZeroCanonical (emptyTower r dir base) = false := by
  unfold IsTopZeroCanonical LevelTower.stages? emptyTower LevelTower.cuts
  simp only [List.map_nil, realize, List.zipIdx_nil, List.all_nil, List.length_nil,
    Bool.true_and, Stage.bottom]
  cases he : r.ends 0 base.items [] 0 with
  | nil => exact False.elim (h he)
  | cons _ _ => rfl

theorem topZero_nonempty_of_ends (h : r.ends 0 base.items [] 0 ≠ [])
    (a : TopZeroDecomp r dir base) : a.val.cuts ≠ [] := by
  intro hc
  have heq : a.val = emptyTower r dir base := levelTower_eq_of_sameCuts hc
  have htrue : IsTopZeroCanonical (emptyTower r dir base) = true := heq ▸ a.property.2
  have hfalse := emptyTower_rejected (dir := dir) h
  rw [hfalse] at htrue
  contradiction

#print axioms emptyTower_rejected
#print axioms topZero_nonempty_of_ends

-- Helper to construct a 1-row LevelTower from a concrete Nat list of cuts
def mkOneRowTower (r : BlockRule.{0}) (dir : CoarseDirPolicy) (b : AltSeq Nat)
    (row : CutChain b.items.length)
    (hanch : row.anchoredZero)
    (hreal : (realize dir (Stage.bottom b) [row.marks]).isSome = true) :
    LevelTower r dir b :=
  ⟨⟨[row], by simp⟩, by intro x hx; simp at hx; subst hx; exact hanch, hreal⟩

-- Positive (non-empty old & new tower) zigzag example: [0, 2, 0, 1, 0, 3, 2]
def bPos : AltSeq Nat := ⟨prices [0, 2, 0, 1, 0, 3, 2], by decide⟩

theorem bPos_zigzag : bPos.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) := by
  decide

def row05 : CutChain bPos.items.length := ⟨[0, 5], by decide, by decide, by decide⟩
def row03 : CutChain bPos.items.length := ⟨[0, 3], by decide, by decide, by decide⟩

def tPosC : LevelTower D .firstSegment bPos :=
  mkOneRowTower D .firstSegment bPos row05 (by decide) (by decide)

def tPosN : LevelTower noCapRule .firstSegment bPos :=
  mkOneRowTower noCapRule .firstSegment bPos row05 (by decide) (by decide)

def tPosS : LevelTower (sameLevelRule 0 noCapRule) .firstSegment bPos :=
  mkOneRowTower (sameLevelRule 0 noCapRule) .firstSegment bPos row03 (by decide) (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem pos_checks_carry :
    IsTopZeroCanonical (emptyTower D .firstSegment bPos) = false ∧
    ValidDecomp tPosC = true ∧ IsLocalCanonical tPosC = true ∧ IsTopZeroCanonical tPosC = true ∧
    ∀ a : TopZeroDecomp D .firstSegment bPos, a.val.cuts = [[0, 5]] := by
  have h1 : IsTopZeroCanonical (emptyTower D .firstSegment bPos) = false := by decide
  have h2 : ValidDecomp tPosC = true := by decide
  have h3 : IsLocalCanonical tPosC = true := by decide
  have h4 : IsTopZeroCanonical tPosC = true := z1 tPosC h3
  exact ⟨h1, h2, h3, h4, fun a => z2 a.val tPosC a.property.2 h4⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem pos_checks_nocap :
    IsTopZeroCanonical (emptyTower noCapRule .firstSegment bPos) = false ∧
    ValidDecomp tPosN = true ∧ IsLocalCanonical tPosN = true ∧ IsTopZeroCanonical tPosN = true ∧
    ∀ a : TopZeroDecomp noCapRule .firstSegment bPos, a.val.cuts = [[0, 5]] := by
  have h1 : IsTopZeroCanonical (emptyTower noCapRule .firstSegment bPos) = false := by decide
  have h2 : ValidDecomp tPosN = true := by decide
  have h3 : IsLocalCanonical tPosN = true := by decide
  have h4 : IsTopZeroCanonical tPosN = true := z1 tPosN h3
  exact ⟨h1, h2, h3, h4, fun a => z2 a.val tPosN a.property.2 h4⟩

theorem pos_checks_sameLevel :
    IsTopZeroCanonical (emptyTower (sameLevelRule 0 noCapRule) .firstSegment bPos) = false ∧
    ValidDecomp tPosS = true ∧ IsLocalCanonical tPosS = true ∧ IsTopZeroCanonical tPosS = true ∧
    ∀ a : TopZeroDecomp (sameLevelRule 0 noCapRule) .firstSegment bPos, a.val.cuts = [[0, 3]] := by
  have h1 : IsTopZeroCanonical (emptyTower (sameLevelRule 0 noCapRule) .firstSegment bPos) = false := by decide
  have h2 : ValidDecomp tPosS = true := by decide
  have h3 : IsLocalCanonical tPosS = true := by decide
  have h4 : IsTopZeroCanonical tPosS = true := z1 tPosS h3
  exact ⟨h1, h2, h3, h4, fun a => z2 a.val tPosS a.property.2 h4⟩

#print axioms pos_checks_carry
#print axioms pos_checks_nocap
#print axioms pos_checks_sameLevel

-- Empty base check
def emptyBase : AltSeq Nat := ⟨[], by simp⟩
theorem emptyBase_both :
    IsLocalCanonical (emptyTower D .firstSegment emptyBase) = true ∧
    IsTopZeroCanonical (emptyTower D .firstSegment emptyBase) = true := by decide

/-! ### 4. Checklist #6: Re-verify T8 witnesses, sameLevelRule 0 impossibility, and non-empty recovered towers -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem t8_ends1_proved :
    D.ends 0 bC.items [] 1 = [(6, 0)] ∧
    noCapRule.ends 0 bN.items [] 1 = [(6, 0)] ∧
    (sameLevelRule 0 noCapRule).ends 0 bS.items [] 1 = [(4, 0)] ∧
    (sameLevelRule 0 D).ends 0 bS.items [] 1 = [(4, 0)] := by
  decide

-- Impossibility theorem for sameLevelRule 0:
-- ANY non-empty TopZeroDecomp under (sameLevelRule 0 sub) is ALREADY a LocalCanonicalDecomp!
theorem sameLevel0_nonempty_is_old (sub : BlockRule.{u}) (t : LevelTower (sameLevelRule 0 sub) dir base)
    (hnew : IsTopZeroCanonical t = true) (hne : t.cuts ≠ []) :
    IsLocalCanonical t = true := by
  unfold IsTopZeroCanonical at hnew
  unfold IsLocalCanonical
  cases he : t.stages? with
  | none => simp [he] at hnew
  | some pair =>
    obtain ⟨levels, top⟩ := pair
    rw [he] at hnew
    obtain ⟨hrows, _⟩ := Bool.and_eq_true_iff.mp hnew
    refine Bool.and_eq_true_iff.mpr ⟨hrows, ?_⟩
    have hpos : 0 < levels.length := by
      cases hcuts : t.cuts with
      | nil => exact False.elim (hne hcuts)
      | cons row rows =>
        unfold LevelTower.stages? at he
        rw [hcuts] at he
        simp only [realize] at he
        cases ha : (Stage.bottom base).ascend dir row with
        | none => simp [ha] at he
        | some p =>
          cases hr : realize dir p.2 rows with
          | none => simp [ha, hr] at he
          | some q =>
            simp [ha, hr] at he
            obtain ⟨rfl, _⟩ := he
            simp
    apply List.all_eq_true.mpr
    intro i _
    have hempty : (sameLevelRule 0 sub).ends levels.length top.items [] i = [] := by
      unfold BlockRule.ends
      apply List.filterMap_eq_nil_iff.mpr
      intro j _
      split
      · simp [sameLevelRule]
        intro hnil
        simp [hnil] at hpos
      · rfl
    simp [hempty]

theorem sameLevel0_no_nonempty_recovered (sub : BlockRule.{u})
    (hnoOld : ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule 0 sub) dir base))
    (t : TopZeroDecomp (sameLevelRule 0 sub) dir base) : t.val.cuts = [] := by
  by_contra hne
  exact hnoOld ⟨⟨t.val, t.property.1, sameLevel0_nonempty_is_old sub t.val t.property.2 hne⟩⟩

#print axioms sameLevel0_no_nonempty_recovered

-- Concrete non-empty recovered zigzag towers for:
-- (a) sameLevelRule 1 D (13 segs, from predecessor REPORT)
def bS1C : AltSeq Nat := ⟨prices [13,17,14,27,18,20,0,1,0,10,6,15,1,2], by decide⟩
def rowS1C : CutChain bS1C.items.length := ⟨[0,3,6,9,12], by decide, by decide, by decide⟩
def tS1C : LevelTower (sameLevelRule 1 D) .firstSegment bS1C :=
  mkOneRowTower (sameLevelRule 1 D) .firstSegment bS1C rowS1C (by decide) (by decide)

-- (b) sameLevelRule 1 noCapRule (17 segs, from predecessor REPORT)
def bS1N : AltSeq Nat := ⟨prices [40,50,42,48,32,36,33,35,24,29,25,28,16,20,17,27,8,12], by decide⟩
def rowS1N : CutChain bS1N.items.length := ⟨[0,4,8,12,16], by decide, by decide, by decide⟩
def tS1N : LevelTower (sameLevelRule 1 noCapRule) .firstSegment bS1N :=
  mkOneRowTower (sameLevelRule 1 noCapRule) .firstSegment bS1N rowS1N (by decide) (by decide)

-- (c) carryNineRule CarryNineParams.default (22 segs, found by audit)
def bC22 : AltSeq Nat := ⟨prices [18,14,16,1,10,7,19,18,19,3,6,3,9,8,15,12,19,18,19,16,18,12,15], by decide⟩
def rowC22 : CutChain bC22.items.length := ⟨[0,3,6,9,12,16,21], by decide, by decide, by decide⟩
def tC22 : LevelTower D .firstSegment bC22 :=
  mkOneRowTower D .firstSegment bC22 rowC22 (by decide) (by decide)

-- (d) noCapRule (28 segs, found by audit)
def bN28 : AltSeq Nat := ⟨prices [7,14,11,13,12,19,14,17,3,16,11,12,2,15,5,8,4,6,1,4,1,12,4,19,9,12,10,15,14], by decide⟩
def rowN28 : CutChain bN28.items.length := ⟨[0,5,10,14,18,23,27], by decide, by decide, by decide⟩
def tN28 : LevelTower noCapRule .firstSegment bN28 :=
  mkOneRowTower noCapRule .firstSegment bN28 rowN28 (by decide) (by decide)

-- Helper: if a tower t satisfies ValidDecomp & IsTopZeroCanonical but NOT IsLocalCanonical,
-- then NO LocalCanonicalDecomp exists for that input (by z5 + isLocalCanonical_eq_of_sameCuts)!
theorem no_old_of_new_not_old (t : LevelTower r dir base)
    (hnew : IsTopZeroCanonical t = true) (hnotold : IsLocalCanonical t = false) :
    ¬ Nonempty (LocalCanonicalDecomp r dir base) := by
  rintro ⟨old⟩
  have hsame : old.val.sameCuts t := z5 old.val t old.property.2 hnew
  have heq : IsLocalCanonical old.val = IsLocalCanonical t :=
    isLocalCanonical_eq_of_sameCuts old.val t hsame
  have hold : IsLocalCanonical old.val = true := old.property.2
  rw [hold, hnotold] at heq
  contradiction

theorem recovered_S1C :
    bS1C.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule 1 D) .firstSegment bS1C) ∧
    ValidDecomp tS1C = true ∧ IsTopZeroCanonical tS1C = true ∧ tS1C.cuts = [[0,3,6,9,12]] := by
  have hz : bS1C.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) := by decide
  have hv : ValidDecomp tS1C = true := by decide
  have hnew : IsTopZeroCanonical tS1C = true := by decide
  have hnotold : IsLocalCanonical tS1C = false := by decide
  exact ⟨hz, no_old_of_new_not_old tS1C hnew hnotold, hv, hnew, rfl⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem recovered_S1N :
    bS1N.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule 1 noCapRule) .firstSegment bS1N) ∧
    ValidDecomp tS1N = true ∧ IsTopZeroCanonical tS1N = true ∧ tS1N.cuts = [[0,4,8,12,16]] := by
  have hz : bS1N.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) := by decide
  have hv : ValidDecomp tS1N = true := by decide
  have hnew : IsTopZeroCanonical tS1N = true := by decide
  have hnotold : IsLocalCanonical tS1N = false := by decide
  exact ⟨hz, no_old_of_new_not_old tS1N hnew hnotold, hv, hnew, rfl⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem recovered_C22 :
    bC22.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LocalCanonicalDecomp D .firstSegment bC22) ∧
    ValidDecomp tC22 = true ∧ IsTopZeroCanonical tC22 = true ∧ tC22.cuts = [[0,3,6,9,12,16,21]] := by
  have hz : bC22.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) := by decide
  have hv : ValidDecomp tC22 = true := by decide
  have hnew : IsTopZeroCanonical tC22 = true := by decide
  have hnotold : IsLocalCanonical tC22 = false := by decide
  exact ⟨hz, no_old_of_new_not_old tC22 hnew hnotold, hv, hnew, rfl⟩

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem recovered_N28 :
    bN28.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    ¬ Nonempty (LocalCanonicalDecomp noCapRule .firstSegment bN28) ∧
    ValidDecomp tN28 = true ∧ IsTopZeroCanonical tN28 = true ∧ tN28.cuts = [[0,5,10,14,18,23,27]] := by
  have hz : bN28.items.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) := by decide
  have hv : ValidDecomp tN28 = true := by decide
  have hnew : IsTopZeroCanonical tN28 = true := by decide
  have hnotold : IsLocalCanonical tN28 = false := by decide
  exact ⟨hz, no_old_of_new_not_old tN28 hnew hnotold, hv, hnew, rfl⟩

-- Check top stage ends(0) and ends(1) for the 4 non-empty recovered examples via #eval
def topEnds (r : BlockRule.{0}) (b : AltSeq Nat) (raw : List Nat) :=
  match (Stage.bottom b).ascend .firstSegment raw with
  | none => (false, [], [])
  | some (_, up) => (true, r.ends 1 up.items [] 0, r.ends 1 up.items [] 1)

#eval ("S1C top", topEnds (sameLevelRule 1 D) bS1C [0,3,6,9,12])
#eval ("S1N top", topEnds (sameLevelRule 1 noCapRule) bS1N [0,4,8,12,16])
#eval ("C22 top", topEnds D bC22 [0,3,6,9,12,16,21])
#eval ("N28 top", topEnds noCapRule bN28 [0,5,10,14,18,23,27])

#print axioms recovered_S1C
#print axioms recovered_S1N
#print axioms recovered_C22
#print axioms recovered_N28

-- Check: for any target depth d+1 ≥ 1, sameLevelRule (d+1) D on bC and sameLevelRule (d+1) noCapRule on bN
-- also recover an empty tower (showing D3's empty recovery extends beyond d=0, even though TopZero.lean only proved d=0)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sameLevel_succ_empty_carry (d : Nat) (dir : CoarseDirPolicy) :
    ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule (d + 1) D) dir bC) ∧
    ∃ a : TopZeroDecomp (sameLevelRule (d + 1) D) dir bC, a.val.cuts = [] ∧
      ∀ b : TopZeroDecomp (sameLevelRule (d + 1) D) dir bC, b.val.cuts = [] := by
  have heq0 : (sameLevelRule (d + 1) D).ends 0 bC.items [] 0 = D.ends 0 bC.items [] 0 := by
    simp [BlockRule.ends, sameLevelRule]
  have heq1 : (sameLevelRule (d + 1) D).ends 0 bC.items [] 1 = D.ends 0 bC.items [] 1 := by
    simp [BlockRule.ends, sameLevelRule]
  have h0 : D.ends 0 bC.items [] 0 = [] := by decide
  have h1 : D.ends 0 bC.items [] 1 ≠ [] := by decide
  have hno : ¬ Nonempty (LocalCanonicalDecomp (sameLevelRule (d + 1) D) dir bC) :=
    badTop_empty (i := 1) ⟨heq0.trans h0, by decide, by rw [heq1]; exact h1⟩ dir
  let a := emptyTower (sameLevelRule (d + 1) D) dir bC
  have ha0 : (sameLevelRule (d + 1) D).ends 0 bC.items [] 0 = [] := heq0.trans h0
  have hv : ValidDecomp a = true := by
    simp [a, emptyTower, ValidDecomp, LevelTower.stages?, LevelTower.cuts, realize]
  have hc : IsTopZeroCanonical a = true := by
    simp [a, emptyTower, IsTopZeroCanonical, LevelTower.stages?, LevelTower.cuts, realize, Stage.bottom, ha0]
  exact ⟨hno, ⟨a, hv, hc⟩, rfl, fun b => z2 b.val a b.property.2 hc⟩

#print axioms sameLevel_succ_empty_carry

/-! ### 5. T10: Direct Lean counterexamples to G2 equivalence under TopZeroDecomp + old Trace -/

theorem g2_counterexample_C (dir : CoarseDirPolicy) :
    (∃ t : TopZeroDecomp D dir bC, t.val.cuts = []) ∧
    ¬ Trace D dir 0 (Stage.bottom bC) [] := by
  obtain ⟨a, ha, _⟩ := z6_carry dir
  refine ⟨⟨a, ha⟩, fun tr => ?_⟩
  exact missing_C dir ⟨((g2 D dir []).mpr tr).choose⟩

theorem g2_counterexample_N (dir : CoarseDirPolicy) :
    (∃ t : TopZeroDecomp noCapRule dir bN, t.val.cuts = []) ∧
    ¬ Trace noCapRule dir 0 (Stage.bottom bN) [] := by
  obtain ⟨a, ha, _⟩ := z6_nocap dir
  refine ⟨⟨a, ha⟩, fun tr => ?_⟩
  exact missing_N dir ⟨((g2 noCapRule dir []).mpr tr).choose⟩

theorem g2_counterexample_S (dir : CoarseDirPolicy) :
    (∃ t : TopZeroDecomp (sameLevelRule 0 noCapRule) dir bS, t.val.cuts = []) ∧
    ¬ Trace (sameLevelRule 0 noCapRule) dir 0 (Stage.bottom bS) [] := by
  obtain ⟨a, ha, _⟩ := z6_sameLevel dir noCapRule
  refine ⟨⟨a, ha⟩, fun tr => ?_⟩
  exact missing_S dir ⟨((g2 (sameLevelRule 0 noCapRule) dir []).mpr tr).choose⟩

#print axioms g2_counterexample_C
#print axioms g2_counterexample_N
#print axioms g2_counterexample_S

/-! ### 6. Re-evaluate T8 witnesses independently -/

def checkW (r : BlockRule.{0}) (b : AltSeq Nat) :=
  let t := emptyTower r .firstSegment b
  (t.cuts, ValidDecomp t, IsLocalCanonical t, IsTopZeroCanonical t,
   r.ends 0 b.items [] 0, r.ends 0 b.items [] 1)

#eval ("T8-C", checkW D bC)
#eval ("T8-N", checkW noCapRule bN)
#eval ("T8-S0(N)", checkW (sameLevelRule 0 noCapRule) bS)
#eval ("T8-S0(C)", checkW (sameLevelRule 0 D) bS)

/-! ### 7. Re-run #print axioms on all 20 public theorems of TopZero.lean -/

#print axioms PreTower.TopZero.z1
#print axioms PreTower.TopZero.z2
#print axioms PreTower.TopZero.z3
#print axioms PreTower.TopZero.carry_minThree
#print axioms PreTower.TopZero.nocap_minThree
#print axioms PreTower.TopZero.sameLevel_minThree
#print axioms PreTower.TopZero.z4_carry_all
#print axioms PreTower.TopZero.z4_nocap_all
#print axioms PreTower.TopZero.z4_sameLevel_carry_all
#print axioms PreTower.TopZero.z4_sameLevel_nocap_all
#print axioms PreTower.TopZero.spec_topZero
#print axioms PreTower.TopZero.z4_carry
#print axioms PreTower.TopZero.z4_nocap
#print axioms PreTower.TopZero.z4_sameLevel
#print axioms PreTower.TopZero.z4_sameLevel_carry
#print axioms PreTower.TopZero.z4_sameLevel_nocap
#print axioms PreTower.TopZero.z5
#print axioms PreTower.TopZero.z6_carry
#print axioms PreTower.TopZero.z6_nocap
#print axioms PreTower.TopZero.z6_sameLevel

end AuditChecks
