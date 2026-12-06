import ChanExplore.Leading2487.UpperAndCleanSplit
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanExplore.Leading2487
namespace Audit2487
universe u
variable {P : Type u} [LinearOrder P]
/- 将 LawsC 的 Nat 私有证明抽象到任意线序。 -/
private theorem noPositiveRun {k : Nat} {s : Stage P} {rows : List (List Nat)}
    {dir : CoarseDirPolicy} (hrun : Run ruleC1cAll dir k s rows) (hpos : 0 < s.items.length) :
    False := by
  induction hrun with
  | @top k s he =>
    by_cases hw : (Center.window? s.items 0 3).isSome = true
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
      have hlen := (window?_le_len hz).2
      have hr : ruleC1cAll.rank k s.items [] 0 3 = some 0 := by simp [ruleC1cAll, hw]
      have hm : (3, 0) ∈ ruleC1cAll.ends k s.items [] 0 :=
        ranked_mem ruleC1cAll (by omega) hlen hr
      rw [he] at hm; simp at hm
    · have hwf : (Center.window? s.items 0 3).isSome = false := Bool.eq_false_iff.mpr hw
      have hr : ruleC1cAll.rank k s.items [] 0 1 = some 0 := by simp [ruleC1cAll, hwf, hpos]
      have hm : (1, 0) ∈ ruleC1cAll.ends k s.items [] 0 :=
        ranked_mem ruleC1cAll (by omega) hpos hr
      rw [he] at hm; simp at hm
  | @next k s row tail lc up hasc _ _ ih =>
    have hup_pos : 0 < up.items.length := by
      unfold Stage.ascend at hasc
      split at hasc
      · contradiction
      · rename_i hgood
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt] at hgood
        let localCuts := row.map (fun j => s.raw.idxOf j)
        change ((localCuts.zip localCuts.tail).mapM (fun p => BlockRule.coarsen s.items p.1 p.2 dir)).bind
          (fun bs => some (localCuts, Stage.mk bs row)) = some (lc, up) at hasc
        cases hm : (localCuts.zip localCuts.tail).mapM (fun p => BlockRule.coarsen s.items p.1 p.2 dir) with
        | none => simp [hm] at hasc
        | some bs =>
          simp only [hm, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hasc
          obtain ⟨_, rfl⟩ := hasc
          cases hp : localCuts.zip localCuts.tail with
          | nil =>
            have hclen : 2 ≤ localCuts.length := by simpa [localCuts] using hgood.1
            have hplen : (localCuts.zip localCuts.tail).length = localCuts.length - 1 := by simp
            rw [hp] at hplen; simp at hplen; omega
          | cons p ps =>
            rw [hp] at hm
            simp only [List.mapM_cons, bind, Option.bind] at hm
            cases hc : BlockRule.coarsen s.items p.1 p.2 dir with
            | none => simp [hc] at hm
            | some u =>
              rw [hc] at hm
              cases hr2 : ps.mapM (fun q => BlockRule.coarsen s.items q.1 q.2 dir) with
              | none => simp [hr2] at hm
              | some us =>
                simp only [hr2, pure, Option.some.injEq] at hm
                subst hm; simp
    exact ih hup_pos


theorem cAllNonemptyInput (dir : CoarseDirPolicy) (b : AltSeq P) (h : 0 < b.items.length) :
    ¬ Nonempty (LocalCanonicalDecomp ruleC1cAll dir b) := by
  rintro ⟨t⟩
  exact noPositiveRun (run_of_localCanonical t.val t.property.2) h
end Audit2487
