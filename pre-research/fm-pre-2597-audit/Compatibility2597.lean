import Matrix2597
import ChanTest.Closeout2320Regressions

namespace Audit2597
open Research2597
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Center Chan.Defs.Level
open ChanTest.Closeout2320Regressions

def oldTests (cfg : CoreSecondConfig) :=
  [secondStrengthCore cfg w17aDecomp alwaysTrueJudge (fun _ _ _ _ => false) none .up 10,
   secondStrengthCore cfg w17sellDecomp alwaysTrueJudge (fun _ _ _ _ => false) none .down 10,
   secondStrengthCore cfg w18Decomp alwaysTrueJudge (fun _ _ _ _ => false) none .up 10]
theorem existingInputs :
    oldTests cfgC6 = oldTests cfgC0 ∧ oldTests cfgC5a = oldTests cfgC0 ∧
    (oldTests cfgC0).map Option.isSome = [true,true,true] ∧
    (oldTests cfgC0)[2]? = some (some .intermediate) := by decide +kernel

private theorem stageAfterTwo (d : Decomposition ℚ) (k : Nat) (h : 3 ≤ k)
    (hb : k ≤ d.steps.length) (ho : k-2 = d.origin) : phaseAt d k = some .transition := by
  have f : (d.ledger.centers.filter fun z => decide (d.origin ≤ z.start ∧ z.start + 3 ≤ k)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z _
    simp
    omega
  have h0 : ¬k < d.origin := by omega
  have h1 : ¬d.steps.length < k := by omega
  have fr : d.recent d.origin k = none := by
    unfold Decomposition.recent
    rw [f]
    rfl
  simp [phaseAt,fr,h0,h1]

/-- 合并入口在本级一类为真时连旧空值也保留。证明使用全部候选共享的最后两段、方向和取价检查。 -/
theorem combinedOnFirst (cfg : SecondConfig) (d : Decomposition ℚ) (j : StrengthJudge ℚ)
    (c : RetestConsolJudge ℚ) (s : Option (SubFirstCtx ℚ)) (x : Option DynamicsCtx)
    (side : Dir) (k : Nat) (fp : firstPoint d j side (k-2) = true) :
    secondStrengthCombined cfg d j c s x side k = secondStrength? d j side k := by
  cases hm : secondStrength? d j side k with
  | some value => exact secondStrengthCombined_eq_main_of_some cfg d j c s x side k value hm
  | none =>
    simp only [secondStrengthCombined, hm]
    unfold secondStrengthWith
    split
    · rfl
    · rename_i guard
      have hk : 3 ≤ k := by
        by_contra hh
        have hl : k < 3 := by omega
        simp [hl] at guard
      have ho : k-2 = d.origin := by
        have g := fp
        simp only [firstPoint,Bool.and_eq_true,decide_eq_true_eq] at g
        exact g.1.1
      cases h1 : d.steps[k-2]? with
      | none => rfl
      | some a =>
        cases h2 : d.steps[k-1]? with
        | none => rfl
        | some b =>
          have hb : k ≤ d.steps.length := by
            by_contra hh
            have bad : d.steps.length ≤ k-1 := by omega
            simp [List.getElem?_eq_none bad] at h2
          have ph := stageAfterTwo d k hk hb ho
          cases p1 : d.prices? (k-3) with
          | none => rfl
          | some v =>
            cases p2 : d.prices? (k-1) with
            | none => rfl
            | some w =>
              have hr := firstPoint_implies_recent_some d j side (k-2) fp
              cases hz : d.recent 0 (k-2) with
              | none => simp [hz] at hr
              | some z =>
                by_cases dirs : (a.dir != side || b.dir != side.flip) = true
                · simp [dirs]
                · have hn : ¬k < 3 := by omega
                  exfalso
                  have hh : a.dir = side ∧ b.dir = side.flip := by simpa using dirs
                  simp [secondStrength?,hn,fp,ph,h1,h2,p1,p2,hz,hh.1,hh.2] at hm
                  repeat' split at hm
                  all_goals contradiction
/-- 对本研究所有配置，先试旧结果与先按本级一类身份分域在值上相等。 -/
theorem combinedPartition (cfg : SecondConfig) (d : Decomposition ℚ) (j : StrengthJudge ℚ)
    (c : RetestConsolJudge ℚ) (s : Option (SubFirstCtx ℚ)) (x : Option DynamicsCtx)
    (side : Dir) (k : Nat) :
    secondStrengthCombined cfg d j c s x side k =
      (if firstPoint d j side (k-2) then secondStrength? d j side k
       else secondStrengthWith cfg d j c s x side k) := by
  cases fp : firstPoint d j side (k-2) with
  | true => simpa using combinedOnFirst cfg d j c s x side k fp
  | false => simp [secondStrengthCombined, main_none_of_not_firstPoint d j side k fp]

#print axioms combinedPartition
#print axioms combinedOnFirst
#print axioms existingInputs
end Audit2597
