import Bounds
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal Chan.Proofs.SecondPointCandidatesDefs ChanLab.Signal
namespace Policies

/-- 固定 C5a；判定只读取本可见锚、回试两段的一次盘背比较。 -/
theorem c5_ext (d : Decomposition Int) (k : Nat) (f g : RetestConsolJudge Int)
    (same : f d .down (k-3) (k-1) = g d .down (k-3) (k-1)) :
    secondPointCore cfgC5a d ampStrengthInt f none .down k =
    secondPointCore cfgC5a d ampStrengthInt g none .down k := by
  cases hr : d.steps[k-2]? <;> cases ht : d.steps[k-1]? <;>
    cases hf : d.prices? (k-3) <;> cases hs : d.prices? (k-1) <;>
    simp [secondPointCore,secondStrengthCore,cfgC5a,evalRetest,hr,ht,hf,hs,same]

theorem c5_lo_hi (d : Decomposition Int) (k : Nat)
    (yes : secondPointCore cfgC5a d ampStrengthInt (fun _ _ _ _ => false) none .down k = true) :
    secondPointCore cfgC5a d ampStrengthInt (fun _ _ _ _ => true) none .down k = true := by
  cases hr : d.steps[k-2]? <;> cases ht : d.steps[k-1]? <;>
    cases hf : d.prices? (k-3) <;> cases hs : d.prices? (k-1) <;>
    simp [secondPointCore,secondStrengthCore,cfgC5a,evalRetest,hr,ht,hf,hs] at *
  split at yes <;> simp_all
  split at yes <;> simp_all
  split at yes <;> simp_all

  have hk : ¬ k < 3 := by omega
  simpa [hk] using yes

theorem c5_sandwich (d : Decomposition Int) (k : Nat) (f : RetestConsolJudge Int) :
    (secondPointCore cfgC5a d ampStrengthInt (fun _ _ _ _ => false) none .down k = true →
      secondPointCore cfgC5a d ampStrengthInt f none .down k = true) ∧
    (secondPointCore cfgC5a d ampStrengthInt f none .down k = true →
      secondPointCore cfgC5a d ampStrengthInt (fun _ _ _ _ => true) none .down k = true) := by
  cases h : f d .down (k-3) (k-1) with
  | false => rw [c5_ext d k f (fun _ _ _ _ => false) h]; exact ⟨id,c5_lo_hi d k⟩
  | true => rw [c5_ext d k f (fun _ _ _ _ => true) h]; exact ⟨c5_lo_hi d k,id⟩
end Policies
