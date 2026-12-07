import Probe
namespace Audit2555.Domain
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal Research2555 Audit2555
variable {P : Type} [LinearOrder P] (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat)
/-- 保留同一完成块及力度见证。 -/
theorem c9ImpliesC8 (yes : c9 d j s c = true) : firstPoint_noConnDir d j s c = true := by
  unfold c9 at yes
  unfold firstPoint_noConnDir firstPointNoConnDir
  dsimp only at *
  obtain ⟨hp,hw⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨b,hb,hh⟩ := List.any_eq_true.mp hw
  obtain ⟨hf,ha⟩ := Bool.and_eq_true_iff.mp hh
  refine Bool.and_eq_true_iff.mpr ⟨hp,List.any_eq_true.mpr ⟨b,hb,Bool.and_eq_true_iff.mpr ⟨hf,?_⟩⟩⟩
  split at ha <;> simp_all [Bool.and_eq_true]
/-- 对每个可用的末双枢，若整窗方向与离开段收笔一致，则 C8、C9 同真值。 -/
theorem c9EqC8 (align : ∀ b ∈ d.ledger.completed, ∀ z p rest cl,
    b.centers.reverse = z :: p :: rest → readClose d (c-1) = some cl → net d p.stop z.start = some cl) :
    c9 d j s c = firstPoint_noConnDir d j s c := by
  cases h : firstPoint_noConnDir d j s c with
  | false =>
    cases hx : c9 d j s c with
    | false => rfl
    | true => exact False.elim (by simpa [h] using c9ImpliesC8 d j s c hx)
  | true =>
    unfold c9
    unfold firstPoint_noConnDir firstPointNoConnDir at h
    dsimp only at *
    obtain ⟨hp,hw⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨b,hb,hh⟩ := List.any_eq_true.mp hw
    obtain ⟨hf,ha⟩ := Bool.and_eq_true_iff.mp hh
    refine Bool.and_eq_true_iff.mpr ⟨hp,List.any_eq_true.mpr ⟨b,hb,Bool.and_eq_true_iff.mpr ⟨hf,?_⟩⟩⟩
    split at ha
    · rename_i z prev rest closing a ex hes hcl hprice
      have hn := align b hb z prev rest closing hes hcl
      simp_all [Bool.and_eq_true]
    · contradiction
#print axioms c9ImpliesC8
#print axioms c9EqC8
end Audit2555.Domain
