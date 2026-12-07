import Chan.Proxy.Ema
import Chan.Proxy.MaArea
import Chan.Defs.Dynamics.Divergence
import Chan.Defs.Limits.Liveness
import Chan.Proofs.RealEndpoints
import Mathlib.Tactic
namespace Audit2322.Lemmas
open Chan.Proxy Chan.Defs Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center Chan.Defs.Dynamics Chan.Defs.Limits Chan.Defs.Dynamics.DivGeometry
theorem maAvgForce_eq_abs_signed_of_sameSide (f g : ℕ → ℚ) (s e : ℕ) (h : s ≤ e)
    (hs : MaSameSide f g s e) : maAvgForce f g s e h = |maSignedAvgForce f g s e h| := by
  let n := e+1-s
  have calcPos (a b : ℕ → ℚ) (H : ∀ i : Fin n, 0 ≤ a (s+i.val)-b (s+i.val)) :
      maPosArea a b s e = maSignedArea a b s e ∧ maPosArea b a s e = 0 ∧ 0 ≤ maSignedArea a b s e := by
    unfold maPosArea maSignedArea
    change (∑ i ∈ Finset.range n, _) = _ ∧ _ = _ ∧ _
    constructor
    · apply Finset.sum_congr rfl
      intro i hi
      exact max_eq_left (H ⟨i,Finset.mem_range.mp hi⟩)
    constructor
    · apply Finset.sum_eq_zero
      intro i hi
      have := H ⟨i,Finset.mem_range.mp hi⟩
      apply max_eq_right
      linarith
    · apply Finset.sum_nonneg
      intro i hi
      exact H ⟨i,Finset.mem_range.mp hi⟩
  rcases hs with hs|hs
  · obtain ⟨a,b,c⟩ := calcPos f g hs
    simp [maAvgForce,maSignedAvgForce,maNegArea,a,b,abs_of_nonneg (div_nonneg c (Nat.cast_nonneg _))]
  · have hx : ∀ i : Fin n, 0 ≤ g (s+i.val)-f (s+i.val) := fun i => by linarith [hs i]
    obtain ⟨a,b,c⟩ := calcPos g f hx
    have eq : maSignedArea f g s e = - maSignedArea g f s e := by
      unfold maSignedArea
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro _ _
      ring
    simp [maAvgForce,maSignedAvgForce,maNegArea,a,b,eq,neg_div,abs_of_nonneg (div_nonneg c (Nat.cast_nonneg _))]

theorem maSignedArea_eq_endpointDiff (p q : EmaParams) (x : ℕ → ℚ) (s e : ℕ) (hs : 1 ≤ s) (he : s ≤ e) :
    let f := emaSeq p x
    let g := emaSeq q x
    let ψ := fun t => (1-q.alpha)/q.alpha*g t - (1-p.alpha)/p.alpha*f t
    maSignedArea f g s e = ψ e - ψ (s-1) := by
  dsimp only
  let ψ := fun t => (1-q.alpha)/q.alpha*emaSeq q x t - (1-p.alpha)/p.alpha*emaSeq p x t
  have step (k : ℕ) : emaSeq p x (k+1)-emaSeq q x (k+1) = ψ (k+1)-ψ k := by
    dsimp [ψ,emaSeq]
    field_simp [ne_of_gt p.alpha_pos,ne_of_gt q.alpha_pos]
    ring
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have tel (n : ℕ) : (∑ i ∈ Finset.range n, (emaSeq p x (b+1+i)-emaSeq q x (b+1+i))) = ψ (b+n)-ψ b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,show b+1+n = b+n+1 by omega,step]
      change ψ (b+n) - ψ b + (ψ (b+n+1) - ψ (b+n)) = ψ (b+n+1)-ψ b
      abel
  unfold maSignedArea
  rw [tel,show b+(e+1-(b+1)) = e by omega]
  rfl

theorem divTouchedCore_imp_crossedCore (r : BlockRule.{0}) (a : DivAnalysis r) (k n : Nat) (h t : List ℚ)
    (d : Dir) (s : ForceSpec) (m : ForceCompareMode) :
    DivTouchedCore r a k n h t d s m = true → DivCrossedCore r a k n h t d s m = true := by
  unfold DivTouchedCore DivCrossedCore confirmedBy
  cases hf : a k h <;> cases hb : bounds? h s.window.later <;> simp only [Bool.and_false, Bool.false_eq_true, imp_self, Bool.and_eq_true] 
  rintro ⟨online,ht,cap⟩
  refine ⟨online,?_,cap⟩
  simp only [Option.any_eq_true_iff_get, List.any_eq_true] at ht ⊢
  obtain ⟨hs,p,hp,hin⟩ := ht
  refine ⟨hs,p,hp,?_⟩
  simp only [touches, decide_eq_true_eq] at hin
  cases d <;> simp only [ahead,edge,Bool.not_eq_true'] <;> apply decide_eq_false <;> first | exact not_lt_of_ge hin.2 | exact not_lt_of_ge hin.1

theorem nestedDivChain_of_strict (r : BlockRule.{0}) (a : DivAnalysis r) (n : Nat) (h : List ℚ) (d : Dir) (s : ForceSpec) (m : ForceCompareMode) (c : List (Nat × Span)) :
    StrictNestedDivChain r a n h d s m c = true → NestedDivChain r a n h d s m c = true := by
  simp only [StrictNestedDivChain,NestedDivChain,Bool.and_eq_true,List.all_eq_true]
  rintro ⟨ok,hh⟩
  refine ⟨ok,?_⟩
  rintro ⟨⟨k,u⟩,j,v⟩ hp
  obtain ⟨hk,hu,_⟩ := of_decide_eq_true (hh _ hp)
  exact decide_eq_true ⟨by omega,hu⟩

abbrev R (x y : Nat × Span) := y.1 < x.1 ∧ SpanWithin y.2 x.2
private theorem transR {a b c : Nat × Span} (h : R a b) (g : R b c) : R a c :=
  ⟨lt_trans g.1 h.1, le_trans h.2.1 g.2.1, le_trans g.2.2 h.2.2⟩
private theorem adjacent (xs : List (Nat × Span)) :
    ((xs.zip xs.tail).all fun (x,y) => decide (R x y)) = true ↔ xs.Pairwise R := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.tail_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ih ⊢
      rw [ih]
      conv_rhs => rw [List.pairwise_cons]
      constructor
      · rintro ⟨xy,h⟩
        refine ⟨?_,h⟩
        intro v hv
        rcases List.mem_cons.mp hv with e|ht
        · simpa [e] using xy
        · exact transR xy ((List.pairwise_cons.mp h).1 _ ht)
      · exact fun h => ⟨h.1 _ List.mem_cons_self,h.2⟩

theorem nestedDivChain_erase (r : BlockRule.{0}) (a : DivAnalysis r) (n : Nat) (h : List ℚ) (d : Dir) (s : ForceSpec) (m : ForceCompareMode) (x : Nat × Span) (ys zs : List (Nat × Span)) (sub : zs.Sublist ys) :
    NestedDivChain r a n h d s m (x::ys) = true → NestedDivChain r a n h d s m (x::zs) = true := by
  simp only [NestedDivChain,checkedChain,List.head?_cons,List.tail_cons,Option.any_some,Bool.and_eq_true,List.all_eq_true] 
  rintro ⟨⟨ht,ho⟩,ha⟩
  refine ⟨⟨ht,fun v hv => ho v (sub.subset hv)⟩,?_⟩
  have hp := (adjacent (x::ys)).mp (List.all_eq_true.mpr ha)
  exact List.all_eq_true.mp ((adjacent (x::zs)).mpr (hp.sublist (sub.cons_cons x)))

theorem weakSafety_imp_unbounded {P : Type} [LinearOrder P] (r : BlockRule.{0}) (rs : StageReader P r) (b : Decomposition P → Prop) :
    WeakSafetySpec r rs b → UnboundedWeakSafetySpec r rs b := by
  rintro safe x depth buy t hbt hb ⟨z,hz,hbm,hmt⟩
  obtain ⟨i,hi,_,hp⟩ := safe x depth buy t hbt hb z hz _ rfl hbm hmt
  exact ⟨i,hi,hp⟩

theorem weakSafety_exit_in_third_leg (x : ℕ → ℚ) (z : Center ℚ) (buy : Nat)
    (b : x buy = z.a.range.lo) (before : buy < z.c.source.first)
    (realized : ∃ t, z.c.source.first ≤ t ∧ t ≤ z.c.source.last ∧ x t = z.c.range.hi) :
    ∃ t, buy < t ∧ z.c.source.first ≤ t ∧ t ≤ z.c.source.last ∧ x buy ≤ x t := by
  obtain ⟨t,hs,he,hp⟩ := realized
  refine ⟨t,lt_of_lt_of_le before hs,hs,he,?_⟩
  rw [b,hp]
  have H := z.seed
  change max (max _ _) _ ≤ min (min _ _) _ at H
  exact (le_max_left ..).trans ((le_max_left ..).trans (H.trans (min_le_right ..)))
theorem third_leg_of_observed (x : ℕ → ℚ) (z : Center ℚ) (buy N : ℕ)
    (b : x buy = z.a.range.lo) (before : buy < z.c.source.first) (bound : z.c.source.last < N)
    (obs : bounds? (prefixOf x N) z.c.source = some (z.c.range.lo,z.c.range.hi)) :
    ∃ t, buy < t ∧ z.c.source.first ≤ t ∧ t ≤ z.c.source.last ∧ x buy ≤ x t := by
  apply weakSafety_exit_in_third_leg x z buy b before
  have len : (prefixOf x N).length = N := by simp [prefixOf]
  have mem := ((Chan.Proofs.RealEndpoints.bounds_eq_some_iff (len.symm ▸ bound)).mp obs).2.1
  obtain ⟨j,hj,hval⟩ := List.mem_iff_getElem.mp mem
  let w := z.c.source
  change j < ((prefixOf x N).extract w.first (w.last+1)).length at hj
  have hj' : j < w.last+1-w.first := by
    simp [List.extract,len] at hj
    exact hj.1
  change ∃ t, w.first ≤ t ∧ t ≤ w.last ∧ _
  refine ⟨w.first+j,by omega,by omega,?_⟩
  change ((prefixOf x N).extract w.first (w.last+1))[j] = _ at hval
  simpa [List.extract, prefixOf] using hval

theorem reversed_interval_endpoint_counterexample :
    let x : Nat → ℚ := fun t => if t = 0 then 0 else 2
    let f := emaSeq ⟨1,by decide,by decide,.firstValue⟩ x
    let g := emaSeq ⟨1/2,by norm_num,by norm_num,.firstValue⟩ x
    maSignedArea f g 3 0 = 0 ∧ g 0 - g (3-1) = -(3/2 : ℚ) := by decide +kernel
end Audit2322.Lemmas
