module
public import Frozen
import Mathlib.Tactic
namespace SessionResult
open NewClockTree Chan.Defs.Alt Chan.Defs.Dynamics
@[expose] public section

theorem stockNode (D : ℚ) (t : Time) (w v : Leaf) (h : node t v=node t w) :
    stock D t v=stock D t w := by
  change min t.val v.val=min t.val w.val at h
  by_cases e : v=w
  · subst w; rfl
  · have n : v.val≠w.val := fun q => e (Fin.ext q)
    simp [stock,show ¬ v.val < t.val by omega,show ¬ w.val < t.val by omega]

theorem ownPay (m : Time) (w : Leaf) : call width m m w=claim width m w := by
  unfold call price
  split
  · rfl
  · rename_i alive
    have eq (v : Leaf) : (if m.val ≤ v.val then weight v*claim width m v else 0) =
        (if m.val ≤ v.val then weight v*1 else 0)*claim width m w := by
      by_cases hv : m.val≤v.val
      · have nod : node m v=node m w := by unfold node; omega
        simp [hv,claim,stockNode width m w v nod]
      · simp [hv]
    unfold tail; simp_rw [eq,←Finset.sum_mul]
    change tail m (fun _ => 1) * claim width m w / amount m = _
    rw [tailMass m]; have pos : 0 < amount m := by unfold amount; positivity
    field_simp

theorem earlyIntrinsic (m : Fin 18) (t : Time) (ht : t.val≤m.val) (w : Leaf) :
    call width m.castSucc t w=stock width t w-2 := by
  have nn : ∀ (j : Fin 18) (u : Leaf), 2 ≤ stock width j.castSucc u := by decide +kernel
  induction t using Fin.reverseInduction generalizing w with
  | last => have := m.isLt; change 18 ≤ m.val at ht; omega
  | cast i ih =>
    by_cases eq : i=m
    · subst i; rw [ownPay,claim,max_eq_left (by linarith [nn m w])]
    · have ne : i.val≠m.val := fun q => eq (Fin.ext q)
      have hs : i.succ.val≤m.val := by change i.val+1≤m.val; change i.val≤m.val at ht; omega
      change price (claim width m.castSucc) i.castSucc w = stock width i.castSucc w-2
      rw [fairPrice _ i w,fairStock width i w]
      change (call width m.castSucc i.succ w+call width m.castSucc i.succ (other i w))/2=_
      rw [ih hs w,ih hs (other i w)]; ring

theorem equalUntil (m : Fin 18) (t : Time) (ht : t.val≤m.val) (w : Leaf) :
    (tape width m.castSucc w).take (t.val+1) = (tape width 17 w).take (t.val+1) := by
  apply List.ext_getElem?; intro j; by_cases hj : j < t.val+1
  · have j19 : j<19 := by omega
    let u : Time := ⟨j,j19⟩
    have p17 := earlyIntrinsic (17:Fin 18) u (by change j≤17; omega) w
    have pm := earlyIntrinsic m u (by change j≤m.val; omega) w
    simp only [tape,raw,List.getElem?_take, hj,ite_true,List.getElem?_map,List.getElem?_ofFn,
      j19,dite_true,Option.map_some]
    exact congrArg (fun x => some (quote x)) (pm.trans p17.symm)
  · simp [hj]

/-- 新树主参数；所有到期月、所有尚存续的原拍和所有叶，未改的旧读法从不给双枢。 -/
theorem frozenAllLive (m t : Time) (w : Leaf) (h : t.val ≤ m.val) :
    smallFrozen ((tape width m w).take (t.val+1))=true := by
  by_cases last : m=18
  · exact allRaw m (Or.inr last) w t
  · have bound : m.val < 18 := by simp only [Fin.ext_iff] at last; omega
    have eq := equalUntil ⟨m.val,bound⟩ t h w
    change (tape width m w).take (t.val+1) = _ at eq
    rw [eq]; exact allRaw 17 (Or.inl rfl) w t

theorem frozenNoTrend (m t : Time) (w : Leaf) (h : t.val ≤ m.val)
    (since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    TrendDiv FinClockFrame.rule FinClockFrame.analysis 0 since
      ((tape width m w).take (t.val+1)) side spec mode=false := by
  let prices := (tape width m w).take (t.val+1)
  have cap := frozenAllLive m t w h
  change (FinClockFrame.frame? prices).all _=true at cap
  change (FinClockFrame.frame? prices).any _=false
  cases e : FinClockFrame.frame? prices with
  | none => rfl
  | some f =>
    simp only [e,Option.all_some,decide_eq_true_eq] at cap
    have len : (DivGeometry.sameScope f.stage since prices.length).length≤1 := by
      unfold DivGeometry.sameScope; split
      · decide
      · exact (List.length_filter_le ..).trans cap
    have noSide : DivGeometry.trendSide side (DivGeometry.sameScope f.stage since prices.length)=false := by
      unfold DivGeometry.trendSide; simp [show ¬ 2 ≤ (DivGeometry.sameScope f.stage since prices.length).length by omega]
    have nw : DivGeometry.trendWindow? f since side=none := by
      simp only [DivGeometry.trendWindow?,noSide]; rfl
    change (DivGeometry.trendWindow? f since side).any _=false
    rw [nw]; rfl

end
end SessionResult
