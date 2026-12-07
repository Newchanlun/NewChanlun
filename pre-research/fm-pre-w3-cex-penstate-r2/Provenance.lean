import Chan.Defs.Base.Kline
namespace R2
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]
def inside (x : MergedBar P) : Prop :=
  x.source.first ≤ x.lowAt ∧ x.lowAt ≤ x.source.last ∧
  x.source.first ≤ x.highAt ∧ x.highAt ≤ x.source.last
private theorem mergeFacts (d : Dir) (a : MergedBar P) (p : Bar P) (i : Nat)
    (ha : inside a) (order : a.source.last < i) :
    let b := mergePair d a (.singleton p i)
    inside b ∧ b.source.first = a.source.first ∧ b.source.last = i := by
  have lt : a.source.first < i := lt_of_le_of_lt a.source.ordered order
  cases d <;> simp [inside,mergePair,MergedBar.singleton,Span.join,
    min_eq_left lt.le,max_eq_right order.le] at * <;> grind
private theorem loopProv (xs : List (Bar P)) (i : Nat) (d : Dir) (ds : List (MergedBar P)) (a : MergedBar P)
    (ha : inside a) (hs : ∀ x ∈ ds, inside x) (hi : a.source.last + 1 = i)
    (hc : (a::ds).IsChain fun x y => y.source.last+1 = x.source.first) :
    let ys := klineNormalize.loop i d ds a xs
    (∀ x ∈ ys, inside x) ∧ ys.IsChain (fun x y => x.source.last+1 = y.source.first) := by
  induction xs generalizing i d ds a with
  | nil =>
    refine ⟨?_,List.isChain_reverse.mpr hc⟩
    simp only [klineNormalize.loop,List.mem_reverse,List.mem_cons]; grind
  | cons p ps ih =>
    simp only [klineNormalize.loop]
    split
    · obtain ⟨ins,first,last⟩ := mergeFacts d a p i ha (by omega)
      exact ih _ _ _ _ ins hs (by omega) (List.isChain_cons.mpr
        ⟨fun x hx => (List.isChain_cons.mp hc).1 x hx |>.trans first.symm,(List.isChain_cons.mp hc).2⟩)
    · exact ih _ _ _ _ (by simp [inside,MergedBar.singleton]) (by simp only [List.mem_cons]; grind)
        rfl (List.isChain_cons_cons.mpr ⟨hi,hc⟩)
theorem normalized_provenance (p : InitIncludePolicy) (raw : List (Bar P)) :
    let bs := klineNormalize p raw
    (∀ x ∈ bs, inside x) ∧ bs.IsChain (fun x y => x.source.last+1 = y.source.first) := by
  cases raw with
  | nil => simp [klineNormalize]
  | cons x xs =>
    exact loopProv xs 1 p.initial [] (.singleton x 0)
      (by simp [inside,MergedBar.singleton]) (by simp) rfl (by simp)
end R2
