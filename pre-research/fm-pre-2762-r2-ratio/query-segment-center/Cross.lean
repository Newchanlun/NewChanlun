import Threshold
namespace QSC
open Chan.Defs.Base Chan.Defs.Order QCert
variable {I K P T : Type} [DecidableEq I] [DecidableEq K] [LinearOrder P] [LinearOrder T]

/-- 两带各自过同一张票的前置门；两侧签名不同时，只比一个闭谓词便是签名相等的充要条件。 -/
theorem cross_iff {g : Slot I → K} {ks cfg start lo hi x y}
    (c : CutPlan g ks cfg start lo hi x y) (ne : lo ≠ hi)
    (v : K → P) (t : I → Bar P) (hv : ∀ s, v (g s) = val t s)
    (w : K → T) (u : I → Bar T) (hw : ∀ s, w (g s) = val u s)
    (p : InitIncludePolicy) (r : PenRule) (tie tie' : PenTiePolicy) (js : List I) (l : Prog.Log (Query I))
    (ht : Prog.verify (oracle t) (readyQ p r js) l = some (some ks))
    (hu : Prog.verify (oracle u) (readyQ p r js) l = some (some ks))
    (h₁ : c.guards.all (Atom.test v) = true) (h₂ : c.guards.all (Atom.test w) = true) :
    signature cfg start (parsePens r (klineNormalize p (js.map t)) tie) =
        signature cfg start (parsePens r (klineNormalize p (js.map u)) tie') ↔
      ((v y ≤ v x) ↔ (w y ≤ w x)) := by
  rw [cut_sound g v t hv p r tie js l cfg start lo hi x y ht c.compiled h₁,
    cut_sound g w u hw p r tie' js l cfg start lo hi x y hu c.compiled h₂]
  by_cases a : v y ≤ v x <;> by_cases b : w y ≤ w x <;> simp [a,b,ne,Ne.symm ne]
end QSC
