import Consumer
namespace QSC
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order QCert
variable {I K P : Type} [DecidableEq I] [DecidableEq K] [LinearOrder P]

/-- x < y 的臂预签 lo；y ≤ x 的两臂独立验得同一份 hi。 -/
def prepareCut (g : Slot I → K) (ks : List (Pivot I)) (cfg : SegRuleConfig) (start : Nat)
    (lo hi : Signature) (x y : K) (zs : Three (Ticket I)) : Option (List (Atom K)) := do
  let a ← armPlan g ks cfg start lo x y .lower zs.low
  let b ← armPlan g ks cfg start hi x y .equal zs.tie
  let c ← armPlan g ks cfg start hi x y .higher zs.high
  return (a++b++c).eraseDups

theorem cut_sound (g : Slot I → K) (v : K → P) (t : I → Bar P)
    (hv : ∀ s, v (g s) = val t s) (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (js : List I) (l : Prog.Log (Query I)) {ks zs as} (cfg : SegRuleConfig) (start : Nat)
    (lo hi : Signature) (x y : K)
    (hp : Prog.verify (oracle t) (readyQ p r js) l = some (some ks))
    (hz : prepareCut g ks cfg start lo hi x y zs = some as) (ha : as.all (Atom.test v) = true) :
    signature cfg start (parsePens r (klineNormalize p (js.map t)) tie) =
      (if v y ≤ v x then hi else lo) := by
  obtain ⟨a,hl,hz⟩ := Option.bind_eq_some_iff.mp hz
  obtain ⟨b,he,hz⟩ := Option.bind_eq_some_iff.mp hz
  obtain ⟨c,hh,hz⟩ := Option.bind_eq_some_iff.mp hz
  obtain rfl := Option.some.inj hz
  have hall : (a++b++c).all (Atom.test v) = true := by
    apply List.all_eq_true.mpr; intro k hk; exact List.all_eq_true.mp ha k (by simpa using hk)
  simp only [List.all_append,Bool.and_eq_true] at hall
  rcases lt_trichotomy (v x) (v y) with h|h|h
  · rw [ite_eq_right (not_le_of_gt h)]
    exact arm_sound g v t hv p r tie js l cfg start lo x y .lower h hp hl hall.1.1
  · rw [ite_eq_left h.ge]
    exact arm_sound g v t hv p r tie js l cfg start hi x y .equal h hp he hall.1.2
  · rw [ite_eq_left h.le]
    exact arm_sound g v t hv p r tie js l cfg start hi x y .higher h hp hh hall.2

structure CutPlan (g : Slot I → K) (ks : List (Pivot I)) (cfg : SegRuleConfig) (start : Nat)
    (lo hi : Signature) (x y : K) where
  models : Three (Ticket I)
  guards : List (Atom K)
  compiled : prepareCut g ks cfg start lo hi x y models = some guards

def certifyCut (g : Slot I → K) (ks : List (Pivot I)) (cfg : SegRuleConfig) (start : Nat)
    (lo hi : Signature) (x y : K) (zs : Three (Ticket I)) : Option (CutPlan g ks cfg start lo hi x y) :=
  match h : prepareCut g ks cfg start lo hi x y zs with
  | some gs => some ⟨zs,gs,h⟩
  | none => none

def selectCut {g : Slot I → K} {ks cfg start lo hi x y}
    (c : CutPlan g ks cfg start lo hi x y) (v : K → P) (t : I → Bar P)
    (p : InitIncludePolicy) (r : PenRule) (js : List I) (l : Prog.Log (Query I)) : Option Signature :=
  if Prog.verify (oracle t) (readyQ p r js) l = some (some ks) ∧ c.guards.all (Atom.test v) then
    some (if v y ≤ v x then hi else lo) else none

theorem selectCut_sound {g : Slot I → K} {ks cfg start lo hi x y}
    (c : CutPlan g ks cfg start lo hi x y) (v : K → P) (t : I → Bar P) (hv : ∀ s, v (g s) = val t s)
    (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (js : List I) (l : Prog.Log (Query I))
    {out} (h : selectCut c v t p r js l = some out) :
    signature cfg start (parsePens r (klineNormalize p (js.map t)) tie) = out := by
  unfold selectCut at h
  split at h
  · rename_i hh
    cases h
    exact cut_sound g v t hv p r tie js l cfg start lo hi x y hh.1 c.compiled hh.2
  · contradiction
/-- 在两份签名确实不同且两个前置门均已过的域内，触发高侧签名的充要条件。 -/
theorem high_iff {g : Slot I → K} {ks cfg start lo hi x y}
    (c : CutPlan g ks cfg start lo hi x y) (v : K → P) (t : I → Bar P) (hv : ∀ s, v (g s) = val t s)
    (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (js : List I) (l : Prog.Log (Query I))
    (ne : lo ≠ hi) (hp : Prog.verify (oracle t) (readyQ p r js) l = some (some ks))
    (ha : c.guards.all (Atom.test v) = true) :
    signature cfg start (parsePens r (klineNormalize p (js.map t)) tie) = hi ↔ v y ≤ v x := by
  rw [cut_sound g v t hv p r tie js l cfg start lo hi x y hp c.compiled ha]
  split <;> simp_all
end QSC
