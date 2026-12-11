import Guards

namespace QSC
open Chan.Defs Chan.Defs.Base Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Order ChanLab.Base QCert
variable {K I P : Type} [LinearOrder P]
inductive Arm where | lower | equal | higher deriving DecidableEq, Repr

def FitsArm (v : K → P) (x y : K) : Arm → Prop
  | .lower => v x < v y
  | .equal => v x = v y
  | .higher => v y < v x

def cut [DecidableEq K] (x y : K) (o : Arm) : Atom K → Option Bool
  | .eq a b =>
    if a = b then some true
    else if (a=x ∧ b=y) ∨ (a=y ∧ b=x) then some (decide (o=.equal)) else none
  | .lt a b =>
    if a=x ∧ b=y then some (decide (o=.lower))
    else if a=y ∧ b=x then some (decide (o=.higher)) else none

theorem cut_ok [DecidableEq K] (v : K → P) (x y : K) (o : Arm) (ho : FitsArm v x y o)
    (a : Atom K) {b : Bool} (h : cut x y o a = some b) : a.test v = b := by
  cases a with
  | eq i j =>
    simp only [cut] at h
    split at h
    · rename_i e; subst j; simpa [Atom.test] using h.symm
    · split at h
      · rename_i e
        rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases o <;>
          simp_all [FitsArm,Atom.test,ne_of_lt,ne_of_gt,eq_comm]
      · contradiction
  | lt i j =>
    simp only [cut] at h
    split at h
    · rename_i e; obtain ⟨rfl,rfl⟩ := e
      cases o <;> simp_all [FitsArm,Atom.test,not_lt_of_gt]
    · split at h
      · rename_i e; obtain ⟨rfl,rfl⟩ := e
        cases o <;> simp_all [FitsArm,Atom.test,not_lt_of_gt]
      · contradiction

def prune (f : Atom K → Option Bool) : List (Atom K) → Option (List (Atom K))
  | [] => some []
  | a::as => match f a with
    | some true => prune f as
    | some false => none
    | none => (prune f as).map (a::·)

theorem prune_ok (t : Atom K → Bool) (f : Atom K → Option Bool)
    (ok : ∀ a b, f a = some b → t a = b) (as : List (Atom K)) {bs}
    (h : prune f as = some bs) (hbs : bs.all t = true) : as.all t = true := by
  induction as generalizing bs with
  | nil => rfl
  | cons a as ih =>
    cases e : f a with
    | none =>
      simp only [prune,e] at h
      obtain ⟨qs,hq,rfl⟩ := Option.map_eq_some_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp hbs).1, ih hq (Bool.and_eq_true_iff.mp hbs).2⟩
    | some b =>
      cases b with
      | false => simp [prune,e] at h
      | true => exact Bool.and_eq_true_iff.mpr ⟨ok _ _ e,ih (by simpa [prune,e] using h) hbs⟩

def armPlan [DecidableEq I] [DecidableEq K] (g : Slot I → K) (ks : List (Pivot I))
    (cfg : SegRuleConfig) (start : Nat) (want : Signature) (x y : K) (o : Arm) (z : Ticket I) := do
  if ModelSig cfg start z != want then none else
    let as ← form g ks z
    prune (cut x y o) as

structure Three (A : Type) where
  low : A
  tie : A
  high : A

def prepare [DecidableEq I] [DecidableEq K] (g : Slot I → K) (ks : List (Pivot I))
    (cfg : SegRuleConfig) (start : Nat) (want : Signature) (x y : K) (zs : Three (Ticket I)) :
    Option (List (Atom K)) := do
  let a ← armPlan g ks cfg start want x y .lower zs.low
  let b ← armPlan g ks cfg start want x y .equal zs.tie
  let c ← armPlan g ks cfg start want x y .higher zs.high
  return (a++b++c).eraseDups

theorem arm_sound [DecidableEq I] [DecidableEq K] (g : Slot I → K) (v : K → P) (t : I → Bar P)
    (hv : ∀ s, v (g s) = val t s) (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (js : List I) (log : Prog.Log (Query I)) {ks z as} (cfg : SegRuleConfig) (start : Nat)
    (want : Signature) (x y : K) (o : Arm) (ho : FitsArm v x y o)
    (hp : Prog.verify (oracle t) (readyQ p r js) log = some (some ks))
    (hz : armPlan g ks cfg start want x y o z = some as) (ha : as.all (Atom.test v) = true) :
    signature cfg start (parsePens r (klineNormalize p (js.map t)) tie) = want := by
  unfold armPlan at hz
  split at hz
  · contradiction
  · rename_i hm
    obtain ⟨us,hu,hp'⟩ := Option.bind_eq_some_iff.mp hz
    have ha' := prune_ok _ _ (fun a _ => cut_ok v x y o ho a) _ hp' ha
    exact (form_sound g v t hv p r tie js log cfg start hp hu ha').trans (by simpa using hm)

theorem prepare_sound [DecidableEq I] [DecidableEq K] (g : Slot I → K) (v : K → P) (t : I → Bar P)
    (hv : ∀ s, v (g s) = val t s) (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (js : List I) (log : Prog.Log (Query I)) {ks zs as} (cfg : SegRuleConfig) (start : Nat)
    (want : Signature) (x y : K)
    (hp : Prog.verify (oracle t) (readyQ p r js) log = some (some ks))
    (hz : prepare g ks cfg start want x y zs = some as) (ha : as.all (Atom.test v) = true) :
    signature cfg start (parsePens r (klineNormalize p (js.map t)) tie) = want := by
  obtain ⟨a,hl,hz⟩ := Option.bind_eq_some_iff.mp hz
  obtain ⟨b,he,hz⟩ := Option.bind_eq_some_iff.mp hz
  obtain ⟨c,hh,hz⟩ := Option.bind_eq_some_iff.mp hz
  obtain rfl := Option.some.inj hz
  have hall : (a++b++c).all (Atom.test v) = true := by
    apply List.all_eq_true.mpr
    intro k hk
    exact List.all_eq_true.mp ha k (by simpa using hk)
  simp only [List.all_append,Bool.and_eq_true] at hall
  rcases lt_trichotomy (v x) (v y) with h|h|h
  · exact arm_sound g v t hv p r tie js log cfg start want x y .lower h hp hl hall.1.1
  · exact arm_sound g v t hv p r tie js log cfg start want x y .equal h hp he hall.1.2
  · exact arm_sound g v t hv p r tie js log cfg start want x y .higher h hp hh hall.2

end QSC
