module

public import ChanLab.Proved.Base.SegmentCut.RankGuards

/-! 三臂各验自己的价档；等号臂和大于臂必须产生同一纯签名，才共用闭侧标签。 -/

@[expose] public section

namespace ChanLab.Base.SegmentCut
open Chan.Defs Chan.Defs.Base Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center
open ChanLab.Base ChanLab.Base.QueryCertificate ChanLab.Base.SegmentCertificate ChanLab.Signal Chan.Proofs.InterfaceLaws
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
    (cfg : SegRuleConfig) (start : Nat) (want : Signature) (x y : K) (o : Arm) (z : RankTicket I) := do
  if modelSig cfg start z != want then none else
    let as ← form g ks z
    prune (cut x y o) as

structure Three (A : Type) where
  low : A
  tie : A
  high : A

theorem arm_sound {n : Nat} [DecidableEq K] (g : Slot (Fin n) → K) (v : K → P) (t : Fin n → Bar P)
    (hv : ∀ s, v (g s) = slotPrice t s) (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (log : Prog.Log (Query (Fin n))) {ks z as} (cfg : SegRuleConfig) (start : Nat)
    (want : Signature) (x y : K) (o : Arm) (ho : FitsArm v x y o)
    (hp : Prog.verify (oracle t) (readyQ p r (List.finRange n)) log = some (some ks))
    (hz : armPlan g ks cfg start want x y o z = some as) (ha : as.all (Atom.test v) = true) :
    signature cfg start (parsePens r (klineNormalize p ((List.finRange n).map t)) tie) = want := by
  unfold armPlan at hz
  split at hz
  · contradiction
  · rename_i hm
    obtain ⟨us,hu,hp'⟩ := Option.bind_eq_some_iff.mp hz
    have ha' := prune_ok _ _ (fun a _ => cut_ok v x y o ho a) _ hp' ha
    exact (form_sound g v t hv p r tie log cfg start hp hu ha').trans (by simpa using hm)

variable [DecidableEq I] [DecidableEq K] {n : Nat}

/-- x < y 的臂预签 lo；y ≤ x 的两臂独立验得同一份 hi。 -/
def prepareCut (g : Slot I → K) (ks : List (Pivot I)) (cfg : SegRuleConfig) (start : Nat)
    (lo hi : Signature) (x y : K) (zs : Three (RankTicket I)) : Option (List (Atom K)) := do
  let a ← armPlan g ks cfg start lo x y .lower zs.low
  let b ← armPlan g ks cfg start hi x y .equal zs.tie
  let c ← armPlan g ks cfg start hi x y .higher zs.high
  return (a++b++c).eraseDups

theorem cut_sound (g : Slot (Fin n) → K) (v : K → P) (t : Fin n → Bar P)
    (hv : ∀ s, v (g s) = slotPrice t s) (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (l : Prog.Log (Query (Fin n))) {ks zs as} (cfg : SegRuleConfig) (start : Nat)
    (lo hi : Signature) (x y : K)
    (hp : Prog.verify (oracle t) (readyQ p r (List.finRange n)) l = some (some ks))
    (hz : prepareCut g ks cfg start lo hi x y zs = some as) (ha : as.all (Atom.test v) = true) :
    signature cfg start (parsePens r (klineNormalize p ((List.finRange n).map t)) tie) =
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
    exact arm_sound g v t hv p r tie l cfg start lo x y .lower h hp hl hall.1.1
  · rw [ite_eq_left h.ge]
    exact arm_sound g v t hv p r tie l cfg start hi x y .equal h hp he hall.1.2
  · rw [ite_eq_left h.le]
    exact arm_sound g v t hv p r tie l cfg start hi x y .higher h hp hh hall.2

structure CutPlan (g : Slot I → K) (ks : List (Pivot I)) (cfg : SegRuleConfig) (start : Nat)
    (lo hi : Signature) (x y : K) where
  models : Three (RankTicket I)
  guards : List (Atom K)
  compiled : prepareCut g ks cfg start lo hi x y models = some guards

def certifyCut (g : Slot I → K) (ks : List (Pivot I)) (cfg : SegRuleConfig) (start : Nat)
    (lo hi : Signature) (x y : K) (zs : Three (RankTicket I)) : Option (CutPlan g ks cfg start lo hi x y) :=
  match h : prepareCut g ks cfg start lo hi x y zs with
  | some gs => some ⟨zs,gs,h⟩
  | none => none

end ChanLab.Base.SegmentCut
