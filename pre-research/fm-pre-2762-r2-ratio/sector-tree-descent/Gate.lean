import Cross
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open QSC QCert Chan.Defs.Base Chan.Defs.Order
namespace SectorTree
abbrev Tape (I : Type) (F : Type := ℚ) := I → F
abbrev pointBar {I F} [LinearOrder F] (v : Tape I F) (i : I) : Bar F := ⟨v i,v i,le_rfl⟩
abbrev key {I} (s : Slot I) := s.2
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
def basket {I n} (w : Fin (n+1) → F) (f : Fin (n+1) → Tape I F) : Tape I F :=
  fun i => ∑ j, w j * f j i

section Mix
variable {I : Type} {n : Nat} {w : Fin (n+1) → F} (hw : ∀ j, 0 < w j) (f : Fin (n+1) → Tape I F)
include hw
theorem keepLE {a b : I} (h : ∀ j, f j a ≤ f j b) : basket w f a ≤ basket w f b :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i).le)
theorem keepLT {a b : I} (h : ∀ j, f j a < f j b) : basket w f a < basket w f b :=
  Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => mul_lt_mul_of_pos_left (h i) (hw i))

omit hw [Field F] [IsStrictOrderedRing F] in
private theorem pricePt (v : Tape I F) (s : Side) (a : I) : price (pointBar v) s a = v a := by
  cases s <;> rfl

/-- The answer to each actually asked question is convex, including false ≤ and false <. -/
theorem keepAnswer (q : Query I) (b : Bool) (h : ∀ j, oracle (pointBar (f j)) q = b) :
    oracle (pointBar (basket w f)) q = b := by
  rcases q with ⟨s,op,a,c⟩
  cases op <;> cases b <;> simp only [oracle,pricePt,decide_eq_true_eq,decide_eq_false_iff_not,
    not_lt,not_le] at h ⊢
  all_goals first | exact keepLE hw f h | exact keepLT hw f h

theorem keepAtom (a : Atom I) (h : ∀ j, Atom.test (f j) a = true) :
    Atom.test (basket w f) a = true := by
  cases a with
  | lt x y => simp only [Atom.test,decide_eq_true_eq] at *; exact keepLT hw f h
  | eq x y =>
    simp only [Atom.test,decide_eq_true_eq] at *
    exact le_antisymm (keepLE hw f (fun j => (h j).le)) (keepLE hw f (fun j => (h j).ge))

/-- The stored replay also validates question identity, source side, order and exact stop.
A common list of final pens, or just their count, is not substituted for the log. -/
theorem keepWord [DecidableEq I] {A : Type} (p : Prog (Query I) A) (l : Prog.Log (Query I)) (a : A)
    (h : ∀ j, Prog.verify (oracle (pointBar (f j))) p l = some a) :
    Prog.verify (oracle (pointBar (basket w f))) p l = some a := by
  have ok (j) : Prog.holds (oracle (pointBar (f j))) l = true ∧ Prog.replay p l = some a := by
    have e := h j
    unfold Prog.verify at e
    split at e
    · exact ⟨by assumption,e⟩
    · contradiction
  have hh : Prog.holds (oracle (pointBar (basket w f))) l = true := by
    apply List.all_eq_true.mpr
    rintro ⟨q,b⟩ hq
    apply beq_iff_eq.mpr
    exact keepAnswer hw f q b (fun j => beq_iff_eq.mp (List.all_eq_true.mp (ok j).1 (q,b) hq))
  simp only [Prog.verify,hh,ite_true,(ok 0).2]
end Mix

/-- One shared _compiled_ cut plan, clock, pen policy, source-labelled word and rule set. -/
structure PassSpec (I : Type) [DecidableEq I] where
  init : InitIncludePolicy
  rule : PenRule
  tie : PenTiePolicy
  times : List I
  log : Prog.Log (Query I)
  keys : List (Pivot I)
  cfg : SegRuleConfig
  start : Nat
  lo : Signature
  hi : Signature
  x : I
  y : I
  cert : CutPlan key keys cfg start lo hi x y

namespace PassSpec
variable {I : Type} [DecidableEq I]
def Accept (s : PassSpec I) (v : Tape I F) : Prop :=
  Prog.verify (oracle (pointBar v)) (readyQ s.init s.rule s.times) s.log = some (some s.keys) ∧
  s.cert.guards.all (Atom.test v) = true
instance (s : PassSpec I) (v : Tape I F) : Decidable (s.Accept v) := inferInstanceAs (Decidable (_ ∧ _))
def native (s : PassSpec I) (v : Tape I F) : Signature :=
  signature s.cfg s.start (parsePens s.rule (klineNormalize s.init (s.times.map (pointBar v))) s.tie)
def delta (s : PassSpec I) (v : Tape I F) := v s.x - v s.y
def pick (s : PassSpec I) (v : Tape I F) := if 0 ≤ s.delta v then s.hi else s.lo

theorem authentic (s : PassSpec I) {v : Tape I F} (h : s.Accept v) : s.native v = s.pick v := by
  have src (k : Slot I) : v (key k) = val (pointBar v) k := by rcases k with ⟨k,i⟩; cases k <;> rfl
  simpa only [native,pick,delta,sub_nonneg] using
    (cut_sound key v (pointBar v) src s.init s.rule s.tie s.times s.log s.cfg s.start s.lo s.hi s.x s.y h.1 s.cert.compiled h.2)

theorem closed (s : PassSpec I) {n} {w : Fin (n+1) → F} (hw : ∀ i, 0<w i) (f : Fin (n+1) → Tape I F)
    (h : ∀ i, s.Accept (f i)) : s.Accept (basket w f) := by
  refine ⟨keepWord hw f _ _ _ (fun i => (h i).1),List.all_eq_true.mpr ?_⟩
  intro a ha
  exact keepAtom hw f a (fun i => List.all_eq_true.mp (h i).2 a ha)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem deltaBasket (s : PassSpec I) {n} (w : Fin (n+1) → F) (f : Fin (n+1) → Tape I F) :
    s.delta (basket w f) = ∑ i, w i * s.delta (f i) := by
  simp only [delta,basket,mul_sub,Finset.sum_sub_distrib]
end PassSpec
end SectorTree
