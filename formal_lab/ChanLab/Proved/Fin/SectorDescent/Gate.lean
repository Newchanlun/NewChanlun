module

public import ChanLab.Proved.Base.SegmentCut
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat

/-! 点价票逐问核同源；固定正权加总同时保持源票和价档背景，不要求权重和为一。 -/

@[expose] public section

namespace ChanLab.Fin.SectorDescent
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ChanLab.Base ChanLab.Base.SegmentCut ChanLab.Base.QueryCertificate ChanLab.Base.SegmentCertificate
abbrev Tape (I : Type) (F : Type := ℚ) := I → F
abbrev pointBar {I F : Type} [LinearOrder F] (v : Tape I F) (i : I) : Bar F := ⟨v i,v i,le_rfl⟩
abbrev key {I : Type} (s : Slot I) := s.2
variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
def basket {I : Type} {n : Nat} (w : Fin (n+1) → F) (f : Fin (n+1) → Tape I F) : Tape I F :=
  fun i => ∑ j, w j * f j i

section Mix
variable {I : Type} {n : Nat} {w : Fin (n+1) → F} (hw : ∀ j, 0 < w j) (f : Fin (n+1) → Tape I F)
include hw
theorem keepLE {a b : I} (h : ∀ j, f j a ≤ f j b) : basket w f a ≤ basket w f b :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i).le)
theorem keepLT {a b : I} (h : ∀ j, f j a < f j b) : basket w f a < basket w f b :=
  Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => mul_lt_mul_of_pos_left (h i) (hw i))

omit hw [Field F] [IsStrictOrderedRing F] in
theorem pricePt (v : Tape I F) (s : Side) (a : I) : price (pointBar v) s a = v a := by
  cases s <;> rfl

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

theorem keepWord [DecidableEq I] {A : Type} (p : Prog (Query I) A) (l : Prog.Log (Query I)) (a : A)
    (h : ∀ j, Prog.verify (oracle (pointBar (f j))) p l = some a) :
    Prog.verify (oracle (pointBar (basket w f))) p l = some a := by
  have ok (j : Fin (n+1)) : Prog.holds (oracle (pointBar (f j))) l = true ∧ Prog.replay p l = some a := by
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

structure PassSpec (n : Nat) where
  init : InitIncludePolicy
  rule : PenRule
  tie : PenTiePolicy
  log : Receipt n
  keys : List (Pivot (Fin n))
  cfg : SegRuleConfig
  start : Nat
  lo : Signature
  hi : Signature
  x : Fin n
  y : Fin n
  cert : CutPlan key keys cfg start lo hi x y

namespace PassSpec
variable {m : Nat}
def Accept (s : PassSpec m) (v : Tape (Fin m) F) : Prop :=
  Prog.verify (oracle (pointBar v)) (readyQ s.init s.rule (List.finRange m)) s.log = some (some s.keys) ∧
  s.cert.guards.all (Atom.test v) = true
instance (s : PassSpec m) (v : Tape (Fin m) F) : Decidable (s.Accept v) := inferInstanceAs (Decidable (_ ∧ _))
def nativeSig (s : PassSpec m) (v : Tape (Fin m) F) : Signature :=
  signature s.cfg s.start (parsePens s.rule (klineNormalize s.init ((List.finRange m).map (pointBar v))) s.tie)
def delta (s : PassSpec m) (v : Tape (Fin m) F) := v s.x - v s.y
def pick (s : PassSpec m) (v : Tape (Fin m) F) := if 0 ≤ s.delta v then s.hi else s.lo

theorem authentic (s : PassSpec m) {v : Tape (Fin m) F} (h : s.Accept v) : s.nativeSig v = s.pick v := by
  have src (k : Slot (Fin m)) : v (key k) = slotPrice (pointBar v) k := by rcases k with ⟨k,i⟩; cases k <;> rfl
  simpa only [nativeSig,pick,delta,sub_nonneg] using
    (cut_sound key v (pointBar v) src s.init s.rule s.tie s.log s.cfg s.start s.lo s.hi s.x s.y h.1 s.cert.compiled h.2)

theorem closed (s : PassSpec m) {n : Nat} {w : Fin (n+1) → F} (hw : ∀ i, 0<w i) (f : Fin (n+1) → Tape (Fin m) F)
    (h : ∀ i, s.Accept (f i)) : s.Accept (basket w f) := by
  refine ⟨keepWord hw f _ _ _ (fun i => (h i).1),List.all_eq_true.mpr ?_⟩
  intro a ha
  exact keepAtom hw f a (fun i => List.all_eq_true.mp (h i).2 a ha)

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem deltaBasket (s : PassSpec m) {n : Nat} (w : Fin (n+1) → F) (f : Fin (n+1) → Tape (Fin m) F) :
    s.delta (basket w f) = ∑ i, w i * s.delta (f i) := by
  simp only [delta,basket,mul_sub,Finset.sum_sub_distrib]
/-- 以低侧行情记录真实来源票；三份参考带分别给严格低、等、高三臂的价档。
    三个模型的结构、签名及共同背景能编译才出票。实际使用仍须验目标的叶票。 -/
def issue? (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (cfg : SegRuleConfig)
    (start : Nat) (x y : Fin m) (ref : Three (Tape (Fin m) F)) : Option (PassSpec m) := do
  let js := List.finRange m
  let program := readyQ p r js
  let o := oracle (pointBar ref.low)
  let ks ← Prog.run o program
  let z₁ ← draft (pointBar ref.low) ks
  let z₂ ← draft (pointBar ref.tie) ks
  let z₃ ← draft (pointBar ref.high) ks
  guard (ref.low x < ref.low y ∧ ref.tie x = ref.tie y ∧ ref.high y < ref.high x)
  let lo := modelSig cfg start z₁
  let hi := modelSig cfg start z₂
  let c ← certifyCut key ks cfg start lo hi x y ⟨z₁,z₂,z₃⟩
  let s : PassSpec m := ⟨p,r,tie,Prog.record o program,ks,cfg,start,lo,hi,x,y,c⟩
  guard (s.Accept ref.low ∧ s.Accept ref.tie ∧ s.Accept ref.high)
  return s

omit [Field F] [IsStrictOrderedRing F] in
/-- 成功出票绑定参考带真实录制的原笔程序、完整来源回执和返回键，而非只绑定笔数。 -/
theorem issue_source (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (cfg : SegRuleConfig)
    (start : Nat) (x y : Fin m) (ref : Three (Tape (Fin m) F)) {s : PassSpec m}
    (issued : issue? p r tie cfg start x y ref = some s) :
    let prog := readyQ p r (List.finRange m)
    let o := oracle (pointBar ref.low)
    s.init = p ∧ s.rule = r ∧ s.log = Prog.record o prog ∧ Prog.run o prog = some s.keys := by
  obtain ⟨ks,hk,h⟩ := Option.bind_eq_some_iff.mp issued
  obtain ⟨z₁,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z₂,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z₃,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨c,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  exact ⟨rfl,rfl,rfl,hk⟩
end PassSpec
end ChanLab.Fin.SectorDescent
