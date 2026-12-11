import Probe
open Multi
namespace CQ
def SameCtx {Y : Type} (observe : Hist → Y) (h k : Hist) : Prop :=
  ∀ c : Ctx, observe (c.run h) = observe (c.run k)
def SameHalf {Y : Type} (observe : Hist → Y) (h k : Hist) : Prop :=
  ∀ s : Hist, observe (half h s) = observe (half k s)
def accurate {Y : Type} (o : Hist → Y) := ∀ a b, o a=o b ↔ up (code a)=up (code b)

theorem exactHalf {Y} {o : Hist → Y} (ho : accurate o) (h k : Hist) :
    SameHalf o h k ↔ code h=code k := by
  constructor
  · intro all; by_contra ne
    let j := pick (code h) (code k)
    let s := sibling j (code h) (code k)
    exact (separateAt j h k (picked ne)) ((ho _ _).mp (all s))
  · intro eq s; apply (ho _ _).mpr
    rw [halfCode,halfCode,eq]
theorem contextIff {Y} {o : Hist → Y} (ho : accurate o) (h k : Hist) :
    SameCtx o h k ↔ code h=code k := by
  constructor
  · intro all; exact (exactHalf ho h k).mp (fun s => all (halfCtx s))
  · intro eq c; apply (ho _ _).mpr
    rw [c.commutes,c.commutes,eq]

def native : Hist → QSC.Signature := fun h => sig h.val
def full (h : Hist) := br h.val
def closedTail (h : Hist) := ended h.val
theorem sigAcc : accurate native := by
  intro h k
  unfold native
  rw [nativeSig,nativeSig]
  cases up (code h) <;> cases up (code k) <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,Multi.Patch.distinct,Ne.symm Multi.Patch.distinct,
      Bool.true_eq_false]
private theorem tagAcc (u v : Bool) : tag u=tag v ↔ u=v := by cases u <;> cases v <;> decide
theorem fullAcc : accurate full := by intro a b; unfold full; rw [fullRead,fullRead]; exact tagAcc _ _
theorem endedAcc : accurate closedTail := by intro a b; unfold closedTail; rw [endedRead,endedRead]; exact tagAcc _ _
theorem nativeQuot (h k : Hist) : SameCtx native h k ↔ code h=code k := contextIff sigAcc h k
theorem justOneLevel (h k : Hist) : SameCtx native h k ↔ SameHalf native h k :=
  (nativeQuot h k).trans (exactHalf sigAcc h k).symm
theorem fullQuot (h k : Hist) : SameCtx full h k ↔ code h=code k := contextIff fullAcc h k
theorem endedQuot (h k : Hist) : SameCtx closedTail h k ↔ code h=code k := contextIff endedAcc h k

def contextual : Setoid Hist where
  r := SameCtx native
  iseqv := ⟨fun _ _ => rfl,fun e c => (e c).symm,fun e f c => (e c).trans (f c)⟩
/-- Reached carriers, not a free model: every pair is realized on the 242-tick native input. -/
def quotientPlane : Quotient contextual ≃ M where
  toFun := Quotient.lift code (fun _ _ e => (nativeQuot _ _).mp e)
  invFun m := Quotient.mk contextual (realize m)
  left_inv := by
    intro q; induction q using Quotient.inductionOn with
    | _ h => exact Quotient.sound ((nativeQuot _ _).mpr (rightInverse (code h)))
  right_inv := rightInverse

/-- Every sufficient representation that computes even just the equal-weight binary node and
    its current signature must retain the pair. No injectivity/continuity assumption on S. -/
theorem necessary {S Y : Type} (enc : Hist → S) (mix : S → S → S) (dec : S → Y)
    (o : Hist → Y) (ho : accurate o) (compose : ∀ a b, enc (half a b) = mix (enc a) (enc b))
    (read : ∀ a, dec (enc a)=o a) {h k : Hist} (eq : enc h=enc k) : code h=code k := by
  apply (exactHalf ho h k).mp
  intro s; rw [←read,←read,compose,compose,eq]
theorem recoverRepresentation {S Y : Type} (enc : Hist → S) (mix : S → S → S) (dec : S → Y)
    (o : Hist → Y) (ho : accurate o) (compose : ∀ a b, enc (half a b) = mix (enc a) (enc b))
    (read : ∀ a, dec (enc a)=o a) :
    ∃! recover : Set.range enc → M, ∀ h, recover ⟨enc h,h,rfl⟩ = code h := by
  classical
  let recover := fun (s : Set.range enc) => code s.property.choose
  have works (h : Hist) : recover ⟨enc h,h,rfl⟩ = code h :=
    necessary enc mix dec o ho compose read (Exists.choose_spec (show ∃ x,enc x=enc h from ⟨h,rfl⟩))
  refine ⟨recover,works,?_⟩
  rintro g good; funext ⟨s,h,eq⟩; subst s; exact (good h).trans (works h).symm
end CQ
