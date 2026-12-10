import Reader
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import NerodeContract
import Chan.Proofs.PenInvariantsState
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Path Chan.Defs.Order Chan.Exec
open Chan.Proofs.PenInvariantsState
namespace R2.FinitePivot
universe u
variable {P:Type u} [LinearOrder P]
def barKey (a:Bar P):P×P:=(a.lo,a.hi)
theorem keyInj:Function.Injective (barKey (P:=P)):=by
 intro a b h;cases a;cases b;simpa [barKey] using h
def dirKey : Dir→Bool | .up=>true | .down=>false
theorem dirInj:Function.Injective dirKey:=by intro a b;cases a <;> cases b <;> simp [dirKey]
/-- 两个单点控制态，加三份合法区间。编码包含非自反区间的槽位，但实际状态只有 Bar。 -/
def code : State P→ Unit ⊕ ((P×P) ⊕ ((Bool×(P×P)) ⊕ Unit))
 | .start=>.inl ()
 | .solo a=>.inr (.inl (barKey a))
 | .going d a=>.inr (.inr (.inl (dirKey d,barKey a)))
 | .hit=>.inr (.inr (.inr ()))
theorem codeInj:Function.Injective (code (P:=P)):=by
 intro x y h;cases x <;> cases y <;> simp [code] at h ⊢ <;>
  first | exact keyInj h | exact ⟨dirInj h.1,keyInj h.2⟩
instance [Finite P]:Finite (State P):=Finite.of_injective code codeInj
theorem pivotBlank (n:Nat) (pol:InitIncludePolicy) (p:PenExecParams) (h:History (GridBar n)):
 (pivotView n pol p h).isEmpty=blank (klineNormalize pol h):=by
 let b:=klineNormalize pol h
 have eq:=penPivots_eq_nil_iff_scanLocalFractals_eq_nil p.rule b p.tie
 change (List.map _ (penPivots p.rule b p.tie)).isEmpty=(scanLocalFractals b).isEmpty
 simp only [List.isEmpty_map];apply Bool.eq_iff_iff.mpr
 simpa only [List.isEmpty_iff] using eq
theorem machineRefines (n:Nat) (pol:InitIncludePolicy) (p:PenExecParams):
 Refines (reader (P:=Fin n) pol) (fun h=>(pivotView n pol p h).isEmpty):=by
 intro h;exact (refinesBlank _ _).trans (pivotBlank _ _ _ _).symm
theorem readEq (n:Nat) (pol:InitIncludePolicy) (p:PenExecParams) (h:History (GridBar n)):
 (reader pol).eval h=(pivotView n pol p h).isEmpty:=machineRefines n pol p h
theorem sameFuture (n:Nat) (pol:InitIncludePolicy) (p:PenExecParams) (h h':History (GridBar n))
 (eq:(reader pol).run h=(reader pol).run h') (t:History (GridBar n)):
 (pivotView n pol p (h++t)).isEmpty=(pivotView n pol p (h'++t)).isEmpty:=by
 rw [←readEq n pol p _,←readEq n pol p _]
 unfold Machine.run at eq
 simp only [Machine.eval,Machine.run,List.foldl_append,eq]
theorem hitPersists (n:Nat) (pol:InitIncludePolicy) (p:PenExecParams) (h t:History (GridBar n))
 (hit:(pivotView n pol p h).isEmpty=false):(pivotView n pol p (h++t)).isEmpty=false:=by
 rw [←readEq n pol p _] at hit ⊢
 change read ((reader pol).run h)=false at hit
 have eq:(reader pol).run h=State.hit:=by cases hv:(reader pol).run h <;> simp_all [read];rfl
 change read ((h++t).foldl (step pol) State.start)=false
 rw [List.foldl_append,show h.foldl (step pol) State.start=.hit from eq]
 have fixed:∀l:List (GridBar n),l.foldl (step pol) .hit=.hit:=by intro l;induction l <;> simp [step, *]
 rw [fixed];rfl
end R2.FinitePivot
namespace Chan.Exec
open R2.FinitePivot
theorem pivotEmpty_finiteState (n:Nat) (pol:InitIncludePolicy) (p:PenExecParams):
 FiniteStateImpl (fun h=>(pivotView n pol p h).isEmpty):=
 ⟨reader pol,(inferInstance:Finite (State (Fin n))),machineRefines n pol p⟩
theorem not_penEmptyNerodeConj (pol:InitIncludePolicy) (p:PenExecParams):
 ¬PenEmptyNerodeConj pol p:=by
 rintro ⟨n,h⟩
 exact not_finiteStateImpl_of_nerodeInfinite _ h (pivotEmpty_finiteState n pol p)
#print axioms pivotEmpty_finiteState
#print axioms not_penEmptyNerodeConj
#print axioms R2.FinitePivot.hitPersists
end Chan.Exec
