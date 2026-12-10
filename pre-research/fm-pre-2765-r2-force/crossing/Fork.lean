import Result
open Chan.Defs.Alt Chan.Defs.Limits Chan.Defs.Dynamics Chan.Hypotheses ChanDyn
namespace Q6
/-- 同前缀另一延拓：24 触沿，此后回到 13。保持相同惯性参数及回复场。 -/
def other (t:Nat):ℚ:=if t<24 then price t else if t=24 then 6 else 13
def ov : Nat → ℚ | 0=>0 | t+1=>other (t+1)-other t
def m₂:ThrustModel where
 center:=m.center
 position:=other
 velocity:=ov
 restoring:=field
 thrust:=fun t=>ov (t+1)-(1/4)*ov t-field (other t)
 rho:=1/4
 rhoBounds:=m.rhoBounds
 kick:=by intro t;ring
 drift:=by intro t;change other (t+1)=other t+(other (t+1)-other t);ring
theorem pref₂ : prefixOf m₂.position 24=prefixOf m.position 24 := by decide +kernel
theorem crossed₂ : BoundedCrossingReturn m₂ 23 1 := ⟨0,Or.inr ⟨by decide +kernel,by decide +kernel⟩⟩
theorem residual₂ (n:Nat):residual m₂ (25+n)=7/4 := by
 change (other (25+n+2)-other (25+n+1))-(other (25+n+1)-other (25+n))-field (other (25+n+1))=_
 simp [other,show ¬25+n+2<24 by omega,show ¬25+n+2=24 by omega,show ¬25+n+1<24 by omega,
  show ¬25+n+1=24 by omega,show ¬25+n<24 by omega,show ¬25+n=24 by omega];norm_num [field]
theorem noExhaustion₂ (B:ℚ):¬ExhaustionHyp (residual m₂) .up 23 B := by
 intro hh
 let term := fun i:Nat=>max (0:ℚ) (residual m₂ (23+i))
 have bound (n:Nat): (Finset.range n).sum term ≤ B := hh.2 n
 have hb (n:Nat): (7/4:ℚ)*n ≤ (Finset.range (n+2)).sum term := by
  induction n with
  | zero=>
    simp only [Nat.cast_zero,mul_zero]
    exact Finset.sum_nonneg fun j _ => le_max_left _ _
  | succ n ih=>
    rw [Finset.sum_range_succ]
    have e : term (n+2)=7/4 := by
     dsimp [term];rw [show 23+(n+2)=25+n by omega,residual₂];norm_num
    change _ ≤ (Finset.range (n+2)).sum term + term (n+2)
    rw [e];push_cast;linarith
 obtain ⟨n,hn⟩ := exists_nat_gt (B/(7/4))
 linarith [hb n,bound (n+2)]
theorem sameSignalDifferentFuture :
 forceWeaker .strict spec (prefixOf m₂.position 24) .up=true ∧
 BoundedCrossingReturn m₂ 23 1 ∧ (∀D,¬BoundedCrossingReturn m 23 D) ∧
 (∀B,¬ExhaustionHyp (residual m₂) .up 23 B) := by
 rw [pref₂,prefixBound.1]
 exact ⟨by decide +kernel,crossed₂,never,noExhaustion₂⟩
#print axioms sameSignalDifferentFuture
end Q6
