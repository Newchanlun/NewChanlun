import Anchor
import ChanDyn.Thrust
import Chan.Proofs.DynamicsCrossing
open Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Limits Chan.Defs.Dynamics Chan.Hypotheses ChanDyn
namespace Q6
/-- 以 23 为离带观察时刻。正的距离服从双根为二分之一的二阶递推。 -/
def g (n:Nat) : ℚ := (7+6*(n:ℚ))*(1/2:ℚ)^n
def price (t:Nat):ℚ := if t<23 then h[t]?.getD 0 else 6+g (t-23)
theorem gp (n:Nat):0<g n := by unfold g; positivity
theorem gstep (n:Nat):g (n+2)=g (n+1)-g n/4 := by simp [g,pow_succ];ring
theorem gd (n:Nat):g n - g (n+1)=(1+6*(n:ℚ))*(1/2:ℚ)^(n+1) := by simp [g,pow_succ];ring
theorem past (n:Nat):price (23+n)=6+g n := by simp [price]
theorem shrinks (n:Nat):price (23+n+1)<price (23+n) := by
 rw [Nat.add_assoc,past,past]
 have e:=gd n
 have pos:0<(1+6*(n:ℚ))*(1/2:ℚ)^(n+1) := by positivity
 linarith
def vel : Nat → ℚ | 0=>0 | t+1=>price (t+1)-price t
def field (p:ℚ):ℚ:=if p<5 then (5-p)/4 else if 6<p then (6-p)/4 else 0
def ext (t:Nat):ℚ:=vel (t+1)-(1/4)*vel t-field (price t)
def m:ThrustModel where
 center:=zone
 position:=price
 velocity:=vel
 restoring:=field
 thrust:=ext
 rho:=1/4
 rhoBounds:=by decide +kernel
 kick:=by intro t;unfold ext;ring
 drift:=by intro t;change price (t+1)= price t+(price (t+1)-price t);ring
theorem prefixBound : prefixOf m.position 24=h ∧ m.velocity 23=5 ∧ m.position 23=13 := by decide +kernel
theorem edges : (m.center.lo,m.center.hi)=(5,6) := by decide +kernel
theorem elo : m.center.lo=5 := by decide +kernel
theorem ehi : m.center.hi=6 := by decide +kernel
theorem pointwise : ∀x:ℚ,(x<m.center.lo → 0<m.restoring x) ∧ (m.center.hi<x → m.restoring x<0) := by
 intro x;rw [elo,ehi];change (x<5 → 0<field x) ∧ (6<x → field x<0)
 constructor
 · intro hx;simp [field,hx]
 · intro hx;simp [field,hx,show ¬x<5 by linarith];linarith
theorem linear : LinearPullbackHyp m.center m.restoring (1/4) 0 := by
 refine ⟨by decide +kernel,by decide +kernel,?_⟩
 intro x;rw [elo,ehi];change (x<5 → _ ≤ field x) ∧ (6<x → field x ≤ _)
 constructor <;> intro hx
 · simp [field,hx];linarith
 · simp [field,hx,show ¬x<5 by linarith];linarith
theorem noUniform : ¬∃c:ℚ,PullbackHyp m.center m.restoring c := by
 rintro ⟨c,hc,r⟩
 have hx:6<6+c:=by linarith
 have e:= (r (6+c)).2 (show m.center.hi<6+c by simpa only [ehi] using hx)
 change field (6+c)≤ -c at e
 simp [field,hx,show ¬6+c<5 by linarith] at e
 linarith
theorem fieldAfter (n:Nat):field (price (23+n))= -g n/4 := by
 rw [past];have hh:=gp n
 simp [field,show ¬6+g n<5 by linarith,show 6<6+g n by linarith]
theorem noThrust (n:Nat):m.thrust (23+n)=0 := by
 cases n with
 | zero=>decide +kernel
 | succ n=>
   change (price (23+n+2)-price (23+n+1))-(1/4)*(price (23+n+1)-price (23+n))-field (price (23+(n+1)))=0
   rw [fieldAfter,Nat.add_assoc 23 n 2,Nat.add_assoc 23 n 1,past,past,past,gstep n];ring
theorem zeroBudget (n:Nat):BudgetBound m 23 n 0 0 := by
 constructor
 · simp [noThrust]
 · rfl
theorem outside (n:Nat):m.center.hi<m.position (23+n) := by
 rw [ehi];change 6<price (23+n);rw [past];linarith [gp n]
theorem never (deadline:Nat): ¬BoundedCrossingReturn m 23 deadline := by
 rintro ⟨k,hk⟩
 rcases hk with h|h
 · have e : m.center.lo ≤ m.position 23 := by decide +kernel
   exact e.not_gt h.1
 · exact (outside (k.val+1)).not_ge h.2
end Q6
