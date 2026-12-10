import Orbit
open Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Limits Chan.Defs.Dynamics Chan.Hypotheses ChanDyn
namespace Q6
/-- 主线用二阶差分扣除位置场，其残余量与有阻尼推力模型的外推力不能直接混称。 -/
def residual (M:ThrustModel)(t:Nat):ℚ :=
 (M.position (t+2)-M.position (t+1))-(M.position (t+1)-M.position t)-M.restoring (M.position (t+1))
theorem residualEq (M:ThrustModel)(t:Nat):
 residual M t=M.thrust (t+1)-(1-M.rho)*(M.position (t+1)-M.position t) := by
 have h₁:M.position (t+1)-M.position t=M.velocity (t+1) := by linarith [M.drift t]
 have h₂:M.position (t+2)-M.position (t+1)=M.velocity (t+2) := by linarith [M.drift (t+1)]
 unfold residual;rw [h₂,h₁,M.kick (t+1)];ring
theorem residualAt (n:Nat):residual m (23+n)=(3/4)*(price (23+n)-price (23+(n+1))) := by
 rw [residualEq,Nat.add_assoc 23 n 1,noThrust (n+1)]
 change 0-(1-1/4)*(price (23+(n+1))-price (23+n))=_
 ring
theorem spent (n:Nat):
 (Finset.range n).sum (fun i=>max 0 (residual m (23+i)))=(3/4)*(price 23-price (23+n)) := by
 induction n with
 | zero=>simp
 | succ n ih=>
   rw [Finset.sum_range_succ,ih,residualAt]
   have hh:=shrinks n;rw [Nat.add_assoc] at hh
   rw [max_eq_right (show 0≤3/4*(price (23+n)-price (23+(n+1))) by linarith)]
   ring
theorem exhaustion : ExhaustionHyp (residual m) .up 23 (21/4) := by
 refine ⟨by norm_num,?_⟩
 intro n;change (Finset.range n).sum (fun i=>max 0 (residual m (23+i)))≤21/4
 rw [spent,past,show price 23=13 by decide +kernel];linarith [gp n]
theorem gbound (n:Nat):g (n+1)≤(13/2)*(3/4)^n := by
 induction n with
 | zero=>decide +kernel
 | succ n ih=>
   have id : 3/4*g (n+1)-g (n+2)=(1+6*(n:ℚ))/8*(1/2:ℚ)^n := by simp [g,pow_succ];ring
   have nonneg : 0≤(1+6*(n:ℚ))/8*(1/2:ℚ)^n := by positivity
   change g (n+2)≤(13/2)*(3/4)^(n+1)
   rw [pow_succ]
   linarith
theorem arbitraryClose (ε:ℚ)(he:0<ε):∃n:Nat,0<m.position (23+n)-m.center.hi ∧
 m.position (23+n)-m.center.hi<ε := by
 obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0<ε/(13/2) by positivity) (show (3/4:ℚ)<1 by norm_num)
 refine ⟨k+1,?_,?_⟩
 · linarith [outside (k+1)]
 · rw [ehi];change price (23+(k+1))-6<ε
   rw [past];linarith [gbound k]
/-- 直接接主线的充分条件。在同一推力模型、同一价格、同一核上，两侧都变成所要求的越沿谓词。 -/
theorem sufficient (M:ThrustModel)(s:Nat)(side:Dir)(B c:ℚ)
 (hout:match side with | .up=>M.center.hi<M.position s | .down=>M.position s<M.center.lo)
 (he:ExhaustionHyp (residual M) side s B)(hp:PullbackHyp M.center M.restoring c):
 ∃D,BoundedCrossingReturn M s D := by
 obtain ⟨t,ht,hx⟩:=Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback_raw
  M.position s side M.center M.restoring B c he hp
 refine ⟨t-s,⟨t-s-1,by omega⟩,?_⟩
 dsimp only
 rw [show s+(t-s-1)+1=t by omega]
 cases side with
 | up=>exact Or.inr ⟨hout,hx⟩
 | down=>exact Or.inl ⟨hout,hx⟩
end Q6
