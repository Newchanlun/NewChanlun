import GreeksTower.Market
import Mathlib.Tactic.FinCases
open R2.SurfaceTowers
namespace R2.CallTree
abbrev Time := Fin 82
abbrev Pre := Fin 81
abbrev Side := Fin 3
noncomputable abbrev stay : ℝ := 1/200
def underlying : Side→ℝ := ![0,900,6000]
def payoff (s:ℝ):ℝ:=max (s-900) 0
def sideCall (z:Side):ℝ:=payoff (underlying z)
noncomputable def bary (s c:ℝ) : Side→ℝ :=
 ![1-(s-c)/900, (s-6000*c/5100)/900, c/5100]
noncomputable def b (t:Time):Side→ℝ:=bary (stockR t) (actual t)
noncomputable def residual (t:Pre) (z:Side):ℝ := b t.castSucc z-stay*b t.succ z
theorem barySum (s c:ℝ) : ∑ z:Side,bary s c z=1 := by
 rw [Fin.sum_univ_three];simp [bary];ring
theorem baryStock (s c:ℝ) : ∑ z:Side,bary s c z*underlying z=s := by
 rw [Fin.sum_univ_three];simp [bary,underlying];ring
theorem baryCall (s c:ℝ) : ∑ z:Side,bary s c z*sideCall z=c := by
 rw [Fin.sum_univ_three];norm_num [bary,sideCall,payoff,underlying]
theorem pathCap (t:Time) : 1000≤stockR t ∧
 stockR t-900+5*(tauQ t:ℝ)≤actual t ∧ actual t≤806 := by
 obtain ⟨hs,_,_,_,hc⟩:=allInputs.1 t
 have hs':1000≤stockR t:=by unfold stockR;exact_mod_cast hs
 have hc': (codeQ t:ℝ)≤806:=by exact_mod_cast hc
 have a:=remainderMono hc';change (codeQ t:ℝ)-phi (codeQ t)≤806-phi 806 at a
 have d:=liftStrict.monotone hc'
 have hv:(codeQ t:ℝ)=stockR t-900+5*(tauQ t:ℝ):=by unfold stockR codeQ;push_cast;rfl
 rw [codeToPrice];change _∧_≤lift (codeQ t:ℝ) ∧ lift (codeQ t:ℝ)≤806
 unfold lift at d ⊢;exact ⟨hs',by linarith,by linarith⟩
theorem bNonneg (t:Time)(z:Side) : 0≤b t z := by
 obtain ⟨hs,hl,hu⟩:=pathCap t
 have ht:0≤(tauQ t:ℝ):=by exact_mod_cast (allInputs.1 t).2.2.1
 fin_cases z <;> simp [b,bary] <;> linarith
theorem bLe (t:Time)(z:Side): b t z≤1 := by
 rw [←barySum (stockR t) (actual t)]
 exact Finset.single_le_sum (f:=b t) (fun x _=>bNonneg t x) (Finset.mem_univ z)
theorem bInterior (t:Pre) (z:Side) : stay<b t.castSucc z := by
 obtain ⟨hs,hl,hu⟩:=pathCap t.castSucc
 have ht:1≤(tauQ t.castSucc:ℝ):=by
   have h:∀i:Pre,1≤tauQ i.castSucc:=by decide +kernel
   exact_mod_cast h t
 fin_cases z <;> simp [b,bary,stay] <;> linarith
theorem residualPos (t:Pre)(z:Side):0<residual t z:=by
 have h:=bInterior t z;have h':=bLe t.succ z
 unfold residual;unfold stay at h ⊢;linarith
theorem probs (t:Pre):stay+∑ z:Side,residual t z=1:=by
 simp only [residual,Finset.sum_sub_distrib,←Finset.mul_sum,b,barySum];ring
theorem stockStep (t:Pre):stockR t.castSucc=stay*stockR t.succ+∑z:Side,residual t z*underlying z:=by
 simp only [residual,sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,b,baryStock];ring
theorem callStep (t:Pre):actual t.castSucc=stay*actual t.succ+∑z:Side,residual t z*sideCall z:=by
 simp only [residual,sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,b,baryCall];ring
#print axioms residualPos
#print axioms callStep
end R2.CallTree
