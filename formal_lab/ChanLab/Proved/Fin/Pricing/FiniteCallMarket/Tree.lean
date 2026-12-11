module

public import ChanLab.Proved.Fin.Pricing.GreeksTwoRows.Prices
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FinCases

/-! # 用一份全支撑概率为两项资产配平

指定行情继续一步的概率是 1/200；若离开，股价固定在 0、900 或 6000 至到期。
`treeLaw` 是 244 个叶上的同一份 PMF。`childFractions` 从叶质量读回各步条件概率。
`cond` 是当前信息原子中以这些质量加权的有限条件均值。
模型与递推取自 #2761 TO1-F2 已审 CallTree 的 Weights、Atoms、Replay。
-/

open ChanLab.Fin.GreeksTwoRows
namespace ChanLab.Fin.FiniteCallMarket

@[expose] public section
noncomputable section

set_option maxRecDepth 10000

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
 have a:=remainderStrict.monotone hc';change (codeQ t:ℝ)-phi (codeQ t)≤806-phi 806 at a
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

abbrev Leaf := Option (Pre × Side)

def mass : Leaf→ℝ
 | none => stay^81
 | some (j,z)=>stay^j.val*residual j z

theorem massPos (w:Leaf):0<mass w:=by
 rcases w with _|⟨j,z⟩
 · exact pow_pos (by norm_num [stay]) _
 · exact mul_pos (pow_pos (by norm_num [stay]) _) (residualPos j z)

theorem numberLeaves : Fintype.card Leaf=244 := by simp [Leaf,Pre,Side]

/-- 到 t 时已离轨就知道时间/支路；未离轨的所有叶仍在同一信息原子。 -/
def seen (t:Time) : Leaf→Leaf
 | none=>none
 | some (j,z)=>if j.val<t.val then some (j,z) else none

theorem refine (t:Pre) (u v:Leaf) (h:seen t.succ u=seen t.succ v):seen t.castSucc u=seen t.castSucc v:=by
 have tower (w:Leaf):seen t.castSucc (seen t.succ w)=seen t.castSucc w:=by
  rcases w with _|⟨j,z⟩
  · rfl
  · by_cases a:j.val<t.val
    · simp [seen,a,show j.val<t.val+1 by omega]
    · by_cases b:j.val<t.val+1 <;> simp [seen,a,b]
 rw [←tower u,←tower v,h]

def spineSum (t:Time) (F:Leaf→ℝ) : ℝ :=
 mass none*F none + ∑ j:Pre, if t.val≤j.val then ∑z:Side,mass (some (j,z))*F (some (j,z)) else 0

def atomSum (t:Time) (w:Leaf) (F:Leaf→ℝ) : ℝ :=
 ∑ v:Leaf, if seen t v = seen t w then mass v*F v else 0

def expectation (F:Leaf→ℝ):ℝ:=∑ v, mass v*F v

def cond (t:Time) (w:Leaf) (F:Leaf→ℝ):ℝ:=
 atomSum t w F / atomSum t w (fun _=>1)

theorem spineSplit (t:Pre) (F:Leaf→ℝ):
 spineSum t.castSucc F=spineSum t.succ F + ∑ z:Side,mass (some (t,z))*F (some (t,z)):=by
 let g (j:Pre):=∑z:Side,mass (some (j,z))*F (some (j,z))
 have split (j:Pre) :
  (if t.val≤j.val then g j else 0)=
  (if t.val+1≤j.val then g j else 0)+(if j=t then g j else 0):=by
    by_cases e:j=t
    · subst j;simp
    · have ne:j.val≠t.val:=by intro h;exact e (Fin.ext h)
      by_cases h:t.val≤j.val <;> simp [e,h,show (t.val+1≤j.val)↔(t.val≤j.val) by omega]
 change mass none*F none+(∑ j:Pre,if t.val≤j.val then g j else 0)=
    (mass none*F none+∑ j:Pre,if t.val+1≤j.val then g j else 0)+g t
 simp_rw [split,Finset.sum_add_distrib]
 simp [add_assoc]

theorem spineLast (F:Leaf→ℝ):spineSum 81 F=mass none*F none:=by
 have h (j:Pre):¬81≤j.val:=by omega
 simp [spineSum,h]

theorem spineZero (F:Leaf→ℝ):spineSum 0 F=expectation F:=by
 rw [expectation,Fintype.sum_option,Fintype.sum_prod_type];simp [spineSum]

def Backward (F:Leaf→ℝ) (live:Time→ℝ) := live 81=F none ∧ ∀t:Pre,
 live t.castSucc=stay*live t.succ+∑z:Side,residual t z*F (some (t,z))

theorem spineEval {F:Leaf→ℝ} {live:Time→ℝ} (h:Backward F live)(t:Time):
 spineSum t F=stay^t.val*live t:=by
 apply Fin.reverseInduction (motive:=fun t:Time=>spineSum t F=stay^t.val*live t) _ _ t
 · change spineSum 81 F=stay^81*live 81;rw [spineLast,h.1];rfl
 · intro i ih
   rw [spineSplit,ih,h.2 i]
   simp only [Fin.val_succ,Fin.val_castSucc,pow_succ,mass,mul_assoc,←Finset.mul_sum,mul_add]

theorem oneBack : Backward (fun _=>1) (fun _=>1) := by
 refine ⟨rfl,fun t=>?_⟩;simpa using (probs t).symm

theorem total : ∑ w:Leaf,mass w=1:=by
 have h:=spineEval oneBack 0;rw [spineZero] at h;simpa [expectation] using h

theorem uncondEval {F:Leaf→ℝ} {live:Time→ℝ} (h:Backward F live):expectation F=live 0:=by
 have a:=spineEval h 0;rw [spineZero] at a;simpa using a

theorem liveAtom {t:Time}{w:Leaf} (h:seen t w=none) (F:Leaf→ℝ):
 atomSum t w F=spineSum t F:=by
 rw [atomSum,h,Fintype.sum_option,Fintype.sum_prod_type]
 simp only [seen,ite_true]
 unfold spineSum;congr 1
 apply Finset.sum_congr rfl;intro j _
 by_cases hj:j.val<t.val <;> simp [hj, show (t.val≤j.val)↔¬(j.val<t.val) by omega]

theorem sideAtom {t:Time}{w:Leaf}{j:Pre}{z:Side} (h:seen t w=some (j,z)) (F:Leaf→ℝ):
 atomSum t w F=mass (some (j,z))*F (some (j,z)):=by
 have e (v:Leaf):seen t v=some (j,z) ↔ v=some (j,z):=by
  rcases w with _|⟨a,b⟩
  · simp [seen] at h
  · simp only [seen] at h
    split at h
    · obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj h)
      rcases v with _|⟨c,d⟩
      · simp [seen]
      · by_cases hc:c.val<t.val
        · simp [seen,hc]
        · simp [seen,hc];intro he;subst c;contradiction
    · contradiction
 rw [atomSum,h];simp_rw [e];simp

theorem atAllNodes {F:Leaf→ℝ}{live:Time→ℝ} (h:Backward F live) (t:Time) (w:Leaf):
 cond t w F= match seen t w with | none=>live t | some j=>F (some j) := by
 unfold cond
 cases e:seen t w with
 | none=>
  rw [liveAtom e,liveAtom e,spineEval h,spineEval oneBack]
  have hp:0<stay^t.val:=pow_pos (by norm_num [stay]) _;field_simp
 | some p=>
  obtain ⟨j,z⟩:=p
  rw [sideAtom e,sideAtom e]
  have hp:0<mass (some (j,z)):=massPos _;field_simp

/-- 一份在 244 个叶上归一的概率分布；真实测度也可直接取此分布。 -/
def treeLaw : PMF Leaf := PMF.ofFintype (fun w=>ENNReal.ofReal (mass w)) (by
 rw [←ENNReal.ofReal_sum_of_nonneg (fun w _=>(massPos w).le),total];simp)

theorem treeLawAt (w:Leaf) : (treeLaw w).toReal=mass w:=ENNReal.toReal_ofReal (massPos _).le

theorem spineMass (t:Time):atomSum t none (fun _=>1)=stay^t.val:=by
 rw [liveAtom (w:=none) rfl,spineEval oneBack];simp

theorem childFractions (t:Pre):
 atomSum t.succ none (fun _=>1)/atomSum t.castSucc none (fun _=>1)=stay ∧
 ∀z:Side,mass (some (t,z))/atomSum t.castSucc none (fun _=>1)=residual t z := by
 have h:(0:ℝ)<stay^t.val:=pow_pos (by norm_num [stay]) _
 rw [spineMass,spineMass]
 constructor
 · change stay^(t.val+1)/stay^t.val=stay;rw [pow_succ];field_simp
 · intro z;change (stay^t.val*residual t z)/stay^t.val=residual t z;field_simp

/-- 每叶的 PMF 质量都严格为正，包括 81 步连续留在指定路径的那一叶。 -/
theorem fullSupport (w : Leaf) : 0 < (treeLaw w).toReal := by
  rw [treeLawAt]
  exact massPos w

theorem spineProbability : (treeLaw none).toReal = (1/200 : ℝ)^81 ∧
    0 < (treeLaw none).toReal := ⟨by rw [treeLawAt]; rfl, fullSupport none⟩

end
end
end ChanLab.Fin.FiniteCallMarket
