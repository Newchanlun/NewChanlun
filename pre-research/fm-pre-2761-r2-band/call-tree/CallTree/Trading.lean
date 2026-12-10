import CallTree.Market
open R2.SurfaceTowers
namespace R2.CallTree
noncomputable section
set_option maxRecDepth 10000
/-- 现金为单位基准、不付息；两风险资产不派息。持仓可为任意实数。 -/
def mark (cash shares calls s c:ℝ):ℝ:=cash+shares*s+calls*c
/-- 当下所选的一份组合须同时覆盖同一信息节点的每个后继，而非随下一笔换持仓。 -/
def SelfFinancing (W:Time→Leaf→ℝ):Prop :=
 ∀ (t:Pre)(w:Leaf),∃ cash shares calls:ℝ,
 W t.castSucc w=mark cash shares calls (stock t.castSucc w) (call t.castSucc w) ∧
 ∀v,seen t.castSucc v=seen t.castSucc w →
 W t.succ v=mark cash shares calls (stock t.succ v) (call t.succ v)

theorem markStep (t:Pre)(k a d:ℝ):
 mark k a d (stockR t.castSucc) (actual t.castSucc)=stay*mark k a d (stockR t.succ) (actual t.succ)+
 ∑z:Side,residual t z*mark k a d (underlying z) (sideCall z):=by
 have terms (z:Side):residual t z*mark k a d (underlying z) (sideCall z)=
   k*residual t z+a*(residual t z*underlying z)+d*(residual t z*sideCall z):=by unfold mark;ring
 rw [stockStep t,callStep t];simp_rw [terms]
 rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
 unfold mark
 have weightsum:∑z:Side,residual t z=1-stay:=by linarith [probs t]
 rw [weightsum];ring
theorem constantAfter {W:Time→Leaf→ℝ} (sf:SelfFinancing W) (t:Time)(j:Pre)(z:Side)(ht:j.val<t.val):
 W t (some (j,z))=W 81 (some (j,z)) := by
 have go:∀ t:Time,j.val<t.val → W t (some (j,z))=W 81 (some (j,z)):=by
  apply Fin.reverseInduction
  · intro _;rfl
  · intro i ih h
    change j.val < i.val at h
    let w:Leaf:=some (j,z)
    obtain ⟨k,a,d,h0,hnext⟩:=sf i w
    have h1:=hnext w rfl
    have e0:seen i.castSucc w=some (j,z):=ite_eq_left h
    have e1:seen i.succ w=some (j,z):=ite_eq_left (show j.val < i.val+1 by omega)
    rw [show stock i.castSucc w=underlying z by simp [stock,value,e0],
        show call i.castSucc w=sideCall z by simp [call,value,e0]] at h0
    rw [show stock i.succ w=underlying z by simp [stock,value,e1],
        show call i.succ w=sideCall z by simp [call,value,e1]] at h1
    exact h0.trans (h1.symm.trans (ih (by change j.val < i.val+1;omega)))
 exact go t ht
theorem fairWealth {W:Time→Leaf→ℝ} (sf:SelfFinancing W) : expectation (W 81)=W 0 none:=by
 apply uncondEval (live:=fun i=>W i none)
 refine ⟨rfl,?_⟩
 intro i
 obtain ⟨k,a,d,h0,hn⟩:=sf i none
 have h1:=hn none rfl
 have hz (z:Side):W 81 (some (i,z))=mark k a d (underlying z) (sideCall z):=by
   have n:=hn (some (i,z)) (by simp [seen])
   rw [←constantAfter sf i.succ i z (by simp)]
   simpa [stock,call,value,seen] using n
 change W i.castSucc none=stay*W i.succ none+∑z:Side,residual i z*W 81 (some (i,z))
 rw [h0,h1];simp_rw [hz];exact markStep i k a d
theorem noArbitrage {W:Time→Leaf→ℝ} (sf:SelfFinancing W) (h0:W 0 none=0)
 (nonneg:∀w,W 81 w≥0): ¬∃w,W 81 w>0 := by
 rintro ⟨w,hw⟩
 have hp:0<expectation (W 81):= Finset.sum_pos'
    (fun v _=>mul_nonneg (massPos v).le (nonneg v)) ⟨w,Finset.mem_univ w,mul_pos (massPos w) hw⟩
 rw [fairWealth sf,h0] at hp;exact lt_irrefl _ hp
#print axioms noArbitrage
end
end R2.CallTree
