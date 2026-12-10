import CallTree.Weights
open R2.SurfaceTowers
namespace R2.CallTree
noncomputable section
set_option maxRecDepth 10000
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
#print axioms total
#print axioms atAllNodes
end
end R2.CallTree
