import Protected
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future
namespace R2.TernObs
theorem passDom {a b u v:Fr F} (start:Dom a b) (win:hit (mark a) (mark u)) (best:Dom u v):hit (mark b) (mark v):=by
 obtain ⟨ab,h⟩:=start;obtain ⟨uv,j⟩:=best
 have neq:a.kind≠u.kind:=win.1
 have q:=win.2
 refine ⟨(fun eq=>neq (ab.trans (eq.trans uv.symm))),?_⟩
 change advances (if b.kind=.bottom then .up else .down) b.extreme v.extreme=true
 change advances (if a.kind=.bottom then .up else .down) a.extreme u.extreme=true at q
 cases ka:a.kind with
 | top=>
   have ku:u.kind=.bottom:=by cases k:u.kind <;> simp_all
   have kb:=ab.symm.trans ka
   simp only [ka,ku,kb,advances,reduceCtorEq,ite_false,ite_true,decide_eq_true_eq] at h j q ⊢
   exact j.trans_lt (q.trans_le h)
 | bottom=>
   have ku:u.kind=.top:=by cases k:u.kind <;> simp_all
   have kb:=ab.symm.trans ka
   simp only [ka,ku,kb,advances,reduceCtorEq,ite_false,ite_true,decide_eq_true_eq] at h j q ⊢
   exact h.trans_lt (q.trans_le j)
theorem monotoneGate (a b:Fr F) (xs ys:List (Fr F)) (h:Emb (a::xs) (b::ys)) (start:Dom a b)
 (old:live ((a::xs).map mark)):live ((b::ys).map mark):=by
 cases xs with
 | nil=>exact old.elim
 | cons c tail=>
   obtain ⟨u,hu,hitU⟩:=old
   obtain ⟨p,hm,eq⟩:=List.mem_map.mp hu
   have z:p∈(a::c::tail).drop 2:=hm
   obtain ⟨q,mem,d⟩:=embMem2 h z
   cases ys with
   | nil=>simp at mem
   | cons y ys=>exact ⟨mark q,List.mem_map.mpr ⟨q,mem,rfl⟩,passDom start (eq ▸ hitU) d⟩
/-- 若锚已通过段空门又被一次真实修补消除，此步必须在最前面插一端。
    单纯换优、补尾、内插两点或递归的内部修补，均不能消除这次通过。 -/
theorem onlyPre (tie:PenTiePolicy) (e:Fr F→Fr F→Bool) (pool:List (Fr F)) (a b:Fr F) (t ys:List (Fr F))
 (rep:penPivots.penRepair tie e pool none (a::b::t)=some ys)
 (yes:live ((a::b::t).map mark)) (no:¬live (ys.map mark)):
 ∃p,beforeChoice e pool none a b=some p:=by
 have emb:=repairEmbed _ _ _ _ _ _ rep
 rw [fullSlot] at rep
 cases pre:beforeChoice e pool none a b with
 | some p=>exact ⟨_,rfl⟩
 | none=>
   exfalso;apply no
   simp only [slot,pre] at rep
   cases choice:preferChoice tie e pool none a b with
   | some x=>
     simp only [choice,Option.some.injEq] at rep;subst ys;unfold preferChoice at choice
     have q:=List.find?_some choice
     exact monotoneGate a x _ _ emb (prefDom ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp q).1).1) yes
   | none=>
     rw [choice] at rep;cases mid:midChoice e pool a b with
     | some p=>rcases p with ⟨x,y⟩;simp only [mid,Option.some.injEq] at rep;subst ys;exact monotoneGate a a _ _ emb (drefl _) yes
     | none=>
       simp only [mid,Option.map_eq_some_iff] at rep;obtain ⟨v,_,rfl⟩:=rep
       exact monotoneGate a a _ _ emb (drefl _) yes
#print axioms onlyPre
end R2.TernObs
