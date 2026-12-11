import Track
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.Head.Checked
namespace HBridge
open Phase
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
deriving instance DecidableEq for PenPivotCluster
abbrev fslot (u:List B) (j:Nat) := point u (5*j)
def anch (u:List B) (k:Nat) := [point u 1, point u 6] ++ span (fslot u) 3 (k-2)
def walked (u:List B) (n:Nat) := (span (point u) 1 n).foldl (penPivots.stepPivots (edge u)) []
theorem fixed (u:List B) :
    ∃p t, walked u 20=Fold.singleton (point u 20) p::p::t ∧
      p.first.1=point u 15 ∧ (p.first.1::p.first.2).reverse=[point u 1,point u 6,point u 15] := by
  obtain ⟨ext,_,book,_⟩:=commonPrefix u
  have line:span (point u) 1 20=fixedCs:=by
    apply List.ext_getElem
    · simp [span,fixedLength]
    · intro j hj hj';have v:j<20:=by simpa [span] using hj
      simp [span,Nat.add_comm];rw [initialPoint u (i:=j+1) ⟨by omega,by omega⟩];simp [fp,List.getElem?_eq_getElem hj']
  have baseEq:walked u 20=stack oldPenRule pre:=by
    unfold walked;rw [line];change fixedCs.foldl (penPivots.stepPivots (rawEdge oldPenRule (RailPeer.books u))) []=_
    rw [book];exact sameFold _ _ _
  let st:=stack oldPenRule pre
  let p:=st[1]'(by decide +kernel)
  refine ⟨p,st.drop 2,?_⟩
  rw [baseEq,initialPoint u (i:=1) (by decide),initialPoint u (i:=6) (by decide),
    initialPoint u (i:=15) (by decide),initialPoint u (i:=20) (by decide)]
  decide +kernel
attribute [-instance] instDecidableEqPenPivotCluster_anchorH
theorem anchSnoc {u k} (hk:4≤k) : anch u (k+1)=anch u k++[fslot u (k+1)] := by
  unfold anch
  rw [show k+1-2=(k-2)+1 by omega,spAdd,show 3+(k-2)=k+1 by omega,List.append_assoc];rfl
/-- 残块只取实际存在的 r 个中心；r=4 后同一帧可接下一整块。 -/
theorem residual {u} (q:Q u) {k r:Nat} (hk:4≤k) (hr:r≤4) (bound:5*k+r≤N u)
    (p:Fold.C) (t:Fold.St) (prev:p.first.1=point u (5*k-5)) :
    ∃d,(span (point u) (5*k+1) r).foldl (penPivots.stepPivots (edge u))
          (Fold.singleton (fslot u k) p::p::t)=d::p::t ∧ d.first=(Fold.singleton (fslot u k) p).first := by
  let L:=5*k
  let pool:=fun x=>∃i,L ≤ i ∧ i ≤ L+r ∧ x=point u i
  have lo:20≤L:=by dsimp [L];omega
  change L+r≤N u at bound
  have v {i} (a:L-5 ≤ i) (b:i ≤ L+r):valid u i:=⟨by omega,by omega⟩
  apply FoldPeer.part (edge u) p t (fslot u k) pool
  · rintro _ ⟨i,il,ir,rfl⟩ _ ⟨j,jl,jr,rfl⟩
    rw [edges q (v (by omega) ir) (v (by omega) jr)];simp [Index.edge,show ¬ i+5≤j by omega]
  · rfl
  · intro m hm
    change m∈[_] at hm
    obtain rfl:=List.mem_singleton.mp hm
    exact ⟨L,by omega,by omega,rfl⟩
  · intro x xm
    obtain ⟨i,il,ir,rfl⟩:=spMem xm
    change L+1 ≤ i at il;change i < L+1+r at ir
    have vi:=v (i:=i) (by omega) (by omega)
    have va:=v (i:=L) (by omega) (by omega)
    have vp:=v (i:=L-5) (by omega) (by omega)
    change p.first.1=point u (L-5) at prev
    refine ⟨⟨i,by omega,by omega,rfl⟩,?_⟩
    change (if penPivots.equalExtreme (point u i) (point u L) then _ else _)
    rw [equals q vi va,prev,edges q vp vi]
    obtain ⟨_,ik,iv⟩:=labels q vi
    obtain ⟨_,pk,pv⟩:=labels q vp
    obtain ⟨_,ak,_⟩:=labels q va
    have fak:(fslot u k).kind=Rail.kind L:=ak
    simp only [fak,decide_eq_true_eq,penPivots.betterExtreme,ik,pk,ak,Fin.lt_def,iv,pv]
    unfold Rail.kind Index.edge Index.eqv Index.val
    split_ifs <;> simp_all <;> try omega

theorem blocks {u} (q:Q u) (k:Nat) (hk:4≤k) (bound:5*k≤N u) :
    ∃p t,walked u (5*k)=Fold.singleton (fslot u k) p::p::t ∧
      p.first.1=point u (5*k-5) ∧ ((fslot u k)::p.first.1::p.first.2).reverse=anch u k := by
  induction k,hk using Nat.le_induction with
  | base=>
    obtain ⟨p,t,s,pr,path⟩:=fixed u
    exact ⟨p,t,s,pr,by rw [List.reverse_cons,path];rfl⟩
  | succ k hk ih=>
    obtain ⟨p,t,s,pr,path⟩:=ih (by omega)
    obtain ⟨d,rd,hd⟩:=residual q hk (r:=4) (by decide) (by omega) p t pr
    have va:valid u (5*k):=⟨by omega,by omega⟩
    have vb:valid u (5*(k+1)):=⟨by omega,bound⟩
    have ae:edge u d.first.1 (fslot u (k+1))=true:=by
      rw [hd];change edge u (point u _) (point u _)=true
      rw [edges q va vb,decide_eq_true_eq];unfold Index.edge;omega
    have knd:(fslot u (k+1)).kind≠d.first.1.kind:=by
      rw [hd];change (point u _).kind≠(point u _).kind
      rw [(labels q vb).2.1,(labels q va).2.1];unfold Rail.kind;split_ifs <;> simp_all <;> omega
    have push:penPivots.stepPivots (edge u) (d::p::t) (fslot u (k+1))=Fold.singleton (fslot u (k+1)) d::d::p::t:=by
      simp [penPivots.stepPivots,penPivots.equalExtreme,knd,Fold.linkHead _ _ _ ae,Fold.singleton]
    refine ⟨d,p::t,?_,?_,?_⟩
    · change (span _ 1 (5*(k+1))).foldl _ []=_
      rw [show 5*(k+1)=5*k+4+1 by omega,spAdd,spAdd,List.foldl_append,List.foldl_append]
      change penPivots.stepPivots _ ((span _ _ 4).foldl _ (walked u (5*k))) (point u (1+(5*k+4)))=_
      rw [Nat.add_comm 1 (5*k),s,rd,show 1+(5*k+4)=5*(k+1) by omega,push]
    · rw [hd];change point u _=point u _;congr 1 <;> omega
    · rw [List.reverse_cons,hd];change ((fslot u k)::p.first.1::p.first.2).reverse++_=_
      rw [path,anchSnoc hk]
theorem anchor {u} (q:Q u) : R2.Wipe.anchor (stack oldPenRule (RailPeer.books u))=anch u (N u/5) := by
  let k:=N u/5
  let r:=N u%5
  have depth:35≤N u:=(Rail.complete _ q).1
  have sz:5*k+r=N u:=by dsimp [k,r];omega
  have hk:4≤k:=by dsimp [k];omega
  obtain ⟨p,t,s,pr,path⟩:=blocks q k hk (by omega)
  obtain ⟨d,rd,hd⟩:=residual q hk (r:=r) (by dsimp [r];omega) (by omega) p t pr
  have st:stack oldPenRule (RailPeer.books u)=d::p::t:=by
    change (RailPeer.cs u).foldl _ []=_
    rw [←spAll,←sz,spAdd,List.foldl_append,Nat.add_comm 1 (5*k)]
    change (span _ _ _).foldl _ (walked u (5*k))=_
    rw [s,rd]
  rw [st];change (d.first.1::d.first.2).reverse=_
  rw [hd];exact path
#print axioms anchor
end HBridge
