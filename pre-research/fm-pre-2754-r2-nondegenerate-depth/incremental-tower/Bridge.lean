import Cascade
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open ChanLab.Tower R2.CanonDeep R2.RowZero R2.RowOne
namespace R2.IncTower
variable {P:Type} [LinearOrder P]
theorem sizeBound (k:Nat) (xs:List (Seg P)):3*(confirmedRow rule k xs).length≤xs.length := by
 have pc:=(confirmedWalk_prefix_walkRow rule k xs [] 0).length_le
 have big:=walk_size rule k xs (walkRow_walk rule k xs carry_det [] 0)
   (fun _ _ _ _ h=>min3_of_laws rule k xs (carryNine_interfaceLaws prm) h) (Nat.zero_le _)
 unfold confirmedRow;omega
theorem readLabels (s:Cell P) (ys:List (Token P)) (h:labels s=raw ys):
 read s=if ys.isEmpty then none else some (raw ys) := by
 have e:=congrArg List.length h;simp [labels,raw] at e
 unfold read
 cases q:s.endsRev <;> cases ys <;> simp_all [labels,raw]
/-- 单层完整精化：升层的段与原始索引逐项一致，且非空粗化严格缩短，足以校准真实批量燃料。 -/
theorem bridge (K:Option Nat) (k n:Nat) (xs:List (Token P)) (g:Good n (stage xs))
 (lic:Licensing K (shapes xs)):
 let q:=transcript K xs
 match confirmedRow rule k (shapes xs) with
 | []=>q.2=[] ∧ read q.1=none
 | j::js=>
   let loc:=0::j::js
   let projected:=proj (raw xs) loc
   raw q.2=projected ∧ read q.1=some projected ∧
   (stage xs).ascend .firstSegment projected=some (loc,stage q.2) ∧
   Good n (stage q.2) ∧ q.2.length<xs.length := by
 dsimp only
 let s:=(transcript K xs).1
 let ys:=(transcript K xs).2
 obtain ⟨cs,bk,pr,lab⟩:=transLaw K xs
 have mk:marksOf s.cur=0::confirmedRow rule k (shapes xs):=by
   change marksOf (transcript K xs).1.cur=_;rw [cs,correct K _ lic]
   exact congrArg (List.cons 0) (depthWalk k _ [] 0).symm
 change blocks (shapes xs) (marksOf s.cur)=some (shapes ys) at bk
 change raw ys=proj (raw xs) (marksOf s.cur) at pr
 have rd:=readLabels s ys lab
 rw [mk] at bk pr
 cases cr:confirmedRow rule k (shapes xs) with
 | nil=>
   rw [cr] at bk
   have ey:ys=[]:=by
     have h:([]:List (Seg P))=shapes ys:=Option.some.inj bk
     have:=congrArg List.length h;simpa [shapes] using this.symm
   exact ⟨ey,by change read s=none;rw [rd,ey];rfl⟩
 | cons j js=>
   rw [cr] at pr bk
   have geom:=confirmedWalk_geometry rule k (shapes xs) [] 0 (Nat.zero_le _)
   change (0::confirmedRow rule k _).IsChain _ ∧ ∀x∈0::confirmedRow rule k _,_ at geom
   rw [cr] at geom
   obtain ⟨bs,eb,asc,gu,sz⟩:=ascend_chain .firstSegment g geom.1 geom.2
   have bEq:bs=shapes ys:=Option.some.inj (eb.symm.trans bk)
   subst bs
   have upl:stage ys=⟨shapes ys,proj (raw xs) (0::j::js)⟩:=by unfold stage;rw [pr]
   have len:ys.length=(j::js).length:=by simpa [shapes] using sz
   have ne:ys.isEmpty=false:=by cases he:ys with | nil=>simp [he] at len | cons=>rfl
   have small:=sizeBound k (shapes xs)
   rw [cr] at small
   refine ⟨pr,?_,?_,?_,?_⟩
   · change read s=some _;rw [rd,ne];exact congrArg some pr
   · change _=some (_,stage ys);rw [upl];exact asc
   · change Good n (stage ys);rw [upl];exact gu
   · simp [shapes] at small;change ys.length<xs.length;rw [len];simp;omega
#print axioms bridge
end R2.IncTower
