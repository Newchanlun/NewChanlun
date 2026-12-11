import ADHistory
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path Chan.Defs.Limits
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
open R2.Directional R2.Interval R2.AllDepth
namespace R2.Bounded
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
def motif : List ℚ := [0,1,0,1,0,2,1,3,2,4,3,9,6,7,5,6,4,9,8,11,10,11]
def rank (j:Nat) := motif[j]!
def px (d:Bool) (j:Nat) := if d then -(rank j) else rank j
def micro (d:Bool) := vlist 21 fun j=>seg (px d j,px d (j+1)) j 1
theorem mSize (d:Bool) : (micro d).length=21 := vl_len .. 
theorem mAll (d:Bool) :
 ((census (micro d) 0 10 (kt d)).all fun l=>(census (micro d) 10 21 (kt d)).all fun r=>
    ((prescribed (micro d) 0 21 (l++r)).bind classifyTrend)==some (kt d))=true := by cases d <;> decide +kernel
theorem mReady (d:Bool) :
 (search (micro d) 0 10 (kt d)).isSome=true ∧ (search (micro d) 10 21 (kt d)).isSome=true :=by cases d <;> decide +kernel
theorem mTarget (d:Bool) : target (micro d) 0 10=some (kt d) ∧ target (micro d) 10 21=some (kt d) ∧ target (micro d) 0 21=some (kt d) :=by cases d <;> decide +kernel
theorem mScore (d:Bool) :
 carryScore prm ((micro d).extract 0 10) [] 0 10=some 2 ∧
 carryScore prm ((micro d).extract 10 21) [] 0 11=some 2 :=by cases d <;> decide +kernel
theorem mCoarse (d:Bool) : BlockRule.coarsen (micro d) 0 21 .firstSegment=some (seg (px d 0,px d 21) 0 21) :=by cases d <;> decide +kernel
theorem mPicked (p:Patch) (d:Bool) (src:p.old=micro d)
 (sl:target p.big p.off (p.off+10)=some (kt d)) (sr:target p.big (p.off+10) (p.off+21)=some (kt d))
 (sg:target p.big p.off (p.off+21)=some (kt d)) :
 Nonempty (Trio p.big p.off (p.off+10) (p.off+21) (kt d)) :=by
 have sz:p.old.length=21:=by rw [src,mSize]
 obtain ⟨l,ls,cl,lk,bl,el,vl⟩:=transportSelection p (a:=0) (b:=10) (by decide) (by omega) (kt d)
   (src ▸ (mReady d).1) (by simpa using sl)
 obtain ⟨r,rs,cr,rk,br,er,vr⟩:=transportSelection p (a:=10) (b:=21) (by decide) (by omega) (kt d)
   (src ▸ (mReady d).2) sr
 have valid:((prescribed p.old 0 21 (ls++rs)).bind classifyTrend)=some (kt d):=by
   have ok : ((census p.old 0 10 (kt d)).all fun us=>(census p.old 10 21 (kt d)).all fun vs=>
     ((prescribed p.old 0 21 (us++vs)).bind classifyTrend)==some (kt d))=true:=src ▸ mAll d
   exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp ok ls (bookMem (by decide) (by omega) bl)) rs (bookMem (by decide) (by omega) br))
 obtain ⟨fp,cp,ck⟩:=Option.bind_eq_some_iff.mp valid
 obtain ⟨aa,bb,cs,_⟩:=fixed_hit cp
 have vs:∀z∈ls++rs,Patch.V p.old z:=by intro z hm;rcases List.mem_append.mp hm with h|h;exact vl z h;exact vr z h
 obtain ⟨g,aa',bb',cs',kg⟩:=(p.book _ vs (kt d) (by decide : 0<21) (by omega)).2 ⟨fp,aa,bb,cs,ck⟩
 rw [List.map_append,el,er] at cs'
 have ep : (prescribed p.big p.off (p.off+21) (l.centers++r.centers)).isSome=true :=
  (prescribed_iff _ _ _ _).2 ⟨g,_,by simpa using aa',bb',cs',kg⟩
 obtain ⟨q,pq⟩:=Option.isSome_iff_exists.mp ep
 obtain ⟨qa,qb,qc,_⟩:=fixed_hit pq
 have eq:q=g:=fixed_same (qa.trans (by simpa using aa'.symm)) (qb.trans bb'.symm) (qc.trans cs'.symm)
 exact ⟨⟨l,r,q,by simpa using cl,cr,pq,lk,rk,eq ▸ kg,sl,sr,sg⟩⟩
theorem mCopyScore (f:OrderEmb ℚ ℚ) (src h:Nat) (hh:0<h) (d:Bool) :
 carryScore prm ((copy f src h (micro d)).extract 0 10) [] 0 10=some 2 ∧
 carryScore prm ((copy f src h (micro d)).extract 10 21) [] 0 11=some 2 := by
 simp only [copy,extract_map,scoreMs src h hh,carryScore_mapEmb]
 exact mScore d

theorem mConfirm (f:OrderEmb ℚ ℚ) (src h:Nat) (hh:0<h) (d:Bool) (pre post:List (Seg ℚ)) (k:Nat) (past:List Nat):
 let xs:=(pre++copy f src h (micro d))++post
 (winners rule k xs past pre.length=[pre.length+10] ∧ rule.confirmed k xs past pre.length (pre.length+10)=true) ∧
 (winners rule k xs past (pre.length+10)=[pre.length+21] ∧ rule.confirmed k xs past (pre.length+10) (pre.length+21)=true) := by
 intro xs
 let cell:=copy f src h (micro d)
 have len:cell.length=21 := by
   have l:(micro d).length=21:=mSize d
   simp [cell,copy,l]
 have sl (a b:Nat) (hb:b≤21):xs.extract (pre.length+a) (pre.length+b)=cell.extract a b:=by
   change ((pre++cell)++post).extract _ _=_
   rw [List.append_assoc,slicePre,List.extract_eq_drop_take',List.extract_eq_drop_take']
   rw [List.take_append_of_le_length (by omega : b≤cell.length)]
 obtain ⟨u,v⟩:=mCopyScore f src h hh d
 constructor
 · apply fromRank _ _ _ (by omega) (by change _≤((pre++cell)++post).length;simp;omega)
   rw [show (pre.length+10)-pre.length=10 by omega]
   have sub : xs.extract pre.length (pre.length+10)=cell.extract 0 10:=by simpa only [Nat.add_zero] using sl 0 10 (by decide)
   rw [sub];exact u
 · apply fromRank _ _ _ (by omega) (by change _≤((pre++cell)++post).length;simp;omega)
   rw [show (pre.length+21)-(pre.length+10)=11 by omega,sl 10 21 (by decide)]
   exact v

abbrev Edges := Nat → E
def negCell (i:Nat) := decide (i%2≠0)
theorem tag (i:Nat) : kt (negCell i)=flag i := by by_cases e:i%2=0 <;> simp [kt,flag,negCell,e]
def imageEdge (f:OrderEmb ℚ ℚ) (d:Bool) (j:Nat) : E := (f.apply (px d j),f.apply (px d (j+1)))
def parent (f:OrderEmb ℚ ℚ) (d:Bool):E := (f.apply (px d 0), f.apply (px d 21))
/-- 只要求每个独立窗口保序；相邻窗口的价区间可以重叠。 -/
def Link (w u:Edges) : Prop := ∀i, ∃ f:OrderEmb ℚ ℚ,
 (∀j,j<21 → w (21*i+j)=imageEdge f (negCell i) j) ∧ u i=parent f (negCell i)
theorem mMapped (f:OrderEmb ℚ ℚ) (d:Bool) (off h:Nat) :
 copy f off h (micro d)=vlist 21 (fun j=>seg (imageEdge f d j) (off+j) h) := by
 unfold copy micro
 apply List.ext_getElem (by simp)
 intro j _ _; simp only [List.getElem_map,vl_get,segMap,stampSeg,imageEdge]
theorem mGeom (p:Patch) (d:Bool) (i h:Nat) (src:p.old=micro d) (sr:p.src=21*i) (sh:p.h=h) :
 BlockRule.coarsen p.big p.off (p.off+21) .firstSegment=some (seg (parent p.f d) i (21*h)) := by
 have xx:=p.coarse (a:=0) (b:=21) (by rw [src,mSize])
 rw [Nat.add_zero,src,mCoarse,sr,sh] at xx
 rw [xx];simp only [Option.map_some,segMap];apply congrArg some
 simp only [segMap,parent,ms,stamp,seg,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.one_mul,Seg.mk.injEq,Span.mk.injEq,and_true,true_and];constructor <;> ring
theorem tile {w u : Edges} (L:Link w u) (n h i k:Nat) (hi:i<n) (hh:0<h):
 let xs:=(st w (21*n) h).items
 (∀past, (winners rule k xs past (21*i)=[21*i+10] ∧ rule.confirmed k xs past (21*i) (21*i+10)=true) ∧
   (winners rule k xs past (21*i+10)=[21*i+21] ∧ rule.confirmed k xs past (21*i+10) (21*i+21)=true)) ∧
 Nonempty (Trio xs (21*i) (21*i+10) (21*i+21) (flag i)) ∧
 BlockRule.coarsen xs (21*i) (21*i+21) .firstSegment=some (seg (u i) i (21*h)) := by
 intro xs
 obtain ⟨f,F,P⟩:=L i
 let p:Patch:=⟨micro (negCell i),xs.take (21*i),xs.drop (21*i+21),f,21*i,h⟩
 have lx:xs.length=21*n:=by simp [xs,R2.CanonDeep.st,items]
 have off:p.off=21*i:=by dsimp only [Patch.off,p];simp [lx];omega
 have sl:xs.extract (21*i) (21*i+21)=copy (f) (21*i) h (micro (negCell i)):=by
   dsimp only [xs,R2.CanonDeep.st,items]
   rw [slice (by omega),mMapped];apply List.ext_getElem (by simp)
   intro j hj _;simp only [vl_len] at hj
   simp only [vl_get];rw [F _ hj]
 have whole:p.big=xs:=by
   change (xs.take (21*i) ++ _ ) ++ xs.drop (21*i+21)=_
   rw [←sl,List.extract_eq_drop_take']
   rw [show xs.take (21*i)=(xs.take (21*i+21)).take (21*i) by rw [List.take_take,Nat.min_eq_left (by omega)]]
   rw [List.take_append_drop,List.take_append_drop]
 have len:p.old.length=21:=by exact mSize _
 have tgt (a b:Nat) (hb:b≤21):target p.big (p.off+a) (p.off+b)=target (micro (negCell i)) a b:=p.targetMap (by omega)
 have v:=mTarget (negCell i)
 have ex:=mPicked p (negCell i) rfl (by simpa using (tgt 0 10 (by decide)).trans v.1)
     ((tgt 10 21 (by decide)).trans v.2.1) (by simpa using (tgt 0 21 (by decide)).trans v.2.2)
 rw [off,whole,tag] at ex
 refine ⟨?_,ex,?_⟩
 · intro past
   have eq:=mConfirm f (21*i) h hh (negCell i) p.pre p.post k past
   change (winners rule k p.big past p.off=[p.off+10] ∧ rule.confirmed k p.big past p.off (p.off+10)=true) ∧ (winners rule k p.big past (p.off+10)=[p.off+21] ∧ rule.confirmed k p.big past (p.off+10) (p.off+21)=true) at eq
   simpa only [off,whole] using eq
 · simpa only [off,whole,P] using mGeom p (negCell i) i h rfl rfl rfl

end R2.Bounded
