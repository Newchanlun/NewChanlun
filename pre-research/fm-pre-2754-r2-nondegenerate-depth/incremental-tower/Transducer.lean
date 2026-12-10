import Identity
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanLab.Tower R2.CanonDeep R2.RowZero R2.RowOne Scratch.WF1M9RevLive
namespace R2.IncTower
variable {P:Type} [LinearOrder P]
abbrev Token (P:Type) [LinearOrder P] := Seg P × Nat
def shapes (xs:List (Token P)):=xs.map Prod.fst
def raw (xs:List (Token P)):=0::xs.map Prod.snd
def stage (xs:List (Token P)):Stage P:=⟨shapes xs,raw xs⟩
structure Cell (P:Type) [LinearOrder P] where
 cur:Cursor P
 endsRev:List Nat
def init:Cell P:=⟨start,[]⟩
def labels (s:Cell P):=0::s.endsRev.reverse
def read (s:Cell P):Option (List Nat):=if s.endsRev.isEmpty then none else some (labels s)
def pass (K:Option Nat) (s:Cell P) (x:Token P):Cell P×Option (Token P):=
 let t:=feed K s.cur x.1
 if s.cur.off<t.off then match front s.cur x.1 with
   | some shape=>(⟨t,x.2::s.endsRev⟩,some (shape,x.2))
   | none=>(s,none)
 else (⟨t,s.endsRev⟩,none)
/-- 证明用：运行时级联直接消费单个事件，不存这份输出几何档案。 -/
def record (K:Option Nat) (q:Cell P×List (Token P)) (x:Token P):Cell P×List (Token P):=
 let (s,e):=pass K q.1 x
 (s,q.2++e.toList)
def transcript (K:Option Nat) (xs:List (Token P)):=xs.foldl (record K) (init,[])
def Law (K:Option Nat) (xs:List (Token P)) (s:Cell P) (ys:List (Token P)):Prop:=
 s.cur=scan K (shapes xs) ∧ blocks (shapes xs) (marksOf s.cur)=some (shapes ys) ∧
 raw ys=proj (raw xs) (marksOf s.cur) ∧ labels s=raw ys
theorem emptyLaw (K:Option Nat):Law K ([]:List (Token P)) init []:=⟨rfl,rfl,rfl,rfl⟩
theorem snocLaw (K:Option Nat) (xs ys:List (Token P)) (s:Cell P) (x:Token P) (h:Law K xs s ys):
 let q:=record K (s,ys) x
 Law K (xs++[x]) q.1 q.2 := by
 obtain ⟨hs,hb,hp,hl⟩:=h
 have fit:Fit (shapes xs) s.cur:=hs ▸ fitScan K _
 have bStay:=blocksStay _ fit.1 x.1
 have g:shapes (xs++[x])=shapes xs++[x.1]:=by simp [shapes]
 have r:raw (xs++[x])=raw xs++[x.2]:=by simp [raw]
 have cs:feed K s.cur x.1=scan K (shapes (xs++[x])):=by rw [hs,g];simp [scan,List.foldl_append]
 have same:proj (raw xs++[x.2]) (marksOf s.cur)=proj (raw xs) (marksOf s.cur):=by
   apply projectSnoc;intro i hm;have z:=fit.1 _ hm;simpa [raw,shapes] using Nat.lt_succ_of_le z
 rcases (stepFit K fit x.1).2 with ⟨off,mk⟩|⟨lt,off,mk,c,hc,ce⟩
 · simp only [record,pass,off,lt_self_iff_false,ite_false,Option.toList_none,List.append_nil,Law]
   exact ⟨cs,by rw [g,mk,bStay,hb],by rw [r,mk,same,hp],hl⟩
 · simp only [record,pass,lt,ite_true,hc,Option.toList_some,Law]
   refine ⟨cs,?_,?_,?_⟩
   · rw [g,mk,blocks,marksPairs,List.mapM_append]
     change ((blocks (shapes xs++[x.1]) (marksOf s.cur)).bind _)=_
     rw [bStay,hb];simp only [List.mapM_cons,List.mapM_nil,ce];simp [shapes]
   · rw [r,mk];simp only [proj,List.map_append,List.map_singleton]
     change raw (ys++[(c,x.2)])=proj (raw xs++[x.2]) (marksOf s.cur)++[_]
     rw [same,←hp,off]
     have l:(shapes xs++[x.1]).length=(raw xs).length:=by simp [raw,shapes]
     rw [l];simp [raw]
   · change 0::(x.2::s.endsRev).reverse = _
     simp only [labels,raw,List.cons.injEq,true_and] at hl
     simp [raw,hl]
theorem transLaw (K:Option Nat) (xs:List (Token P)):
 Law K xs (transcript K xs).1 (transcript K xs).2:=by
 induction xs using List.reverseRecOn with
 | nil=>exact emptyLaw _
 | append_singleton xs x ih=>
   simpa [transcript,List.foldl_append] using snocLaw K _ _ _ x ih
#print axioms transLaw
end R2.IncTower
