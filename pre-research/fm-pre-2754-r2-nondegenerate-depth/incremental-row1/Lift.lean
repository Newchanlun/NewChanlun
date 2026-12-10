import CursorLaw
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanLab.Tower R2.CanonDeep R2.RowZero Scratch.WF1M9RevLive
namespace R2.RowOne
variable {P:Type} [LinearOrder P]
def proj (raw localCuts:List Nat) := localCuts.map fun j=>raw[j]?.getD 0
def blocks (xs:List (Seg P)) (raw:List Nat):Option (List (Seg P)) :=
 (pairs raw).mapM fun p=>BlockRule.coarsen xs p.1 p.2 .firstSegment
theorem sameMap {α β:Type} {f g:α→Option β} (l:List α) (h:∀a∈l,f a=g a):
 l.mapM f=l.mapM g := by
 induction l with
 | nil=>rfl
 | cons a l ih=>simp [h a (by simp),ih (by intro x hx;exact h x (by simp [hx]))]
theorem blocksStay {xs:List (Seg P)} (raw:List Nat) (h:∀j∈raw,j≤xs.length) (a:Seg P):
 blocks (xs++[a]) raw=blocks xs raw := by
 apply sameMap;intro p hp
 apply (coarsen_of_prefix (List.prefix_append xs [a]) _ _).symm
 exact h _ (List.mem_of_mem_tail (List.of_mem_zip hp).2)
theorem projectSnoc (raw loc:List Nat) (bound:∀i∈loc,i<raw.length) (j:Nat):
 proj (raw++[j]) loc=proj raw loc := by
 apply List.map_congr_left;intro x hx
 rw [List.getElem?_append_left (bound x hx)]
structure Duo (P:Type) [LinearOrder P] where
 low:Cursor P
 high:Cursor P
 topRev:List Nat
def base:Duo P:=⟨start,start,[0]⟩
def addSealed (s:Duo P) (a:Seg P):Duo P:=
 let t:=feed (some 19) s.low a
 if s.low.off<t.off then
   match front s.low a with
   | some c=>
     let u:=feed none s.high c
     ⟨t,u,if s.high.off<u.off then t.off::s.topRev else s.topRev⟩
   | none=>⟨t,s.high,s.topRev⟩
 else ⟨t,s.high,s.topRev⟩
def runSeg (xs:List (Seg P)):Duo P:=xs.foldl addSealed base
def Spec (xs:List (Seg P)) (s:Duo P):Prop :=
 s.low=scan (some 19) xs ∧ ∃ bs,
 blocks xs (marksOf s.low)=some bs ∧
 (marksOf s.low).length=bs.length+1 ∧
 s.high=scan none bs ∧ s.topRev.reverse=proj (marksOf s.low) (marksOf s.high)
theorem specStart : Spec ([]:List (Seg P)) base := ⟨rfl,[],rfl,rfl,rfl,rfl⟩
theorem specStep {xs:List (Seg P)} {s:Duo P} (a:Seg P) (sp:Spec xs s) :
 Spec (xs++[a]) (addSealed s a) := by
 obtain ⟨hlo,bs,hbs,hlen,hhi,hraw⟩:=sp
 have lowFit:Fit xs s.low:=hlo ▸ fitScan _ _
 have highFit:Fit bs s.high:=hhi ▸ fitScan _ _
 have cast:=blocksStay _ lowFit.1 a
 have low':feed (some 19) s.low a=scan (some 19) (xs++[a]):=by simp [scan,List.foldl_append,hlo]
 rcases (stepFit (some 19) lowFit a).2 with miss|hit
 · obtain ⟨of,mk⟩:=miss
   simp only [addSealed,of,lt_self_iff_false,ite_false,Spec,mk]
   exact ⟨low',bs,cast.trans hbs,hlen,hhi,hraw⟩
 · obtain ⟨lt,j,mk,c,hc,ce⟩:=hit
   have b' :blocks (xs++[a]) (marksOf (feed (some 19) s.low a))=some (bs++[c]) := by
     rw [mk,blocks,marksPairs,List.mapM_append]
     change ((blocks (xs++[a]) (marksOf s.low)).bind _)=_
     rw [cast,hbs];simp [ce]
   have len':(marksOf (feed (some 19) s.low a)).length=(bs++[c]).length+1:=by simp [mk,hlen]
   have hi':feed none s.high c=scan none (bs++[c]):=by simp [scan,List.foldl_append,hhi]
   have bp:∀i∈marksOf s.high,i<(marksOf s.low).length:=by intro i hx;rw [hlen];exact Nat.lt_succ_of_le (highFit.1 _ hx)
   have pr:=projectSnoc _ _ bp (feed (some 19) s.low a).off
   rcases (stepFit none highFit c).2 with hm|hy
   · obtain ⟨of,hm⟩:=hm
     simp only [addSealed,lt,ite_true,hc,of,lt_self_iff_false,ite_false,Spec]
     exact ⟨low',bs++[c],b',len',hi',by rw [mk,hm,pr];exact hraw⟩
   · obtain ⟨ihit,ij,im,_⟩:=hy
     simp only [addSealed,lt,ite_true,hc,ihit,Spec]
     refine ⟨low',bs++[c],b',len',hi',?_⟩
     rw [List.reverse_cons,hraw,mk,im]
     unfold proj;rw [List.map_append];change _ = proj _ _ ++ [_]
     rw [pr,ij,show (bs++[c]).length=(marksOf s.low).length by simp [hlen]]
     simp [proj]
theorem specRun (xs:List (Seg P)):Spec xs (runSeg xs) := by
 induction xs using List.reverseRecOn with
 | nil=>exact specStart
 | append_singleton _ _ ih=>simpa [runSeg,List.foldl_append] using specStep _ ih
#print axioms specRun
end R2.RowOne
