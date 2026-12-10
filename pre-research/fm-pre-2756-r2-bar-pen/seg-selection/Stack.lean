import Binary
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec
namespace R2.Binary
abbrev C:=PenPivotCluster F
def frames (c:C):=c.first::c.laterRev
def Well:List C→Prop
 | []=>True
 | a::t=>(∀p∈frames a,p.2.length=t.length) ∧ Well t
theorem linkDepth (ed:Fr→Fr→Bool) (st:List C) (good:Well st) (x:Fr) (m:Fr×List Fr)
 (e:penPivots.linkPivot ed st.head? x=some m):m.2.length=st.length:=by
 cases st with
 | nil=>simp [penPivots.linkPivot] at e;rw [←e];rfl
 | cons a t=>
   simp only [List.head?_cons,penPivots.linkPivot,Option.map_eq_some_iff] at e
   obtain ⟨⟨v,l⟩,mem,rfl⟩:=e
   have this:=List.mem_of_mem_filter (List.mem_of_mem_head? (show (v,l)∈ _ from mem))
   have lsize:=good.1 (v,l) this;simp [lsize]
theorem nextStack (ed:Fr→Fr→Bool) (st:List C) (x:Fr) (g:Well st):
 Well (penPivots.stepPivots ed st x) ∧ st.length≤(penPivots.stepPivots ed st x).length:=by
 cases st with
 | nil=>simp [penPivots.stepPivots,Well,frames]
 | cons a t=>
   simp only [penPivots.stepPivots,noRewind,Option.getD_none]
   split
   · cases e:penPivots.linkPivot ed t.head? x with
     | none=>exact ⟨g,le_rfl⟩
     | some m=>
       have len:=linkDepth ed t g.2 x m e
       refine ⟨⟨?_,g.2⟩,le_rfl⟩;intro p hp
       simp only [frames,List.mem_cons] at hp
       rcases hp with rfl|rfl|z
       · exact g.1 _ (by simp [frames])
       · exact len
       · exact g.1 _ (by simp [frames,z])
   · split
     · exact ⟨g,le_rfl⟩
     · cases e:penPivots.linkPivot ed (some a) x with
       | none=>exact ⟨g,le_rfl⟩
       | some m=>
         have len:=linkDepth ed (a::t) g x m e
         exact ⟨⟨by simpa [frames] using len,g⟩,by simp⟩
theorem reach (ed:Fr→Fr→Bool) (st:List C) (l:List Fr) (g:Well st):
 Well (l.foldl (penPivots.stepPivots ed) st) ∧ st.length≤(l.foldl (penPivots.stepPivots ed) st).length:=by
 induction l generalizing st with
 | nil=>exact ⟨g,le_rfl⟩
 | cons x l ih=>have ⟨w,gr⟩:=nextStack ed st x g;have ⟨v,ge⟩:=ih _ w;exact ⟨v,gr.trans ge⟩
theorem anchorLen (st:List C) (g:Well st):(R2.Wipe.anchor st).length=st.length:=by
 cases st with
 | nil=>rfl
 | cons a t=>
   have f:=g.1 a.first (by simp [frames]);simpa [R2.Wipe.anchor] using congrArg Nat.succ f
end R2.Binary
