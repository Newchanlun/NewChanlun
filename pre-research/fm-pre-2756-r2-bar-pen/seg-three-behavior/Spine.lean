import PortCount
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future
namespace R2.TernObs
universe u
variable {P:Type u} [LinearOrder P]
abbrev M (P:Type u):=FractalKind×P
def mark (x:Fr P):M P:=(x.kind,x.extreme)
def spine (s:st P):List (M P):=s.map (fun c=>mark c.first.1)
/-- 真实存证前驱可能不是该帧的 first，却必具有相同的极性与价格。 -/
def Sound:st P→Prop
 | []=>True
 | c::t=>(∀m∈members c,mark m.1=mark c.first.1 ∧ m.2.map mark=spine t) ∧ Sound t
theorem linkSpine (e:Fr P→Fr P→Bool) (x:Fr P) (s:st P) (ok:Sound s) (w:List (Fr P))
 (event:link (e · x) s.head?=some w):w.map mark=spine s:=by
 cases s with
 | nil=>simp [link] at event;rw [event];rfl
 | cons a t=>
   simp only [List.head?_cons,link,Option.map_eq_some_iff] at event
   obtain ⟨p,hp,rfl⟩:=event
   have z:=ok.1 p (List.mem_of_mem_filter (List.mem_of_mem_head? hp))
   simp only [List.map_cons,z.1,z.2];rfl
theorem push (s:st P) (x:Fr P) (w:List (Fr P)) (g:Sound s) (eq:w.map mark=spine s):Sound (⟨(x,w),[]⟩::s):=by
 refine ⟨?_,g⟩;intro m hm;simp [members] at hm;subst m;exact ⟨rfl,eq⟩
theorem undoSpine (e:Fr P→Fr P→Bool) (x:Fr P) (s:st P) (g:Sound s) (w:List (Fr P)) (t:st P)
 (res:undo (e · x) (penPivots.betterExtreme x) s=some (w,t)):Sound t ∧ w.map mark=spine t:=by
 match s with
 | []=>simp [undo] at res
 | [p]=>
   simp only [undo,List.head?_nil,link] at res;split at res
   · obtain ⟨rfl,rfl⟩:=Option.some.inj res;exact ⟨trivial,rfl⟩
   · contradiction
 | p::b::l=>
   rw [undo] at res;split at res
   · cases le:link (e · x) (some b) with
     | none=>simp only [List.head?_cons,le] at res;exact undoSpine e x l g.2.2 w t res
     | some v=>simp only [List.head?_cons,le,Option.some.injEq,Prod.mk.injEq] at res
               obtain ⟨rfl,rfl⟩:=res;exact ⟨g.2,linkSpine e x (b::l) g.2 _ le⟩
   · contradiction
termination_by s.length
theorem und (e:Fr P→Fr P→Bool) (x:Fr P) (s orig:st P) (g:Sound s) (saved:Sound orig):
 Sound (applied (onUndo (undo (e · x) (penPivots.betterExtreme x) s)) x orig):=by
 cases eq:undo (e · x) (penPivots.betterExtreme x) s with
 | none=>exact saved
 | some p=>rcases p with ⟨w,t⟩;have z:=undoSpine e x s g w t eq;exact push t x w z.1 z.2
theorem step (e:Fr P→Fr P→Bool) (x:Fr P) (s:st P) (g:Sound s):Sound (penPivots.stepPivots e s x):=by
 rw [←trueStep]
 cases s with
 | nil=>exact push [] x [] trivial rfl
 | cons a t=>
   simp only [plan];split
   · rename_i both;cases le:link (e · x) t.head? with
     | none=>exact g
     | some w=>
       have match':mark x=mark a.first.1:=by simpa [mark,penPivots.equalExtreme] using both
       refine ⟨?_,g.2⟩;intro m hm
       change m∈a.first::(x,w)::a.laterRev at hm
       rcases List.mem_cons.mp hm with rfl|hh
       · exact g.1 _ (by simp [members])
       · rcases List.mem_cons.mp hh with rfl|hh
         · exact ⟨match',linkSpine e x t g.2 w le⟩
         · exact g.1 _ (by simp [members,hh])
   · split
     · exact und e x _ _ g g
     · cases le:link (e · x) (some a) with
       | none=>exact und e x _ _ g.2 g
       | some w=>exact push (a::t) x w g (linkSpine e x _ g w le)
theorem soundFold (e:Fr P→Fr P→Bool) (s:st P) (g:Sound s) (l:List (Fr P)):Sound (l.foldl (penPivots.stepPivots e) s):=by
 induction l generalizing s with
 | nil=>exact g
 | cons x t ih=>exact ih _ (step e x s g)
theorem actual (r:PenRule) (bars:List (K P)):Sound (stack r bars):=soundFold _ [] trivial _
theorem anchorSpine (s:st P) (g:Sound s):(R2.Wipe.anchor s).map mark=(spine s).reverse:=by
 cases s with
 | nil=>rfl
 | cons a t=>
   have z:=g.1 a.first (by simp [members])
   simp [R2.Wipe.anchor,spine,List.map_reverse,List.map_cons,z.2]
#print axioms anchorSpine
#print axioms actual
end R2.TernObs
