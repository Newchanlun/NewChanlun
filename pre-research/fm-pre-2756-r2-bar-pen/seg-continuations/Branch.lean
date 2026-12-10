import Prefix
import Visits
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec
namespace R2.Future
universe u
variable {P:Type u} [LinearOrder P]
theorem undoLinked (f d:Fr P→Bool) (s:st P) (w:List (Fr P)) (t:st P) (res:undo f d s=some (w,t)):
 link f t.head?=some w:=by
 match s with
 | []=>simp [undo] at res
 | [p]=>rw [undo] at res;split at res <;> simp [link] at res;obtain ⟨rfl,rfl⟩:=res;rfl
 | p::q::old=>
   rw [undo] at res;split at res
   · cases eq:link f (some q) with
     | none=>simp only [List.head?_cons,eq] at res;exact undoLinked f d old w t res
     | some b=>simp only [List.head?_cons,eq,Option.some.injEq,Prod.mk.injEq] at res;obtain ⟨rfl,rfl⟩:=res;exact eq
   · contradiction
termination_by s.length
theorem enter (ok better:Fr P→Bool) (front old:st P) (w:List (Fr P)) (t:st P)
 (small:t.length<old.length) (found:undo ok better (front++old)=some (w,t)):
 undo ok better old=some (w,t) ∨ undo ok better old.tail=some (w,t):=by
 match front with
 | []=>exact Or.inl found
 | [p]=>
   cases old with
   | nil=>simp at small
   | cons a u=>
     simp only [List.cons_append,List.nil_append,undo,List.head?_cons] at found
     split at found
     · cases eq:link ok (some a) with
       | none=>right;change undo ok better u=some (w,t);simpa only [eq] using found
       | some v=>simp only [eq,Option.some.injEq,Prod.mk.injEq] at found;rw [←found.2] at small;omega
     · contradiction
 | p::q::v=>
   simp only [List.cons_append] at found;rw [undo] at found
   split at found
   · cases eq:link ok (some q) with
     | none=>simp only [List.head?_cons,eq] at found;exact enter ok better v old w t small found
     | some z=>simp only [List.head?_cons,eq,Option.some.injEq,Prod.mk.injEq] at found
               rw [←found.2,List.length_cons,List.length_append] at small;omega
   · contradiction
termination_by front.length
/-- 新输入端点前已积累任意多新帧。若此次联系到更老的保存栈，跨入旧栈的步长只有两个奇偶相位。 -/
theorem deepChoice (kind:FractalKind) (ok same better:Fr P→Bool) (front old:st P) (w:List (Fr P)) (t:st P)
 (small:t.length<old.length) (act:plan kind ok same better (front++old)=.attach w t):
 undo ok better old=some (w,t) ∨ undo ok better old.tail=some (w,t):=by
 have unpack (s:st P) (e:onUndo (undo ok better s)=.attach w t):undo ok better s=some (w,t):=by
   cases eq:undo ok better s with
   | none=>simp [eq,onUndo] at e
   | some p=>cases p with | mk a z=>simp only [eq,onUndo,Edit.attach.injEq] at e;obtain ⟨rfl,rfl⟩:=e;rfl
 cases front with
 | nil=>
   cases old with
   | nil=>simp at small
   | cons a u=>
     simp only [List.nil_append,plan] at act
     split at act
     · cases e:link ok u.head? <;> simp [e,Option.elim] at act
     · split at act
       · exact Or.inl (unpack _ act)
       · cases e:link ok (some a) with
         | none=>exact Or.inr (unpack _ (by simpa [e] using act))
         | some m=>simp only [e,Edit.attach.injEq] at act;rw [←act.2] at small;omega
 | cons a front=>
   simp only [List.cons_append,plan] at act
   split at act
   · cases e:link ok (front++old).head? <;> simp only [e,Option.elim,reduceCtorEq] at act
   · split at act
     · exact enter ok better (a::front) old w t small (unpack _ act)
     · cases e:link ok (some a) with
       | none=>exact enter ok better front old w t small (unpack _ (by simpa [e] using act))
       | some m=>simp only [e,Edit.attach.injEq] at act;rw [←act.2,List.length_cons,List.length_append] at small;omega
def portal (pre:List (K P)) (old:st P) (q:Key P) (skip:Bool):Option (List (Fr P)×st P):=
 undo (fun a=>yes (atCut pre a) q) (beats q) (if skip then old.tail else old)
theorem deepRaw (pol:InitIncludePolicy) (h:List (Bar P)) (pre tail:List (K P)) (eq:norm pol h=pre++tail)
 (front old:st P) (w:List (Fr P)) (t:st P) (b:Fr P)
 (known:Known (fun a=>a∈scanLocalFractals (norm pol h) ∧ a.center≤pre.length) old)
 (mb:b∈scanLocalFractals (norm pol h)) (late:pre.length≤b.center) (small:t.length<old.length)
 (act:plan b.kind (fun a=>decide (ValidPenPair oldPenRule (norm pol h) a b)) (penPivots.equalExtreme b) (penPivots.betterExtreme b) (front++old)=.attach w t):
 ∃skip,portal pre old (query pre.length tail b) skip=some (w,t):=by
 let q:=query pre.length tail b
 have be:beats q=penPivots.betterExtreme b:=by funext a;unfold beats;rw [show extreme q=b.extreme from qe _ _ _];rfl
 have e:Known (fun a=>yes (atCut pre a) q=decide (ValidPenPair oldPenRule (norm pol h) a b)) old:=by
   intro c hc m hm;have z:=known c hc m hm;exact (rect pol h pre tail eq _ b z.1 mb z.2 late).symm
 rcases deepChoice _ _ _ _ _ old w t small act with l|r
 · refine ⟨false,?_⟩;unfold portal;rw [be];exact (undoCong _ _ _ old e).trans l
 · refine ⟨true,?_⟩;unfold portal;rw [be];exact (undoCong _ _ _ old.tail (fun c hc=>e c (List.tail_subset _ hc))).trans r
#print axioms deepRaw
end R2.Future
