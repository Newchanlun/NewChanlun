import Rewind
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.PenInvariantsBase
namespace R2.Future
universe u
variable {P:Type u} [LinearOrder P]
/-- 异性端点成对保护：紧邻新帧仅允许补等价位替身，旧帧及更老前缀不变。栈表以新帧在左。 -/
def Anchored (a:Fr P×List (Fr P)) (b:C P) (old s:st P):Prop:=
 ∃front alt,s=front++⟨a,alt⟩::b::old
theorem unchanged {s:st P} {a:C P} {b:C P} {old:st P} (tail:a::b::old <:+ s):
 Anchored a.first b old s:=by rcases tail with ⟨front,rfl⟩;exact ⟨front,a.laterRev,rfl⟩
theorem undoProtect (e:Fr P→Fr P→Bool) (x:Fr P) (a b:C P) (old front:st P)
 (da:penPivots.betterExtreme x a.first.1=false) (db:penPivots.betterExtreme x b.first.1=false)
 (out:st P) (res:penPivots.rewindPivots e x (front++a::b::old)=some out): a::b::old <:+ out:=by
 match front with
 | []=>rw [List.nil_append,penPivots.rewindPivots.eq_def] at res;simp [da] at res
 | [p]=>
   rw [List.cons_append,List.nil_append,penPivots.rewindPivots.eq_def] at res
   simp only [List.head?_cons] at res
   split at res
   · cases h:penPivots.linkPivot e (some a) x with
     | some m=>simp only [h,Option.some.injEq] at res;subst out;exact ⟨[_],rfl⟩
     | none=>simp only [h] at res;rw [penPivots.rewindPivots.eq_def] at res;simp [db] at res
   · contradiction
 | p::q::t=>
   simp only [List.cons_append] at res
   rw [penPivots.rewindPivots.eq_def] at res
   simp only [List.head?_cons] at res
   split at res
   · cases h:penPivots.linkPivot e (some q) x with
     | some m=>simp only [h,Option.some.injEq] at res;subst out;exact ⟨_::q::t,rfl⟩
     | none=>simp only [h] at res;exact undoProtect e x a b old t da db out res
   · contradiction
termination_by front.length
theorem undoGet (e:Fr P→Fr P→Bool) (x:Fr P) (a b:C P) (old front fallback:st P)
 (da:penPivots.betterExtreme x a.first.1=false) (db:penPivots.betterExtreme x b.first.1=false)
 (h:Anchored a.first b old fallback):
 Anchored a.first b old ((penPivots.rewindPivots e x (front++a::b::old)).getD fallback):=by
 cases z:penPivots.rewindPivots e x (front++a::b::old) with
 | none=>exact h
 | some v=>exact unchanged (undoProtect e x a b old front da db v z)
theorem nextAnchored (e:Fr P→Fr P→Bool) (x:Fr P) (a:Fr P×List (Fr P)) (b:C P) (old s:st P)
 (h:Anchored a b old s) (da:penPivots.betterExtreme x a.1=false) (db:penPivots.betterExtreme x b.first.1=false):
 Anchored a b old (penPivots.stepPivots e s x):=by
 obtain ⟨front,alt,rfl⟩:=h
 let u:C P:=⟨a,alt⟩
 have oldA (front:st P):Anchored a b old (front++u::b::old):=⟨front,alt,rfl⟩
 cases front with
 | nil=>
   rw [List.nil_append,penPivots.stepPivots]
   split
   · split <;> exact ⟨[],_,rfl⟩
   · split
     · exact undoGet e x u b old [] _ da db (oldA [])
     · split
       · exact ⟨[_],alt,rfl⟩
       · rw [penPivots.rewindPivots.eq_def];simp only [db,Bool.false_eq_true,ite_false,Option.getD_none];exact oldA []
 | cons p t=>
   rw [List.cons_append,penPivots.stepPivots]
   split
   · split <;> exact ⟨_::t,alt,rfl⟩
   · split
     · exact undoGet e x u b old (p::t) _ da db (oldA (p::t))
     · split
       · exact ⟨_::p::t,alt,rfl⟩
       · exact undoGet e x u b old t _ da db (oldA (p::t))
theorem foldAnchored (e:Fr P→Fr P→Bool) (xs:List (Fr P)) (a:Fr P×List (Fr P)) (b:C P) (old s:st P)
 (h:Anchored a b old s) (no:∀x∈xs,penPivots.betterExtreme x a.1=false ∧ penPivots.betterExtreme x b.first.1=false):
 Anchored a b old (xs.foldl (penPivots.stepPivots e) s):=by
 induction xs generalizing s with
 | nil=>exact h
 | cons x t ih=>
   obtain ⟨f,g⟩:=no x (by simp)
   exact ih _ (nextAnchored e x a b old _ h f g) (fun z hz=>no z (by simp [hz]))
def Between (v w x:P):Prop:=min v w≤x ∧ x≤max v w
def Shared (a b:Fr P):Prop:=a.kind=b.kind ∧ a.extreme=b.extreme
theorem noBetterInside (r:PenRule) (bs:List (K P)) (o y a x:Fr P) (edge:ValidPenPair r bs o y)
 (sh:Shared o a) (inside:Between o.extreme y.extreme x.extreme):
 penPivots.betterExtreme x y=false ∧ penPivots.betterExtreme x a=false:=by
 have eq:penPivots.betterExtreme x a=penPivots.betterExtreme x o:=by simp only [penPivots.betterExtreme,←sh.1,←sh.2]
 rw [eq]
 have ne:=edge.1;have geom:=edge.2.2.2.2.1
 unfold Between at inside
 cases ko:o.kind <;> cases ky:y.kind
 · exact (ne (ko.trans ky.symm)).elim
 · have g:y.middle.range.strictUp o.middle.range:=by simpa only [ko,reduceCtorEq,↓reduceIte] using geom
   have dn:y.extreme < o.extreme:=by simp only [LocalFractal.extreme,ko,ky];exact lt_of_le_of_lt y.middle.range.ordered g.2
   rw [min_eq_right dn.le,max_eq_left dn.le] at inside
   cases kx:x.kind <;> simp [penPivots.betterExtreme,ko,ky,kx,not_lt_of_ge inside.1,not_lt_of_ge inside.2]
 · have g:o.middle.range.strictUp y.middle.range:=by simpa only [ko,↓reduceIte] using geom
   have up:o.extreme < y.extreme:=by simp only [LocalFractal.extreme,ko,ky];exact lt_of_le_of_lt o.middle.range.ordered g.2
   rw [min_eq_left up.le,max_eq_right up.le] at inside
   cases kx:x.kind <;> simp [penPivots.betterExtreme,ko,ky,kx,not_lt_of_ge inside.1,not_lt_of_ge inside.2]
 · exact (ne (ko.trans ky.symm)).elim
theorem corridor (r:PenRule) (bs:List (K P)) (e:Fr P→Fr P→Bool) (o y:Fr P) (back:List (Fr P)) (b:C P) (old s:st P)
 (edge:ValidPenPair r bs o y) (sh:Shared o b.first.1) (anch:Anchored (y,back) b old s)
 (xs:List (Fr P)) (inside:∀x∈xs,Between o.extreme y.extreme x.extreme):
 Anchored (y,back) b old (xs.foldl (penPivots.stepPivots e) s):=
 foldAnchored e xs _ _ _ _ anch (fun z hz=>noBetterInside r bs o y _ z edge sh (inside z hz))
#print axioms corridor
end R2.Future
