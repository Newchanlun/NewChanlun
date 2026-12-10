import Keys
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec
namespace R2.Future
universe u
variable {P:Type u} [LinearOrder P]
abbrev C (P:Type u) [LinearOrder P]:=PenPivotCluster P
abbrev st (P:Type u) [LinearOrder P]:=List (C P)
def members (c:C P):=c.first::c.laterRev
def link (ok:Fr P→Bool) (p:Option (C P)):Option (List (Fr P)):=
 match p with
 | none=>some []
 | some c=>((members c).filter (fun m=>ok m.1)).head?.map (fun m=>m.1::m.2)
def undo (ok better:Fr P→Bool):st P→Option (List (Fr P)×st P)
 | []=>none
 | p::t=>
   if better p.first.1 then
     match link ok t.head? with
     | some back=>some (back,t)
     | none=>match t with | []=>none | _::earlier=>undo ok better earlier
   else none
inductive Edit (P:Type u) [LinearOrder P] where
 | keep | augment (back:List (Fr P)) | attach (back:List (Fr P)) (retained:st P)
def applied (e:Edit P) (x:Fr P) (s:st P):st P:=
 match e with
 | .keep=>s
 | .augment back=>match s with | []=>[] | a::t=>{a with laterRev:=(x,back)::a.laterRev}::t
 | .attach back t=>⟨(x,back),[]⟩::t
def onUndo : Option (List (Fr P)×st P)→Edit P | none=>.keep | some (w,t)=>.attach w t
def plan (kind:FractalKind) (ok same better:Fr P→Bool) (s:st P):Edit P:=
 match s with
 | []=>.attach [] []
 | a::t=>
   if same a.first.1 then (link ok t.head?).elim .keep .augment
   else if kind=a.first.1.kind then onUndo (undo ok better s)
   else match link ok (some a) with
     | some p=>.attach p s
     | none=>onUndo (undo ok better t)
theorem linkReal (e:Fr P→Fr P→Bool) (x:Fr P) (p:Option (C P)):
 penPivots.linkPivot e p x=(link (e · x) p).map (fun v=>(x,v)):=by
 cases p with
 | none=>rfl
 | some a=>simp [penPivots.linkPivot,link,members,Function.comp_def]
theorem undoReal (e:Fr P→Fr P→Bool) (x:Fr P) (s:st P):
 penPivots.rewindPivots e x s=(undo (e · x) (penPivots.betterExtreme x) s).map (fun ⟨b,t⟩=>(⟨(x,b),[]⟩:C P)::t):=by
 match s with
 | []=>rfl
 | [a]=>
   rw [penPivots.rewindPivots.eq_def,undo];simp only [linkReal]
   split <;> rfl
 | a::b::t=>
   rw [penPivots.rewindPivots.eq_def,undo];simp only [linkReal]
   split
   · cases z:link (e · x) (some b) with
     | none=>simpa [z] using undoReal e x t
     | some m=>simp [z]
   · rfl
termination_by s.length
theorem useUndo (e:Fr P→Fr P→Bool) (x:Fr P) (s original:st P):
 applied (onUndo (undo (e · x) (penPivots.betterExtreme x) s)) x original=(penPivots.rewindPivots e x s).getD original:=by
 rw [undoReal];cases undo (e · x) (penPivots.betterExtreme x) s <;> rfl
theorem trueStep (e:Fr P→Fr P→Bool) (x:Fr P) (s:st P):
 applied (plan x.kind (e · x) (penPivots.equalExtreme x) (penPivots.betterExtreme x) s) x s=penPivots.stepPivots e s x:=by
 cases s with
 | nil=>rfl
 | cons a t=>
   unfold plan;rw [penPivots.stepPivots]
   simp only [linkReal]
   split
   · cases link (e · x) t.head? <;> rfl
   · split
     · exact useUndo _ _ _ _
     · cases link (e · x) (some a) with
       | none=>exact useUndo _ _ _ _
       | some w=>rfl
def Known (A:Fr P→Prop) (s:st P):Prop:=∀c∈s,∀m∈members c,A m.1
theorem linkCong (c:Option (C P)) (f g:Fr P→Bool) (eq:∀d∈c,∀m∈members d,f m.1=g m.1):
 link f c=link g c:=by
 cases c with
 | none=>rfl
 | some d=>
   have e:(members d).filter (fun m=>f m.1)=(members d).filter (fun m=>g m.1):=List.filter_congr (fun m hm=>eq d rfl m hm)
   simp only [link,e]
theorem undoCong (f g d:Fr P→Bool) (s:st P) (eq:Known (fun a=>f a=g a) s):undo f d s=undo g d s:=by
 match s with
 | []=>rfl
 | [a]=>simp [undo,link]
 | a::b::t=>
   rw [undo,undo];split
   · have eq':link f (some b)=link g (some b):=linkCong _ _ _ (fun c hc m hm=>by
       have z:b=c:=by simpa using hc
       subst c;exact eq b (by simp) _ hm)
     simp only [List.head?_cons,eq'];cases link g (some b) with
     | none=> exact undoCong f g d t (fun c hc=>eq c (by simp [hc]))
     | some _=>rfl
   · rfl
termination_by s.length
theorem planCong (k:FractalKind) (f g same better:Fr P→Bool) (s:st P) (e:Known (fun a=>f a=g a) s):
 plan k f same better s=plan k g same better s:=by
 cases s with
 | nil=>rfl
 | cons a t=>
   have eq:link f t.head?=link g t.head?:=linkCong _ _ _ (fun c hc=>e c (List.mem_cons_of_mem a (List.mem_of_mem_head? hc)))
   have ea:link f (some a)=link g (some a):=linkCong _ _ _ (fun c hc=>by
     have z:a=c:=by simpa using hc
     subst c;exact e a (by simp))
   simp only [plan,eq,ea,undoCong f g better (a::t) e,undoCong f g better t (fun c hc=>e c (by simp [hc]))]
def sameAs (q:Key P) (a:Fr P):Bool:=q.kind=a.kind && extreme q=a.extreme
def beats (q:Key P) (a:Fr P):Bool:=q.kind=a.kind && (if a.kind=.top then a.extreme<extreme q else extreme q<a.extreme)
def table (pre:List (K P)) (s:st P) (q:Key P):Edit P:=
 plan q.kind (fun a=>yes (atCut pre a) q) (sameAs q) (beats q) s
theorem tableStep (pol:InitIncludePolicy) (h:List (Bar P)) (pre tail:List (K P)) (geom:norm pol h=pre++tail)
 (s:st P) (stable:Known (fun a=>a∈scanLocalFractals (norm pol h) ∧ a.center≤pre.length) s)
 (b:Fr P) (mem:b∈scanLocalFractals (norm pol h)) (late:pre.length≤b.center):
 applied (table pre s (query pre.length tail b)) b s=penPivots.stepPivots (fun a q=>decide (ValidPenPair oldPenRule (norm pol h) a q)) s b:=by
 let q:=query pre.length tail b
 have same:sameAs q=penPivots.equalExtreme b:=by funext a;unfold sameAs;rw [show extreme q=b.extreme from qe _ _ _];rfl
 have be:beats q=penPivots.betterExtreme b:=by funext a;unfold beats;rw [show extreme q=b.extreme from qe _ _ _];rfl
 unfold table;change applied (plan b.kind _ (sameAs q) (beats q) s) b s=_
 rw [same,be,←trueStep]
 congr 1
 apply planCong
 intro c hc m hm
 have ⟨h₁,h₂⟩:=stable c hc m hm
 exact (rect pol h pre tail geom m.1 b h₁ mem h₂ late).symm
#print axioms tableStep
end R2.Future
