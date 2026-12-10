import Turns
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Exec
namespace R2.FinitePivot
universe u
variable {P:Type u} [LinearOrder P]
inductive State (P:Type u) [LinearOrder P] where
 | start
 | solo (bar:Bar P)
 | going (dir:Dir) (bar:Bar P)
 | hit
 deriving DecidableEq
def step (pol:InitIncludePolicy) (s:State P) (b:Bar P):State P:=
 match s with
 | .start=>.solo b
 | .solo a=>if hasInclusion a b then .solo (combine pol.initial a b) else .going (edge a b) b
 | .going d a=>if hasInclusion a b then .going d (combine d a b) else
              if edge a b=d then .going d b else .hit
 | .hit=>.hit
def read : State P→Bool | .hit=>false | _=>true
def reader (pol:InitIncludePolicy):Machine.{u,0,u} (Bar P) Bool:=⟨State P,.start,step pol,read⟩
def active (d:Dir) (rev:List (MergedBar P)) (a:MergedBar P):State P:=
 if blank (rev.reverse++[a]) then (if rev.isEmpty then .solo a.range else .going d a.range) else .hit
def abs (k:KlineState P):State P:=match k.pending with | none=>.start | some a=>active k.dir k.doneRev a
def Good (pol:InitIncludePolicy) (k:KlineState P):Prop:=
 (k.pending=none→k.doneRev=[]) ∧ (k.doneRev=[]→k.dir=pol.initial) ∧
 ∀a∈k.pending,∀p∈k.doneRev.head?,Along k.dir p.range a.range
theorem invInit (pol:InitIncludePolicy):Good pol (KlineState.init (P:=P) pol):=by simp [Good,KlineState.init]
theorem invStep (pol:InitIncludePolicy) (k:KlineState P) (b:Bar P) (inv:Good pol k):Good pol (k.step b):=by
 rcases k with ⟨rev,pending,d,n⟩
 rcases inv with ⟨empty,dir,orient0⟩
 cases pending with
 | none=>
   have e:=empty rfl;change rev=[] at e;subst rev
   exact ⟨by simp [KlineState.step],dir,by simp [KlineState.step]⟩
 | some a=>
   by_cases h:hasInclusion a.range b
   · simp only [Good,KlineState.step,h,ite_true,Option.some.injEq,Option.mem_def,reduceCtorEq,false_implies,true_and,forall_eq']
     refine ⟨dir,?_⟩
     intro p hp
     rw [combVal];exact keep _ (orient0 a rfl p hp)
   · simp only [Good,KlineState.step,h,ite_false,List.head?_cons,Option.mem_def,Option.some.injEq,reduceCtorEq,
                false_implies,true_and,forall_eq']
     exact orient h
theorem nextEdge (a next p:MergedBar P) (tail:List (MergedBar P)) (d e:Dir)
 (old:Along d p.range a.range) (new:Along e a.range next.range):
 blank ((a::p::tail).reverse++[next]) =
 (blank ((p::tail).reverse++[a]) && decide (d=e)):=by
 rw [noEnd];change (blank ((a::p::tail).reverse) && turn _ p a next)=_
 rw [turnDir _ old new,List.reverse_cons]
theorem projectStep (pol:InitIncludePolicy) (k:KlineState P) (b:Bar P) (inv:Good pol k):
 abs (k.step b)=step pol (abs k) b:=by
 rcases k with ⟨rev,pen,d,n⟩;rcases inv with ⟨empty,dir,old⟩
 cases pen with
 | none=>
   have e:=empty rfl;change rev=[] at e;subst rev;rfl
 | some a=>
   have hold:∀p∈rev.head?,Along d p.range a.range:=old a rfl
   by_cases hc:hasInclusion a.range b
   · let merged:=mergePair d a (MergedBar.singleton b n)
     have eq:=prefixNoHit rev a merged hold (fun p hp=>by dsimp only [merged];rw [combVal];exact keep _ (hold p hp))
     simp only [KlineState.step,hc,ite_true,abs]
     change active d rev merged=step pol (active d rev a) b
     unfold active
     rw [←eq]
     by_cases z:blank (rev.reverse++[a])=true
     · rw [ite_eq_left z,ite_eq_left z];cases rev with
       | nil=>have dp:d=pol.initial:=dir rfl;simp [step,hc,merged,combVal,dp,MergedBar.singleton]
       | cons p tail=>simp [step,hc,merged,combVal,MergedBar.singleton]
     · simp [z,step]
   · simp only [KlineState.step,hc,ite_false,abs]
     change active (edge a.range b) (a::rev) (MergedBar.singleton b n)=step pol (active d rev a) b
     cases rev with
     | nil=>simp [active,step,blank,scanLocalFractals,scanFractalsFrom,hc,MergedBar.singleton]
     | cons p tail=>
       have nw:Along (edge a.range b) a.range (MergedBar.singleton b n).range:=orient hc
       have diff:=nextEdge a (MergedBar.singleton b n) p tail d _ (hold p (by simp)) nw
       unfold active;rw [diff]
       cases z:blank ((p::tail).reverse++[a]) with
       | false=>simp [step]
       | true=>
         by_cases e:d=edge a.range b
         · rw [e];simp [step,hc,MergedBar.singleton]
         · simp [step,hc,e,Ne.symm e]
theorem runCorrect (pol:InitIncludePolicy) (h:List (Bar P)):
 let k:=(klineMachine pol).run h
 Good pol k ∧ abs k=(reader pol).run h:=by
 induction h using List.reverseRecOn with
 | nil=>exact ⟨invInit _,rfl⟩
 | append_singleton h b ih=>
   obtain ⟨g,eq⟩:=ih
   change Good pol _ ∧ _
   simp only [Machine.run,List.foldl_append,List.foldl_cons,List.foldl_nil]
   exact ⟨invStep pol _ b g,(projectStep pol _ b g).trans (congrArg (fun s=>step pol s b) eq)⟩
theorem projectedRead (k:KlineState P):read (abs k)=blank k.read:=by
 rcases k with ⟨rev,pen,d,n⟩;cases pen with
 | none=>rfl
 | some a=>
   change read (active d rev a)=blank ((a::rev).reverse)
   rw [List.reverse_cons]
   unfold active;cases eq:blank (rev.reverse++[a]) <;> cases rev <;> simp [read] at *
theorem refinesBlank (pol:InitIncludePolicy) (h:List (Bar P)):
 (reader pol).eval h=blank (klineNormalize pol h):=by
 change read ((reader pol).run h)=_
 rw [←(runCorrect pol h).2]
 exact (projectedRead ((klineMachine pol).run h)).trans (congrArg blank (klineMachine_refines pol h))
#print axioms refinesBlank
end R2.FinitePivot
