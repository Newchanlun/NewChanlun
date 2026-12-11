import HeadStream
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs
namespace R2.Head
universe u v w
variable {P:Type u} [LinearOrder P] {S:Type v} [DecidableEq S]
section General
variable {X:Type u} {I:Type v} {O:Type w}
def play (f:X→I→X×List O) (s:X):List I→X×List O
 | []=>(s,[])
 | a::t=>let r:=f s a;let q:=play f r.1 t;(q.1,r.2++q.2)
theorem joinPlay (f:X→I→X×List O) (s:X) (a b:List I):
 play f s (a++b)=let r:=play f s a;let q:= play f r.1 b;(q.1,r.2++q.2):=by
 induction a generalizing s with
 | nil=>simp [play]
 | cons x l ih=>simp only [List.cons_append,play,ih,List.append_assoc]
end General
inductive Buf (P:Type u) [LinearOrder P] | none | one (a:Bar P) | two (a b:Bar P)
abbrev Site (P:Type u) [LinearOrder P] (S:Type v):=Buf P×Table P S
def initSite:Site P S:=(.none,empty)
def normStep (m:Reader P S) (site:Site P S) (c:Bar P):Site P S×List (Tag P S):=
 match site.1 with
 | .none=>((.one c,site.2),[])
 | .one b=>((.two b c,site.2),[])
 | .two a b=>let z:=cell m site.2 b (turn a b c);((.two b c,z.1),z.2)
theorem fromTwo (m:Reader P S) (t:Table P S) (a b:Bar P) (ls:List (Bar P)):
 (play (normStep m) (.two a b,t) ls).2=(sweep m t (a::b::ls)).2:=by
 induction ls generalizing t a b with | nil=>rfl | cons c l ih=>simp only [play,normStep,sweep,ih]
theorem allBars (m:Reader P S) (xs:List (Bar P)):
 (play (normStep m) initSite xs).2=(sweep m empty xs).2:=by
 match xs with
 | []|[_]=>rfl
 | a::b::t=>simpa only [play,initSite,normStep,List.nil_append] using fromTwo m empty a b t
structure RawState (P:Type u) [LinearOrder P] (S:Type v) where
 site:Site P S
 pending:Option (Bar P)
 dir:Dir
def start (pol:InitIncludePolicy):RawState P S:=⟨initSite,none,pol.initial⟩
def rawStep (m:Reader P S) (s:RawState P S) (b:Bar P):RawState P S×List (Tag P S):=
 match s.pending with
 | none=>(⟨s.site,some b,s.dir⟩,[])
 | some a=>if hasInclusion a b then (⟨s.site,some (R2.SegEmpty.Raw.combine s.dir a b),s.dir⟩,[]) else
           let z:=normStep m s.site a;(⟨z.1,some b,if a.hi<b.hi then .up else .down⟩,z.2)
def finalTag (m:Reader P S) (s:RawState P S):List (Tag P S):=s.pending.elim [] (fun a=>(normStep m s.site a).2)
def project (m:Reader P S) (k:KlineState P):RawState P S×List (Tag P S):=
 let v:=play (normStep m) initSite (k.doneRev.reverse.map MergedBar.range)
 (⟨v.1,k.pending.map MergedBar.range,k.dir⟩,v.2)
theorem projStep (m:Reader P S) (k:KlineState P) (b:Bar P):
 project m (k.step b)=let p:=project m k;let q:=rawStep m p.1 b;(q.1,p.2++q.2):=by
 rcases k with ⟨rev,p,d,n⟩;cases p with
 | none=>simp only [project,KlineState.step,rawStep,Option.map_none,Option.map_some,MergedBar.singleton,List.append_nil]
 | some a=>
   unfold project KlineState.step rawStep;dsimp only
   by_cases incl:hasInclusion a.range b
   · simp only [incl,ite_true,Option.map_some,R2.SegEmpty.Raw.rangeComb,MergedBar.singleton,List.append_nil]
   · simp only [incl,ite_false,Option.map_some,MergedBar.singleton,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,joinPlay,play,List.append_nil]
theorem online (m:Reader P S) (pol:InitIncludePolicy) (h:List (Bar P)):
 play (rawStep m) (start pol) h=project m ((klineMachine pol).run h):=by
 induction h using List.reverseRecOn with
 | nil=>rfl
 | append_singleton h b ih=>rw [joinPlay,ih];simp only [Machine.run,List.foldl_append,List.foldl_cons,List.foldl_nil,play,List.append_nil];exact (projStep m _ b).symm
theorem sane (pol:InitIncludePolicy) (h:List (Bar P)):
 let k:KlineState P:=(klineMachine pol).run h
 k.pending=none → k.doneRev=[]:=by
 induction h using List.reverseRecOn with
 | nil=>dsimp only;intro _;rfl
 | append_singleton a b ih=>
   dsimp only
   simp only [Machine.run,List.foldl_append,List.foldl_cons,List.foldl_nil]
   change (KlineState.step _ b).pending=none→_
   unfold KlineState.step;split
   · simp
   · split <;> simp
theorem flush (m:Reader P S) (k:KlineState P) (ok:k.pending=none→k.doneRev=[]):
 (project m k).2++finalTag m (project m k).1=(sweep m empty (k.read.map MergedBar.range)).2:=by
 rw [←allBars];rcases k with ⟨rev,p,d,n⟩;cases p with
 | none=>have z:rev=[]:=ok rfl;subst rev;rfl
 | some a=>simp [project,finalTag,KlineState.read,List.map_append,joinPlay,play]
def rawTags (m:Reader P S) (pol:InitIncludePolicy) (h:List (Bar P)):List (Tag P S):=
 let z:=play (rawStep m) (start pol) h;z.2++finalTag m z.1
theorem correctness (m:Reader P S) (pol:InitIncludePolicy) (h:List (Bar P)):
 List.Forall₂ (Cert m (eAt (norm pol h)) (scanLocalFractals (norm pol h))) (scanLocalFractals (norm pol h)) (rawTags m pol h):=by
 have same:rawTags m pol h=(sweep m empty (((klineMachine pol).run h : KlineState P).read.map MergedBar.range)).2:=by
   unfold rawTags;rw [online];exact flush _ _ (sane _ _)
 rw [same]
 have k:=klineMachine_refines pol h
 change ((klineMachine pol).run h).read=norm pol h at k
 rw [k];exact fromPrices _ _ _
instance [Finite P]:Finite (Buf P):=by
 let code:Buf P→Option (Bar P⊕Bar P×Bar P):=fun b=>match b with | .none=>none | .one a=>some (.inl a)| .two a b=>some (.inr (a,b))
 exact Finite.of_injective code (by intro a b;cases a <;> cases b <;> simp [code])
instance [Finite P] [Finite S]:Finite (RawState P S):=Finite.of_injective (fun s:RawState P S=>(s.site,s.pending,s.dir)) (by intro a b;cases a;cases b;simp)
#print axioms correctness
end R2.Head
