import PenWord
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Proofs.PenBridge Chan.Exec
namespace R2.SegEmpty.Raw
universe u
variable {P:Type u} [LinearOrder P]
abbrev Mark (P:Type u):=FractalKind×P
def mark (f:LocalFractal P):Mark P:=(f.kind,f.extreme)
def pairEdge (s t:Mark P):Letter P:=(if s.1=.bottom then .up else .down,s.2,t.2)
/-- 上次分型及已过价格门状态。 -/
abbrev G (P:Type u):=Option (Mark P)×S P
def add (g:G P) (s:Mark P):G P:=(some s,match g.1 with | none=>g.2 | some t=>step g.2 (pairEdge t s))
def beginG:G P:=(none,.start)
def seen (fs:List (LocalFractal P)):G P:=(fs.map mark).foldl add beginG
theorem connected (r:PenRule) (bs:List (MergedBar P)) (a:RetainedFractal P) (t:List (LocalFractal P)) (s:S P)
 (chain:(a.pivot::t).IsChain (ValidPenPair r bs)):
 ((t.map mark).foldl add (some (mark a.pivot),s)).2 = (((connectPivots a t).map letter).foldl step s):=by
 induction t generalizing a s with
 | nil=>rfl
 | cons b t ih=>
   obtain ⟨e,c⟩:=List.isChain_cons_cons.mp chain
   have ok:=And.intro e.1 e.2.1
   rw [connectPivots, dite_eq_left ok]
   exact ih ⟨b,some a.pivot,by simpa using ok⟩ _ c
theorem parsed (r:PenRule) (bs:List (MergedBar P)) (tie:PenTiePolicy)
 (chain:(scanLocalFractals bs).IsChain (ValidPenPair r bs)):
 (seen (scanLocalFractals bs)).2=reader.run ((parsePens r bs tie).map letter):=by
 unfold parsePens
 rw [R2.Wipe.chainAll _ _ _ chain]
 cases e:scanLocalFractals bs with
 | nil=>rfl
 | cons a t=>
   rw [e] at chain
   exact connected r bs ⟨a,none,by simp⟩ t .start chain
def wmark (a b c:Bar P):Option (Mark P):=
 match classifyTriple a b c with
 | some .top=>some (.top,b.hi)
 | some .bottom=>some (.bottom,b.lo)
 | _=>none
def bump (g:G P) : Option (Mark P)→G P | none=>g | some w=>add g w
theorem win (i:Nat) (a b c:MergedBar P) (g:G P):
 ((window3 i a b c).map mark).foldl add g=bump g (wmark a.range b.range c.range):=by
 simp only [window3,scanFractalsFrom,wmark]
 split <;> simp_all [bump,add,mark,LocalFractal.extreme]
structure Cache (P:Type u) [LinearOrder P] where
 lag2:Option (Bar P)
 lag1:Option (Bar P)
 current:Option (Bar P)
 dir:Dir
 sealed:G P
def nextGate (g:G P) (r s:Option (Bar P)) (a:Bar P):G P:=
 match r,s with | some p,some q=>bump g (wmark p q a) | _,_=>g
def initial (pol:InitIncludePolicy):Cache P:=⟨none,none,none,pol.initial,beginG⟩
def combine (d:Dir) (a b:Bar P):Bar P:=(mergePair d (MergedBar.singleton a 0) (MergedBar.singleton b 0)).range
theorem rangeComb (d:Dir) (a b:MergedBar P):(mergePair d a b).range=combine d a.range b.range:=by cases d <;> rfl
def feed (s:Cache P) (b:Bar P):Cache P:=
 match s.current with
 | none=>{s with current:=some b}
 | some a=>if hasInclusion a b then {s with current:=some (combine s.dir a b)} else
     ⟨s.lag1,some a,some b,if a.hi<b.hi then .up else .down,nextGate s.sealed s.lag2 s.lag1 a⟩
def read (s:Cache P):Bool:=match s.current with
 | none=>true
 | some a=>Bool.not (accepts (nextGate s.sealed s.lag2 s.lag1 a).2)
def rawReader (pol:InitIncludePolicy):Machine (Bar P) Bool:=⟨Cache P,initial pol,feed,read⟩
def takeR (r:List (MergedBar P)):=r.head?.map MergedBar.range
def project (k:KlineState P):Cache P:=
 ⟨takeR k.doneRev.tail,takeR k.doneRev,k.pending.map MergedBar.range,k.dir,seen (scanLocalFractals k.doneRev.reverse)⟩
theorem post (r:List (MergedBar P)) (a:MergedBar P):
 seen (scanLocalFractals (a::r).reverse)=nextGate (seen (scanLocalFractals r.reverse)) (takeR r.tail) (takeR r) a.range:=by
 rw [scanSnoc];simp only [seen,List.map_append,List.foldl_append]
 cases r with
 | nil=>rfl
 | cons b r=>cases r with
   | nil=>rfl
   | cons c _=>exact win _ c b a _
theorem pstep (k:KlineState P) (b:Bar P):project (k.step b)=feed (project k) b:=by
 rcases k with ⟨rev,pen,d,n⟩;cases pen with
 | none=>rfl
 | some a=>
   by_cases h:hasInclusion a.range b
   · simp [KlineState.step,feed,project,h,rangeComb,MergedBar.singleton]
   · simp [KlineState.step,feed,project,h,takeR,MergedBar.singleton]
     simpa [takeR] using post rev a
theorem readProject (k:KlineState P):read (project k)=Bool.not (accepts (seen (scanLocalFractals k.read)).2):=by
 rcases k with ⟨rev,pending,d,n⟩;cases pending with
 | none=>rfl
 | some a=>simp only [KlineState.read,read,project,Option.map_some,post]
theorem steps (pol:InitIncludePolicy) (h:List (Bar P)):project ((klineMachine pol).run h)=(rawReader pol).run h:=by
 induction h using List.reverseRecOn with
 | nil=>rfl
 | append_singleton h b ih=>
   simp only [Machine.run,List.foldl_append,List.foldl_cons,List.foldl_nil]
   exact (pstep _ _).trans (congrArg (fun s=>feed s b) ih)
theorem readAll (pol:InitIncludePolicy) (h:List (Bar P)):
 (rawReader pol).eval h=Bool.not (accepts (seen (scanLocalFractals (klineNormalize pol h))).2):=by
 change read ((rawReader pol).run h)=_
 rw [←steps]
 exact (readProject ((klineMachine pol).run h)).trans (congrArg (fun bs=>Bool.not (accepts (seen (scanLocalFractals bs)).2)) (klineMachine_refines pol h))
theorem rawChain (pol:InitIncludePolicy) (r:PenRule) (tie:PenTiePolicy) (h:List (Bar P))
 (chain:(scanLocalFractals (klineNormalize pol h)).IsChain (ValidPenPair r (klineNormalize pol h))):
 (rawReader pol).eval h=(segmentTrace .main (parsePens r (klineNormalize pol h) tie) 0).isEmpty:=by
 rw [readAll,parsed r _ tie chain,←wordEq];rfl
instance finDir:Finite Dir:=Finite.of_injective (fun (d:Dir)=>decide (d=.up)) (by intro a b;cases a <;> cases b <;> simp)
instance finKind:Finite FractalKind:=Finite.of_injective (fun (d:FractalKind)=>decide (d=.top)) (by intro a b;cases a <;> cases b <;> simp)
instance finBar [Finite P]:Finite (Bar P):=Finite.of_injective (fun (a:Bar P)=>(a.lo,a.hi)) (by intro a b e;cases a;cases b;simpa using e)
instance [Finite P]:Finite (Cache P):=Finite.of_injective (fun (s:Cache P)=>(s.lag2,s.lag1,s.current,s.dir,s.sealed)) (by intro a b e;cases a;cases b;simpa using e)
#print axioms rawChain
end R2.SegEmpty.Raw
