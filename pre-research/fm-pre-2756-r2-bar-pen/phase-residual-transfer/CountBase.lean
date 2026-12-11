import PriceGraph
import Replay
import Slack
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace Phase
set_option maxHeartbeats 3000000
abbrev B:=Bar F
def win (r q:Option B) (a:B):Nat:=match r,q with
  | some b,some c=>if (R2.Head.turn b c a).isSome then 1 else 0
  | _,_=>0
theorem wsize (i:Nat) (c b a:K F):
    (window3 i c b a).length=win (some c.range) (some b.range) a.range:=by
  rcases R2.Head.winCases i c b a with ⟨w,t⟩|⟨x,w,_,_,t⟩ <;> simp [w,win,t]
theorem snocSize (r:List (K F)) (a:K F):
   (scanLocalFractals (a::r).reverse).length=(scanLocalFractals r.reverse).length+
    win (R2.SegEmpty.Raw.takeR r.tail) (R2.SegEmpty.Raw.takeR r) a.range:=by
  rw [scanSnoc,List.length_append];congr 1
  cases r with
  | nil=>rfl
  | cons b t=>cases t with
    | nil=>rfl
    | cons c s=>exact wsize _ c b a
abbrev CountState:=Mixed.DState × Fin 5
def bump (n:Fin 5) (k:Nat):Fin 5:=⟨(n.val+k)%5,Nat.mod_lt _ (by decide)⟩
def project (cut:Nat) (k:KlineState F):CountState:=
  (Mixed.project cut k,⟨Mixed.count k%5,Nat.mod_lt _ (by decide)⟩)
def advance (s:CountState) (b:B):CountState:=
  let (d,n):=s
  let add:=match d.pending with
    | none=>0 | some a=>if hasInclusion a b then 0 else win d.lag2 d.lag1 a
  (Mixed.feed d b,bump n add)
def peek (s:CountState):Fin 5:=
  bump s.2 (s.1.pending.elim 0 (win s.1.lag2 s.1.lag1))
theorem extendOne (cut:Nat) (k:KlineState F) (b:B) (bd:cut≤Mixed.count k):
  project cut (k.step b)=advance (project cut k) b:=by
  apply Prod.ext (Mixed.stepProject cut k b bd).1
  rcases k with ⟨r,pend,d,n⟩
  cases pend with
  | none=>apply Fin.ext;simp [project,advance,bump,Mixed.count,KlineState.step,Mixed.project]
  | some a=>
    by_cases inc:hasInclusion a.range b
    · apply Fin.ext;simp [project,advance,bump,Mixed.count,KlineState.step,Mixed.project,inc]
    · apply Fin.ext
      simp [project,advance,bump,Mixed.count,KlineState.step,Mixed.project,inc,Nat.mod_add_mod]
      exact congrArg (·%5) (by simpa only [List.reverse_cons] using snocSize r a)
theorem extend (u:List B) (cut:Nat) (k:KlineState F) (bd:cut≤Mixed.count k):
    project cut (u.foldl KlineState.step k)=u.foldl advance (project cut k):=by
  induction u generalizing k with
  | nil=>rfl
  | cons b v ih=>rw [List.foldl_cons,List.foldl_cons,←extendOne cut k b bd]
                 apply ih _ (Mixed.stepProject cut k b bd).2
theorem peekRead (cut:Nat) (k:KlineState F) (sane:k.pending=none→k.doneRev=[]):
    (peek (project cut k)).val=(scanLocalFractals k.read).length%5:=by
  rcases k with ⟨r,p,d,n⟩
  cases p with
  | none=>have e:r=[]:=sane rfl;subst r;rfl
  | some a=>
    change ((_ %5+_)%5)=(scanLocalFractals (a::r).reverse).length%5
    rw [snocSize,Nat.mod_add_mod];rfl
end Phase
