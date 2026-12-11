import Fence
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs T3Local
namespace Corridor
inductive Mode | hot | wait deriving DecidableEq,Repr
abbrev sat (tie:PenTiePolicy) (bs:Books):=penPivots.saturatePivots tie (rawEdge oldPenRule bs) (scanLocalFractals bs)
def bothB (w:Word):Bool:=let t:=(w.map mark).drop 2; decide (bottom∈t ∧ top∈t)
def terminal (tie:PenTiePolicy) (bs:Books) (w:Word):Option Mode:=
  if bothB w then some .hot else match tie,w with
  | .preferEarlier,a::b::c::_=>if fenceB bs a b c then some .wait else none
  | _,_=>none

def compile (tie:PenTiePolicy) (bs:Books):Nat→Word→Option Mode
 | 0,w=>terminal tie bs w
 | n+1,w=> (terminal tie bs w).orElse (fun _=>if sealedIn bs w then (inside tie bs none w).bind (compile tie bs n) else none)

def End (m:Mode) (bs:Books) (w:Word):Prop:=match m with
 | .hot=>Both (w.map mark)
 | .wait=>∃a b c t,Fence bs a b c ∧ w=a::b::c::t
theorem embAppend (a t:Word):Emb a (a++t):=by
  induction a with
  | nil=>exact .nil _
  | cons x r ih=>exact .keep (drefl x) ih
theorem termOK {tie bs w m} (z:terminal tie bs w=some m) (post:Books) (n:Nat) (x:Fr F) (t:Word):
    End m bs (sat tie (bs++post) n (w++x::t)):=by
  unfold terminal at z
  split at z
  · rename_i yes;cases z;apply embBoth (satEmbed ..)
    have both:bottom∈(w.map mark).drop 2 ∧ top∈(w.map mark).drop 2:=of_decide_eq_true yes
    exact embBoth (embAppend w (x::t)) both
  · split at z
    · rename_i a b c rest _
      split at z
      · rename_i ck;cases z
        have f:=fenceOK ck
        obtain ⟨d,v,e⟩:∃d v,rest++x::t=d::v:=by cases rest <;> exact ⟨_,_,rfl⟩
        refine ⟨a,b,c,(remains f post n d v).choose,f,?_⟩
        change sat .preferEarlier (bs++post) n (a::b::c::(rest++x::t))=_
        rw [e];exact (remains f post n d v).choose_spec
      · contradiction
    · contradiction

theorem simulated {tie bs j w m} (z:compile tie bs j w=some m) (post:Books) (fuel:Nat) (enough:j≤fuel) (x:Fr F) (r:Word):
    End m bs (sat tie (bs++post) fuel (w++x::r)):=by
  induction j generalizing w fuel with
  | zero=>exact termOK z post fuel x r
  | succ n ih=>
    change (terminal tie bs w).orElse _=some m at z
    cases e:terminal tie bs w with
    | some endM=>rw [e] at z;cases z;exact termOK e post fuel x r
    | none=>
      rw [e] at z
      change (if sealedIn bs w then _ else none)=some m at z
      split at z
      · rename_i se
        obtain ⟨v,st,more⟩:=Option.bind_eq_some_iff.mp z
        have exactStep:=pull st (fun a ma=>of_decide_eq_true ((List.all_eq_true.mp se) a ma)) post (x::r)
        cases fuel with
        | zero=>omega
        | succ f=>
          change penPivots.penRepair _ _ _ _ _=some (v++x::r) at exactStep
          simp only [sat,penPivots.saturatePivots,exactStep]
          exact ih more f (by omega)
      · contradiction
#print axioms simulated
end Corridor
