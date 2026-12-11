import Sample
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs T3Local R2.TernObs.Market R2.Head.Checked
namespace Corridor
def script (tie:PenTiePolicy) (bs:Books) (w:Word):Nat→Option (List Word)
 | 0=>some [w]
 | n+1=>if sealedIn bs w then (inside tie bs none w).bind (fun v=>(script tie bs v n).map (w::·)) else none
def nativeSteps (tie:PenTiePolicy) (bs:Books) (w:Word):Nat→Option (List Word)
 | 0=>some [w]
 | n+1=>(repairAt oldPenRule tie bs none w).bind (fun v=>(nativeSteps tie bs v n).map (w::·))
theorem replay {tie bs w n ws} (yes:script tie bs w n=some ws) (post:Books) (tail:Word):
    nativeSteps tie (bs++post) (w++tail) n=some (ws.map (·++tail)):=by
  induction n generalizing w ws with
  | zero=>cases yes;rfl
  | succ n ih=>
    simp only [script] at yes
    split at yes
    · rename_i good
      obtain ⟨v,s,z⟩:=Option.bind_eq_some_iff.mp yes
      obtain ⟨ys,innerOK,rfl⟩:=Option.map_eq_some_iff.mp z
      have st:=pull s (fun x xm=>of_decide_eq_true (List.all_eq_true.mp good x xm)) post tail
      rw [nativeSteps,st];simp only [Option.bind_some,ih innerOK,Option.map_some,List.map_cons]
    · contradiction
theorem replayRegion {p h w tie n ws} (d:Mixed.DeepLow p h) (common:membersB w (base p h)=true)
    (sc:script tie (stableBars p h) w n=some ws) (u:List B) (quiet:Mixed.out (Mixed.stateAt p h u)=true):
    let bs:=norm p (h++u)
    ∃x t,nativeSteps tie bs (R2.Wipe.anchor (stack oldPenRule bs)) n=some (ws.map (·++x::t)):=by
  have no:top∉(Mixed.Extra p h u).map mark:=by rw [Mixed.deepSignal p h d] at quiet;simpa only [Bool.not_eq_true',decide_eq_false_iff_not] using quiet
  obtain ⟨post,eq,ss,bind⟩:=Mixed.cut p h u
  have keep:=(Mixed.splitWalk (Head w) (closedHead w) p (h++u) _ _ ss (bind ▸ d.depth) (bind ▸ d.band) (bind ▸ membersOK common)).2 no
  obtain ⟨x,t,anc⟩:=headAnchor w keep
  refine ⟨x,t,?_⟩;rw [anc,eq];exact replay sc post (x::t)
def stages:=steps .preferLater (stableBars pol H) triple 6
private theorem fixed16:
   accept pol .preferEarlier H 3 6 .wait=true ∧ membersB triple (base pol H)=true ∧
   script .preferLater (stableBars pol H) triple 6=some stages ∧ Mixed.encode (Mixed.startAt pol H)=.one:=by
  repeat' apply And.intro
  all_goals decide +kernel
theorem allSix (u:List B) (quiet:Mixed.out (u.foldl Mixed.next .one)=true):
    let bs:=norm pol (H++u)
    ∃x t,nativeSteps .preferLater bs (R2.Wipe.anchor (stack oldPenRule bs)) 6 =
      some (stages.map (·++x::t)):=by
  exact replayRegion (acceptOK fixed16.1).deep fixed16.2.1 fixed16.2.2.1 u
    (by simpa only [Mixed.stateAt,fixed16.2.2.2] using quiet)
theorem quietBits (u:List B) (q:Mixed.out (u.foldl Mixed.next .one)=true):
    Mixed.nativeAt pol .preferEarlier (H++u)=true ∧ Mixed.nativeAt pol .preferLater (H++u)=false:=
  ⟨(earlier u).trans q,later u⟩
#print axioms allSix
#print axioms quietBits
end Corridor
