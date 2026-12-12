module

public import ChanLab.Proved.Base.QuietPrefix.Certificate

/-! 局部脚本在任意安静续串的原生锚上逐步重放；每次重放固定自己的非空后尾。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual.QuietPrefix
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Proofs.KlineBasics
open ScanCore Fold Guard Drop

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
theorem replayRegion {p h w tie n ws} (d:MixedEntry.DeepLow p h) (common:membersB w (base p h)=true)
    (sc:script tie (stableBars p h) w n=some ws) (u:List B) (quiet:MixedEntry.out (MixedEntry.stateAt p h u)=true):
    let bs:=norm p (h++u)
    ∃x t,nativeSteps tie bs (Anchor.anchor (stack oldPenRule bs)) n=some (ws.map (·++x::t)):=by
  have no:top∉(MixedEntry.Extra p h u).map mark:=by rw [MixedEntry.deepSignal p h d] at quiet;simpa only [Bool.not_eq_true',decide_eq_false_iff_not] using quiet
  obtain ⟨post,eq,ss,bind⟩:=MixedEntry.cut p h u
  have keep:=(MixedEntry.splitWalk (Head w) (closedHead w) p (h++u) _ _ ss (bind ▸ d.depth) (bind ▸ d.band) (bind ▸ membersOK common)).2 no
  obtain ⟨x,t,anc⟩:=headAnchor w keep
  refine ⟨x,t,?_⟩;rw [anc,eq];exact replay sc post (x::t)

end ChanLab.Base.TernaryResidual.QuietPrefix
