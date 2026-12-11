module

public import ChanLab.Proved.Base.MixedEntry.Phase

/-! 两个同相位深低带入口，只须比较在突破前的共同后缀；两种破平均可各自使用。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual

open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Fold Guard Drop
namespace MixedEntry
structure DeepLow (p:InitIncludePolicy) (h:List B):Prop where
  depth:5≤(base p h).length
  band:Lows (base p h)
theorem matureDeep (p:InitIncludePolicy) (h:List B) (d:5≤(base p h).length):mature (startAt p h)=true:=by
  have non:scanLocalFractals (stableBars p h)≠[]:=by
    intro eq
    change 5≤((scanLocalFractals (stableBars p h)).foldl _ []).length at d
    rw [eq] at d;contradiction
  let k:=Cycle.stream p h
  rw [←sealed] at non
  change scanLocalFractals k.doneRev.reverse≠[] at non
  change (k.doneRev.tail.head?.map MergedBar.range).isSome && (k.doneRev.head?.map MergedBar.range).isSome && (k.pending.map MergedBar.range).isSome=true
  cases pend:k.pending with
  | none=>have z:k.doneRev=[]:=Cycle.sane p h pend;rw [z] at non;contradiction
  | some bar=>cases r:k.doneRev with
    | nil=>rw [r] at non;contradiction
    | cons c t=>cases t with
      | nil=>rw [r] at non;contradiction
      | cons d l=>rfl

def stateAt (p:InitIncludePolicy) (h u:List B):Q:=u.foldl next (encode (startAt p h))
theorem deepSignal (p:InitIncludePolicy) (h:List B) (d:DeepLow p h) (u:List B):
    out (stateAt p h u)= !decide (top∈(Extra p h u).map mark):=by
  rw [stateAt,←compact u _ (pStart p h) (matureDeep _ _ d.depth),readQ,detector]

/-- 只看深度和最近两帧的价带；不查任何首对、成员前驱或饱和条件。 -/
theorem absorbs (p:InitIncludePolicy) (h:List B) (d:DeepLow p h) (tie:PenTiePolicy) (u:List B)
   (high:out (stateAt p h u)=false):emptyAt p tie (h++u)=false:=by
  rw [deepSignal p h d] at high
  have hi:top∈(Extra p h u).map mark:=by simpa only [Bool.not_eq_false',decide_eq_true_eq] using high
  obtain ⟨_,_,split,bind⟩:=cut p h u
  have ok:TopTwo (fun _=>True) (base p h):=by
    have dep:=d.depth;generalize base p h=s at dep ⊢
    match s with
    | []|[_]=>contradiction
    | _::_::_=>exact ⟨fun _ _=>True.intro,fun _ _=>True.intro⟩
  have z:=splitWalk (fun _=>True) (fun _ _ _=>True.intro) p (h++u) _ _ split (bind ▸ d.depth) (bind ▸ d.band) (bind ▸ ok)
  exact lockedRead p tie _ (z.1 hi)
theorem later (p:InitIncludePolicy) (h:List B) (d:DeepLow p h) (tie:PenTiePolicy) (u:List B)
    (high:stateAt p h u=.live) (v:List B):emptyAt p tie ((h++u)++v)=false:=by
  rw [List.append_assoc];apply absorbs p h d tie
  simpa only [stateAt,List.foldl_append,show u.foldl next (encode (startAt p h))=.live from high] using liveLaw v

/-- 同相位、任意成员/首对的两个深低带入口：右等价只须在不突破的正规后缀上判断。 -/
theorem quietSuffices {p h k} (d:DeepLow p h) (e:DeepLow p k)
    (same:encode (startAt p h)=encode (startAt p k)) (tie:PenTiePolicy):
    (∀u:List B,emptyAt p tie (h++u)=emptyAt p tie (k++u)) ↔
    ∀u:List B,out (stateAt p h u)=true → emptyAt p tie (h++u)=emptyAt p tie (k++u):=by
  constructor
  · exact fun a u _=>a u
  · intro a u
    cases z:out (stateAt p h u) with
    | true=>exact a u z
    | false=>
      have t:stateAt p h u=stateAt p k u:=by simp only [stateAt,same]
      exact (absorbs p h d tie u z).trans (absorbs p k e tie u (t ▸ z)).symm

def lowFrames : st F → Bool
  | a::b::_=>decide (Low (mark a.first.1) ∧ Low (mark b.first.1))
  | _=>false
def exitB (p:InitIncludePolicy) (h u:List B):Bool:=
  decide (5≤(base p h).length) && lowFrames (base p h) && decide (stateAt p h u=.live)
theorem exitOK (p:InitIncludePolicy) (h u:List B) (ck:exitB p h u=true) (tie:PenTiePolicy) (v:List B):
    emptyAt p tie ((h++u)++v)=false:=by
  have lowFramesOK (s:st F) (test:lowFrames s=true):Lows s:=by
    match s with
    | []|[_]=>contradiction
    | _::_::_=>exact of_decide_eq_true test
  simp only [exitB,Bool.and_eq_true,decide_eq_true_eq] at ck
  have d:DeepLow p h:=⟨ck.1.1,lowFramesOK _ ck.1.2⟩
  exact later p h d tie u ck.2 v
end MixedEntry

end ChanLab.Base.TernaryResidual
