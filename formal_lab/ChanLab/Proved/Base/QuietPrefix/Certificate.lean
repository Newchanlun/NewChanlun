module

public import ChanLab.Proved.Base.QuietPrefix.Repair

/-! 在真实成员的每条前驱路上检验同一种证书；成功返回才由五态接手。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual.QuietPrefix
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Proofs.KlineBasics
open ScanCore Fold Guard Drop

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
theorem termOK {tie bs w m} (z:terminal tie bs w=some m) (post:Books) (n:Nat) (x:Fr F) (t:Word):
    End m bs (sat tie (bs++post) n (w++x::t)):=by
  have embAppend (a t:Word):Emb a (a++t):=by
    induction a with
    | nil=>exact .nil _
    | cons x r ih=>exact .keep (drefl x) ih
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

abbrev Record (tie:PenTiePolicy) (bs:Books) (fuel:Nat) (m:Mode) (rev:Word):Prop:=
  ∃w,compile tie bs fuel w=some m ∧ Head w rev
theorem up {tie bs j m} (x:Fr F) (w:Word) (g:Record tie bs j m w):Record tie bs j m (x::w):=by
  obtain ⟨v,c,h⟩:=g;exact ⟨v,c,closedHead v x w h⟩
def row (tie:PenTiePolicy) (bs:Books) (k j:Nat) (m:Mode) (rev:Word):Bool:=
  decide (k<rev.length) && decide (compile tie bs j (rev.reverse.take k)=some m)
def testMembers (tie:PenTiePolicy) (bs:Books) (k j:Nat) (m:Mode):st F→Bool
 | a::b::_=>[a,b].all (fun c=>(members c).all (fun x=>row tie bs k j m (x.1::x.2)))
 | _=>false
def code (p:InitIncludePolicy) (h:List B):Mode→MixedEntry.Q
 | .hot=>.live | .wait=>MixedEntry.encode (MixedEntry.startAt p h)
structure Entry (p:InitIncludePolicy) (tie:PenTiePolicy) (h:List B) (j:Nat) (m:Mode):Prop where
  deep:MixedEntry.DeepLow p h
  budget:j≤(scanLocalFractals (stableBars p h)).length
  mems:TopTwo (Record tie (stableBars p h) j m) (base p h)

theorem readout {p tie h j m} (g:Entry p tie h j m) (u:List B):
    emptyAt p tie (h++u)=MixedEntry.out (u.foldl MixedEntry.next (code p h m)):=by
  let old:=stableBars p h;let bs:=norm p (h++u)
  obtain ⟨post,eq,sc,bind⟩:=MixedEntry.cut p h u
  have zz:=MixedEntry.splitWalk (Record tie old j m) up p (h++u) _ _ sc (bind ▸ g.deep.depth) (bind ▸ g.deep.band) (bind ▸ g.mems)
  cases sg:MixedEntry.out (MixedEntry.stateAt p h u) with
  | false=>
    have b:=MixedEntry.absorbs p h g.deep tie u sg
    cases m with
    | hot=>exact b.trans (MixedEntry.liveLaw u).symm
    | wait=>exact b.trans sg.symm
  | true=>
    have no:top∉(MixedEntry.Extra p h u).map mark:=by
      rw [MixedEntry.deepSignal p h g.deep] at sg;simpa only [Bool.not_eq_true',decide_eq_false_iff_not] using sg
    obtain ⟨w,ck,x,r,anc⟩:Record tie old j m (Anchor.anchor (stack oldPenRule bs)).reverse:=by
      have topTwo:=zz.2 no
      match z:stack oldPenRule bs with
      | []|[_]=>change TopTwo _ (stack oldPenRule bs) at topTwo;rw [z] at topTwo;contradiction
      | a::b::t=>
        change TopTwo _ (stack oldPenRule bs) at topTwo;rw [z] at topTwo
        simpa only [Anchor.anchor,List.head?_cons,Option.map_some,Option.getD_some,List.reverse_reverse] using topTwo.1 a.first (by simp [members])
    simp only [List.reverse_reverse] at anc
    let fuel:=2*(scanLocalFractals bs).length^2+1
    have bound:j≤fuel:=by
      have le:(scanLocalFractals old).length≤(scanLocalFractals bs).length:=by
        change scanLocalFractals bs=scanLocalFractals old++_ at sc;rw [sc,List.length_append];omega
      have z:=g.budget;change j≤(scanLocalFractals old).length at z;unfold fuel
      generalize (scanLocalFractals bs).length=n at *
      cases n with
      | zero=>omega
      | succ n=>simp only [pow_two,Nat.mul_succ] at *;omega
    have endR:End m old (penPivots oldPenRule bs tie):=by
      change End m old (sat tie bs fuel (Anchor.anchor (stack oldPenRule bs)))
      rw [anc];change bs=old++post at eq;rw [eq];exact simulated ck post fuel bound x r
    have ch:=Chan.Proofs.PenBridge.penPivots_isChain_validPenPair oldPenRule bs tie
    have gate:emptyAt p tie (h++u)=false ↔ live ((penPivots oldPenRule bs tie).map mark):=trueGate oldPenRule bs tie
    cases m with
    | hot=>
      have geom:=((List.isChain_map _).mpr (ch.imp (fun {_ _} h=>geo h)))
      exact (gate.mpr (liveOfBoth _ geom endR)).trans (MixedEntry.liveLaw u).symm
    | wait=>
      obtain ⟨a,b,c,t,f,front⟩:=endR;rw [front] at ch gate
      have nm:∀y∈t,mark y=top→y∈scanLocalFractals old:=by
        intro y ym high
        have on:y∈penPivots oldPenRule bs tie:=by rw [front];simp [ym]
        have ds:=Chan.Proofs.PenSublist.penPivots_subset_scanLocalFractals oldPenRule bs tie on
        change scanLocalFractals bs=_ at sc;rw [sc] at ds
        exact (List.mem_append.mp ds).resolve_right (fun bad=>no (List.mem_map.mpr ⟨y,bad,high⟩))
      have dead:=noGate f post t (by change bs=old++post at eq;simpa only [←eq] using ch) nm
      have yes:emptyAt p tie (h++u)=true:=by
        cases q:emptyAt p tie (h++u) with
        | true=>rfl
        | false=>exact False.elim (dead (gate.mp q))
      exact yes.trans sg.symm

def accept (p:InitIncludePolicy) (tie:PenTiePolicy) (h:List B) (width budget:Nat) (m:Mode):Bool:=
 let bs:=stableBars p h;let s:=base p h
 decide (5≤s.length) && MixedEntry.lowFrames s && decide (budget≤(scanLocalFractals bs).length) && testMembers tie bs width budget m s
theorem acceptOK {p tie h k j m} (ok:accept p tie h k j m=true):Entry p tie h j m:=by
  have membersCert {tie bs k j m s} (g:testMembers tie bs k j m s=true):TopTwo (Record tie bs j m) s:=by
    have rowOK {tie bs k j m rev} (g:row tie bs k j m rev=true):Record tie bs j m rev:=by
      have ⟨len,compiled⟩:=Bool.and_eq_true_iff.mp g
      refine ⟨_,of_decide_eq_true compiled,asHead (List.take_prefix k rev.reverse) ?_⟩
      simp only [List.length_take,List.length_reverse]
      exact lt_of_le_of_lt (Nat.min_le_left ..) (of_decide_eq_true len)
    match s with
    | []|[_]=>contradiction
    | a::b::t=>
      simp only [testMembers,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,List.all_eq_true] at g
      exact ⟨fun x hx=>rowOK (g.1 x hx),fun x hx=>rowOK (g.2 x hx)⟩
  have lowFramesOK (s:st F) (test:MixedEntry.lowFrames s=true):MixedEntry.Lows s:=by
    match s with
    | []|[_]=>contradiction
    | _::_::_=>exact of_decide_eq_true test
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨⟨ok.1.1.1,lowFramesOK _ ok.1.1.2⟩,ok.1.2,membersCert ok.2⟩

def transfer (p:InitIncludePolicy) (tie:PenTiePolicy) (h:List B) (width budget:Nat):Option MixedEntry.Q:=
 if accept p tie h width budget .hot then some .live
 else if accept p tie h width budget .wait then some (MixedEntry.encode (MixedEntry.startAt p h)) else none
theorem transferOK {p tie h k j q} (ok:transfer p tie h k j=some q) (u:List B):
    emptyAt p tie (h++u)=MixedEntry.out (u.foldl MixedEntry.next q):=by
  unfold transfer at ok
  split at ok
  · rename_i yes;cases ok;exact readout (acceptOK yes) u
  · split at ok
    · rename_i yes;cases ok;exact readout (acceptOK yes) u
    · contradiction

end ChanLab.Base.TernaryResidual.QuietPrefix
