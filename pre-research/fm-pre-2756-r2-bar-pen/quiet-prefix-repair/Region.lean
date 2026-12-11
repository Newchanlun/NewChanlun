import Script
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs T3Local
namespace Corridor
abbrev Record (tie:PenTiePolicy) (bs:Books) (fuel:Nat) (m:Mode) (rev:Word):Prop:=
  ∃w,compile tie bs fuel w=some m ∧ Head w rev
theorem up {tie bs j m} (x:Fr F) (w:Word) (g:Record tie bs j m w):Record tie bs j m (x::w):=by
  obtain ⟨v,c,h⟩:=g;exact ⟨v,c,closedHead v x w h⟩
def row (tie:PenTiePolicy) (bs:Books) (k j:Nat) (m:Mode) (rev:Word):Bool:=
  decide (k<rev.length) && decide (compile tie bs j (rev.reverse.take k)=some m)
theorem rowOK {tie bs k j m rev} (g:row tie bs k j m rev=true):Record tie bs j m rev:=by
  have ⟨len,compiled⟩:=Bool.and_eq_true_iff.mp g
  refine ⟨_,of_decide_eq_true compiled,asHead (List.take_prefix k rev.reverse) ?_⟩
  simp only [List.length_take,List.length_reverse]
  exact lt_of_le_of_lt (Nat.min_le_left ..) (of_decide_eq_true len)
def rows (tie:PenTiePolicy) (bs:Books) (k j:Nat) (m:Mode):st F→Bool
 | a::b::_=>[a,b].all (fun c=>(members c).all (fun x=>row tie bs k j m (x.1::x.2)))
 | _=>false
theorem rowsOK {tie bs k j m s} (g:rows tie bs k j m s=true):TopTwo (Record tie bs j m) s:=by
  match s with
  | []|[_]=>contradiction
  | a::b::t=>
    simp only [rows,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,List.all_eq_true] at g
    exact ⟨fun x hx=>rowOK (g.1 x hx),fun x hx=>rowOK (g.2 x hx)⟩

def code (p:InitIncludePolicy) (h:List B):Mode→Mixed.Q
 | .hot=>.live | .wait=>Mixed.encode (Mixed.startAt p h)
structure Entry (p:InitIncludePolicy) (tie:PenTiePolicy) (h:List B) (j:Nat) (m:Mode):Prop where
  deep:Mixed.DeepLow p h
  budget:j≤(scanLocalFractals (stableBars p h)).length
  mems:TopTwo (Record tie (stableBars p h) j m) (base p h)

theorem readout {p tie h j m} (g:Entry p tie h j m) (u:List B):
    Mixed.nativeAt p tie (h++u)=Mixed.out (u.foldl Mixed.next (code p h m)):=by
  let old:=stableBars p h;let bs:=norm p (h++u)
  obtain ⟨post,eq,sc,bind⟩:=Mixed.cut p h u
  have zz:=Mixed.splitWalk (Record tie old j m) up p (h++u) _ _ sc (bind ▸ g.deep.depth) (bind ▸ g.deep.band) (bind ▸ g.mems)
  cases sg:Mixed.out (Mixed.stateAt p h u) with
  | false=>
    have b:=Mixed.absorbs p h g.deep tie u sg
    have b':Mixed.nativeAt p tie (h++u)=false:=by simpa only [Mixed.nativeAt,bit,segView,List.isEmpty_map] using b
    cases m with
    | hot=>exact b'.trans (Mixed.liveLaw u).symm
    | wait=>exact b'.trans sg.symm
  | true=>
    have no:top∉(Mixed.Extra p h u).map mark:=by
      rw [Mixed.deepSignal p h g.deep] at sg;simpa only [Bool.not_eq_true',decide_eq_false_iff_not] using sg
    obtain ⟨w,ck,x,r,anc⟩:Record tie old j m (R2.Wipe.anchor (stack oldPenRule bs)).reverse:=by
      have topTwo:=zz.2 no
      match z:stack oldPenRule bs with
      | []|[_]=>change TopTwo _ (stack oldPenRule bs) at topTwo;rw [z] at topTwo;contradiction
      | a::b::t=>
        change TopTwo _ (stack oldPenRule bs) at topTwo;rw [z] at topTwo
        simpa only [R2.Wipe.anchor,List.head?_cons,Option.map_some,Option.getD_some,List.reverse_reverse] using topTwo.1 a.first (by simp [members])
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
      change End m old (sat tie bs fuel (R2.Wipe.anchor (stack oldPenRule bs)))
      rw [anc];change bs=old++post at eq;rw [eq];exact simulated ck post fuel bound x r
    have ch:=Chan.Proofs.PenBridge.penPivots_isChain_validPenPair oldPenRule bs tie
    have native:Mixed.nativeAt p tie (h++u)=false ↔ live ((penPivots oldPenRule bs tie).map mark):=trueGate oldPenRule bs tie
    cases m with
    | hot=>
      have geom:=((List.isChain_map _).mpr (ch.imp (fun {_ _} h=>geo h)))
      exact (native.mpr (liveOfBoth _ geom endR)).trans (Mixed.liveLaw u).symm
    | wait=>
      obtain ⟨a,b,c,t,f,front⟩:=endR;rw [front] at ch native
      have nm:∀y∈t,mark y=top→y∈scanLocalFractals old:=by
        intro y ym high
        have on:y∈penPivots oldPenRule bs tie:=by rw [front];simp [ym]
        have ds:=Chan.Proofs.PenSublist.penPivots_subset_scanLocalFractals oldPenRule bs tie on
        change scanLocalFractals bs=_ at sc;rw [sc] at ds
        exact (List.mem_append.mp ds).resolve_right (fun bad=>no (List.mem_map.mpr ⟨y,bad,high⟩))
      have dead:=noGate f post t (by change bs=old++post at eq;simpa only [←eq] using ch) nm
      have yes:Mixed.nativeAt p tie (h++u)=true:=by
        cases q:Mixed.nativeAt p tie (h++u) with
        | true=>rfl
        | false=>exact False.elim (dead (native.mp q))
      exact yes.trans sg.symm

def accept (p:InitIncludePolicy) (tie:PenTiePolicy) (h:List B) (width budget:Nat) (m:Mode):Bool:=
 let bs:=stableBars p h;let s:=base p h
 decide (5≤s.length) && Mixed.lowFrames s && decide (budget≤(scanLocalFractals bs).length) && rows tie bs width budget m s
theorem acceptOK {p tie h k j m} (ok:accept p tie h k j m=true):Entry p tie h j m:=by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨⟨ok.1.1.1,Mixed.lowFramesOK _ ok.1.1.2⟩,ok.1.2,rowsOK ok.2⟩
#print axioms readout
end Corridor
