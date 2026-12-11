import Detector
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs T3Local
namespace Mixed
def Wide (a b:Fr F) (w:Path):Prop:=Prefix a b w ∧ 4≤w.length
theorem wideUp (a b x:Fr F) (w:Path) (p:Wide a b w):Wide a b (x::w):=⟨prefixUp _ _ _ _ p.1,by have:=p.2;simp only [List.length_cons];omega⟩
theorem firstLive {bs:List (K F)} {a b:Fr F} {xs:Path} (str:mark a=bottom)
    (front:Front a b xs) (len:4≤xs.length) (g:xs.IsChain (ValidPenPair oldPenRule bs)):live (xs.map mark):=by
  obtain ⟨c,t,rfl⟩:=front
  cases t with
  | nil=>simp at len
  | cons d r=>
    have ab:=geo (List.isChain_cons_cons.mp g).1;have bc:=geo (List.isChain_cons_cons.mp g.tail).1
    have cd:=geo (List.isChain_cons_cons.mp g.tail.tail).1
    have ne₁:=ab.1;have ne₂:=bc.1;have ne₃:=cd.1
    have kd:d.kind=.top:=by
      have kc:=congrArg Prod.fst str
      change a.kind=.bottom at kc
      change a.kind≠b.kind at ne₁;change b.kind≠c.kind at ne₂;change c.kind≠d.kind at ne₃
      cases i:b.kind <;> cases j:c.kind <;> cases k:d.kind <;> simp_all
    have z:0<d.extreme:=by simpa [zone,mark,kd] using (zones cd).2
    exact ⟨mark d,by simp,by rw [str];simpa [mark,kd,hit,bottom,dir,advances] using z⟩
structure Core (p:InitIncludePolicy) (h:List B) (a b:Fr F):Prop where
  pin:Pin (stableBars p h) a b
  deep:5≤(base p h).length
  low:Lows (base p h)
  paths:TopTwo (Wide a b) (base p h)
theorem common {p h a b} (c:Core p h a b) (f:mark a=weak)
    (e:∀x∈scanLocalFractals (stableBars p h),mark x=top→x.first<b.first+8):Waiting p h a b:=by
  refine ⟨c.pin,f,e,c.deep,c.low,?_⟩;have z:=c.paths
  generalize base p h=s at z ⊢
  match s with
  | []|[_]=>contradiction
  | d::g::t=>exact ⟨fun x m=>(z.1 x m).1,fun x m=>(z.2 x m).1⟩
theorem permanentAt (p:InitIncludePolicy) (h:List B) (a b:Fr F) (pin:Pin (stableBars p h) a b)
    (deep:5≤(base p h).length) (paths:TopTwo (Wide a b) (base p h)) (str:mark a=bottom) (u:List B):
    bit p .preferEarlier (h++u)=false := by
  let old:=stableBars p h;let bs:=norm p (h++u)
  obtain ⟨r,eq,sc,bnd⟩:=cut p h u
  rcases carry (Wide a b) (wideUp a b) p (h++u) (scanLocalFractals old) (Extra p h u) sc
    ⟨bnd ▸ deep,bnd ▸ paths⟩ with lock|good
  · exact lockedRead _ _ _ lock
  · have route:Front a b (R2.Wipe.anchor (stack oldPenRule bs)) ∧ 4≤(R2.Wipe.anchor (stack oldPenRule bs)).length:=by
      generalize stE:stack oldPenRule bs=s at *
      match s with
      | []|[_]=>contradiction
      | d::e::t=>
        have pair:=good.1 d.first (by simp [members])
        exact ⟨pair.1,by simpa only [R2.Wipe.anchor,List.head?_cons,Option.map_some,Option.getD_some,List.length_reverse] using pair.2⟩
    have finalFront:Front a b (penPivots oldPenRule bs .preferEarlier):=by
      change Front a b (penPivots.saturatePivots .preferEarlier (rawEdge oldPenRule bs) (scanLocalFractals bs) _ (R2.Wipe.anchor (stack oldPenRule bs)))
      change bs=old++r at eq;rw [eq] at route ⊢;exact saturatedFront pin _ _ _ route.1
    have em:Emb (R2.Wipe.anchor (stack oldPenRule bs)) (penPivots oldPenRule bs .preferEarlier):=satEmbed _ _ _ _ _
    have yes:=firstLive str finalFront (route.2.trans (embedSize em)) (Chan.Proofs.PenBridge.penPivots_isChain_validPenPair oldPenRule bs .preferEarlier)
    simpa only [bit,segView,List.isEmpty_map] using (trueGate oldPenRule bs .preferEarlier).mpr yes

theorem permanent (p:InitIncludePolicy) (h:List B) (a b:Fr F) (c:Core p h a b) (str:mark a=bottom) (u:List B):
    bit p .preferEarlier (h++u)=false := permanentAt p h a b c.pin c.deep c.paths str u

def pinB (old:List (K F)) (a b:Fr F):Bool:=
  let ds:=scanLocalFractals old;let e:=rawEdge oldPenRule old
  decide (a∈ds ∧ b∈ds ∧ mark b=top ∧ beforeChoice e ds none a b=none ∧ preferChoice .preferEarlier e ds none a b=none ∧ midChoice e ds a b=none) &&
  ds.all (fun x=> !(penPivots.preferPivot .preferEarlier x b && e a x))
theorem pinOK {old a b} (z:pinB old a b=true):Pin old a b:=by
  simp only [pinB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at z
  obtain ⟨⟨m,n,q,v,w,j⟩,r⟩:=z
  exact ⟨m,n,q,v,w,j,fun x mx bad=>by have :=r x mx;rw [bad.1,bad.2] at this;contradiction⟩
def wideB (a b:Fr F) (w:Path):Bool:=match w.reverse with
  | i::j::_::_::_=>decide (i=a ∧ j=b)
  | _=>false
theorem wideOK {a b w} (yes:wideB a b w=true):Wide a b w:=by
  generalize eq:w.reverse=v at yes
  have len:=List.length_reverse (as:=w)
  rw [eq] at len
  match v with
  | []|[_]|[_,_]|[_,_,_]=>simp [wideB,eq] at yes
  | i::j::k::l::t=>
    have ⟨xi,xj⟩:i=a ∧ j=b:=by simpa only [wideB,eq,decide_eq_true_eq] using yes
    exact ⟨⟨k,l::t,by simpa only [xi,xj] using eq⟩,by simp only [List.length_cons] at len;omega⟩
def coreB (p:InitIncludePolicy) (h:List B) (a b:Fr F):Bool:=
  let old:=stableBars p h;let s:=base p h
  pinB old a b && decide (5≤s.length) && match s with
    | i::j::_=>decide (Low (mark i.first.1) ∧ Low (mark j.first.1)) &&
      [i,j].all (fun f=>(members f).all (fun m=>wideB a b (m.1::m.2)))
    | _=>false
theorem coreOK {p h a b} (yes:coreB p h a b=true):Core p h a b:=by
  simp only [coreB,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨⟨pin,height⟩,rest⟩:=yes
  refine ⟨pinOK pin,height,?_,?_⟩
  all_goals
    generalize base p h=s at rest ⊢
    cases s with
    | nil=>contradiction
    | cons i ls=>cases ls with
      | nil=>contradiction
      | cons j t=>
        simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_cons,List.all_nil,Bool.and_true,List.all_eq_true] at rest
        first | exact rest.1 | exact ⟨fun m hm=>wideOK ((rest.2.1 _ hm)),fun m hm=>wideOK ((rest.2.2 _ hm))⟩
def earlyB (old:List (K F)) (b:Fr F) := (scanLocalFractals old).all
  (fun x=>decide (mark x=top → x.first<b.first+8))
theorem earlyOK {old b} (ok:earlyB old b=true):
    ∀x∈scanLocalFractals old,mark x=top → x.first<b.first+8:=by simpa only [earlyB,List.all_eq_true,decide_eq_true_eq] using ok
#print axioms permanent
end Mixed
