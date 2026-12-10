import First
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Proofs.PenBridge
namespace R2.SegEmpty
universe u
variable {P:Type u} [LinearOrder P]
def linked {a b:Pen P}:Prop:=a.dir≠b.dir ∧ a.stop.pivot=b.start.pivot
theorem makeSeg (q:List (Pen P)):
 (∃s,segmentOfPens 0 none q=some s) ↔
 match q with
 | a::b::c::t=>overlapsList a.range [b.range,c.range] ∧ t.length%2=0 ∧ q.IsChain (fun x y=>x.dir≠y.dir ∧ x.stop.pivot=y.start.pivot) ∧
      advances a.dir a.start.pivot.extreme ((c::t).getLast (by simp)).stop.pivot.extreme=true
 | _=>False:=by
 match q with
 | []|[_]|[_,_]=>simp [segmentOfPens]
 | a::b::c::t=>
   rw [segmentOfPens];split
   · rename_i ok;exact ⟨fun _=>ok,fun _=>⟨_,rfl⟩⟩
   · rename_i bad;exact ⟨fun ⟨_,h⟩=>by contradiction,fun h=>(bad h).elim⟩
def later (d:Dir) (x:P) (c:Pen P) (t:List (Pen P)):Prop:=
 ∃ j z,(c::t)[2*j]?=some z ∧ advances d x z.stop.pivot.extreme=true
theorem takeLast (c:Pen P) (t:List (Pen P)) {k:Nat} (hk:k≤t.length):
 (c::t.take k).getLast (by simp)=(c::t)[k]'(by simp;omega):=by
 have h:(c::t.take k)=(c::t).take (k+1):=rfl
 apply Option.some.inj
 rw [←List.getLast?_eq_some_getLast,h]
 rw [List.getLast?_take];simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,List.getElem?_eq_getElem (by simp;omega : k<(c::t).length)];rfl
theorem gateIff (a b c:Pen P) (t:List (Pen P))
 (ch:(a::b::c::t).IsChain (fun x y=>x.dir≠y.dir ∧ x.stop.pivot=y.start.pivot)):
 Admits (a::b::c::t) ↔ overlapsList a.range [b.range,c.range] ∧ later a.dir a.start.pivot.extreme c t:=by
 constructor
 · rintro ⟨k,hk,s,hs⟩
   obtain ⟨h3,odd,le⟩:=sizeMem.mp hk
   let j:=(k-3)/2
   have haveK:k=2*j+3:=by dsimp [j];omega
   have bound:2*j≤t.length:=by simp at le;omega
   have eq:(a::b::c::t).take k=a::b::c::t.take (2*j):=by rw [haveK];rfl
   have ok:=(makeSeg _).mp ⟨s,hs⟩
   rw [eq] at ok
   have f:=ok.2.2.2
   rw [takeLast c t bound] at f
   exact ⟨ok.1,j,_,List.getElem?_eq_getElem (by simp;omega),f⟩
 · rintro ⟨o,j,z,hz,adv⟩
   have bound:2*j≤t.length:=by have h:=(List.getElem?_eq_some_iff.mp hz).1;simp at h;omega
   let k:=2*j+3
   have eq:(a::b::c::t).take k=a::b::c::t.take (2*j):=rfl
   refine ⟨k,sizeMem.mpr ⟨by dsimp [k];omega,by dsimp [k];omega,by dsimp [k];simp;omega⟩,(makeSeg _).mpr ?_⟩
   have pref: (a::b::c::t).take k <+: (a::b::c::t):=List.take_prefix _ _
   rw [eq] at pref ⊢
   refine ⟨o,by rw [List.length_take_of_le bound];omega,?_,?_⟩
   · exact ch.prefix pref
   · rw [takeLast c t bound];convert adv using 1
     have hz':(c::t)[2*j]'(by simp;omega)=z:=(List.getElem?_eq_some_iff.mp hz).2
     rw [hz']
end R2.SegEmpty
