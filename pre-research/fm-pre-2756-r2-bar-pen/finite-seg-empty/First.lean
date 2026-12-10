import Bridge
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Exec Chan.Proofs.SegLand Chan.Proofs.PenBridge
namespace R2.SegEmpty
universe u
variable {P:Type u} [LinearOrder P]
def Admits (ps:List (Pen P)):Prop:=∃k∈sizes ps.length, ∃s,segmentOfPens 0 none (ps.take k)=some s
theorem forgetReason (i:Nat) (r:Option SegTermKind) (ps:List (Pen P)) (s:Segment P)
 (h:segmentOfPens i r ps=some s):∃s',segmentOfPens i none ps=some s':=by
 match ps with
 | []|[_]|[_,_]=>simp [segmentOfPens] at h
 | a::b::c::t=>
   rw [segmentOfPens] at h ⊢;split at h
   · rename_i ok
     rw [dite_eq_left ok];exact ⟨_,rfl⟩
   · contradiction
theorem sizeMem {k n:Nat}: k∈sizes n ↔ 3≤k ∧ k%2=1 ∧ k≤n:=by
 simp only [sizes,List.mem_map,List.mem_range]
 constructor
 · rintro ⟨j,h,rfl⟩;omega
 · rintro ⟨a,b,c⟩;exact ⟨(k-3)/2,by omega,by omega⟩
theorem winnerImplies (ps:List (Pen P)) (w:WorkWin P) (hw:modelWinner 0 0 ps=some w):Admits ps:=by
 obtain ⟨h3,ho,hlen,_,_,seg,_⟩:=modelWinner_base_props ps w hw
 exact ⟨_,sizeMem.mpr ⟨h3,ho,by omega⟩,forgetReason _ _ _ _ seg⟩
theorem openIff (ps:List (Pen P)):openRow 0 0 ps ≠ none ↔ Admits ps:=by
 rw [←not_iff_not]
 simp only [not_not,openRow,List.findSome?_eq_none_iff,List.mem_reverse,Option.map_eq_none_iff]
 unfold Admits
 push Not
 constructor
 · intro h k hk s;rw [h k hk];simp
 · intro h k hk;cases eq:segmentOfPens 0 none (ps.take k) with
   | none=>rfl
   | some s=>exact (h k hk s eq).elim
theorem firstOnly (ps:List (Pen P)) (ch:ps.IsChain penLinks) (geom:∀d,penGeometry d ps):
 segmentTrace .main ps 0≠[] ↔ Admits ps:=by
 have len:=segmentTrace_main_length_eq ps 0 ch geom
 rw [←List.length_pos_iff_ne_nil, len]
 unfold modelRowTrace
 simp only [List.drop_zero]
 cases sz:ps.length with
 | zero=>have hp:=List.length_eq_zero_iff.mp sz;subst ps;simp [modelWalk,Admits,sizes]
 | succ n=>
   rw [modelWalk]
   cases wh:modelWinner 0 0 ps with
   | some w=>simp [winnerImplies ps w wh]
   | none=>rw [←openIff];cases eq:openRow 0 0 ps <;> simp
theorem exactBatch (pol:InitIncludePolicy) (r:PenRule) (tie:PenTiePolicy) (h:List (Bar P)):
 let ps:=parsePens r (klineNormalize pol h) tie
 segmentTrace .main ps 0≠[] ↔ Admits ps:=
 firstOnly _ (parsePens_isChain_links _ _ _) (parsePens_penGeometry _ _ _)
end R2.SegEmpty
