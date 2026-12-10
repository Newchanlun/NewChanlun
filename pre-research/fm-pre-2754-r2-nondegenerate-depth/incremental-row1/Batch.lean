import Lift
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open ChanLab.Tower R2.CanonDeep R2.RowZero Scratch.WF1M9RevLive
namespace R2.RowOne
variable {P:Type} [LinearOrder P]
theorem depthWalk (k:Nat) (xs:List (Seg P)) (p:List Nat) (i:Nat):
 confirmedWalk rule k xs p i=confirmedWalk rule 0 xs p i := by
 conv_lhs => rw [confirmedWalk]
 conv_rhs => rw [confirmedWalk]
 split
 · rename_i j hw
   have h0:winners rule 0 xs p i=[j]:=hw
   have less:xs.length-j<xs.length-i:=by
     obtain ⟨_,hm⟩:=winner_mem rule k xs hw
     obtain ⟨_,_,_⟩:=mem_ends rule k xs hm;omega
   rw [h0]
   change (if rule.confirmed 0 xs p i j then _ else _) = (if rule.confirmed 0 xs p i j then _ else _)
   split
   · rw [depthWalk k xs (i::p) j]
   · rfl
 · rename_i no
   split
   · rename_i j hw;exact (no j hw).elim
   · rfl
termination_by xs.length-i
decreasing_by omega
theorem upperMarks (xs:List (Seg P)):marksOf (scan none xs)=0::confirmedRow rule 1 xs := by
 rw [correct none _ (by intro L h;contradiction)]
 exact congrArg (List.cons 0) (depthWalk 1 xs [] 0).symm
def rowRead (s:Duo P) : Option (List Nat) :=
 if s.high.startsRev.isEmpty then none else some s.topRev.reverse
def optionRow (raw loc:List Nat):Option (List Nat) :=
 if loc.length≤1 then none else some (proj raw loc)
theorem optionEq {s:Duo P} (raw loc:List Nat) (hl:marksOf s.high=loc)
 (hp:s.topRev.reverse=proj raw loc):rowRead s=optionRow raw loc := by
 rw [←hl] at *
 unfold rowRead optionRow
 rw [hp];simp only [marksOf,List.length_reverse,List.length_cons]
 cases s.high.startsRev <;> simp
theorem enough {xs:List (Seg P)} {j:Nat} {js:List Nat}
 (hr:confirmedRow rule 0 xs=j::js) : 2≤xs.length := by
 rcases confirmedWalk_cases rule 0 xs [] 0 with hn|⟨b,hw,_,_⟩
 · change confirmedWalk rule 0 xs [] 0=_ at hr;rw [hn] at hr;contradiction
 · obtain ⟨sc,hm⟩:=winner_mem rule 0 xs hw
   obtain ⟨_,hl,hg⟩:=mem_ends rule 0 xs hm
   have:=min3_of_laws rule 0 xs (carryNine_interfaceLaws prm) hg;omega
theorem rowOn {s:Stage P} {n:Nat} (g:Good n s) (fuel:Nat):
 (confirmedCutsGo rule .firstSegment 1 s (fuel+1))[0]?=
 optionRow s.raw (0::confirmedRow rule 1 s.items) := by
 cases e:confirmedRow rule 1 s.items with
 | nil=>simp [confirmedCutsGo,e,optionRow]
 | cons j js=>
   have geo:=confirmedWalk_geometry rule 1 s.items [] 0 (Nat.zero_le _)
   change (0::confirmedRow rule 1 s.items).IsChain _ ∧ _ at geo
   change _ ∧ ∀n∈0::confirmedRow rule 1 s.items,_ at geo
   rw [e] at geo
   obtain ⟨_,_,asc,_,_⟩:=ascend_chain .firstSegment g geo.1 geo.2
   simp only [confirmedCutsGo,e,asc,List.getElem?_cons_zero];rfl
theorem layer (z:Zigzag P) :
 rowRead (runSeg z.val.items)=(confirmedCuts rule .firstSegment z.val)[1]? := by
 let s:=runSeg z.val.items
 obtain ⟨lo,bs,hbs,sz,hi,raw⟩:=specRun z.val.items
 have lm:marksOf s.low=0::confirmedRow rule 0 z.val.items:=by
   change marksOf (runSeg z.val.items).low=_
   rw [lo];exact correct _ _ (by intro L h p i j hc;cases h;exact bounded (zz:=z) hc)
 have um:marksOf s.high=0::confirmedRow rule 1 bs:=by change marksOf (runSeg _).high=_;rw [hi];exact upperMarks bs
 change blocks _ (marksOf s.low)=some bs at hbs
 change s.topRev.reverse=proj (marksOf s.low) (marksOf s.high) at raw
 rw [lm,um] at raw
 change rowRead s=_
 rw [optionEq _ _ um raw]
 rw [lm] at hbs
 have bo:(Stage.bottom z.val).items=z.val.items:=rfl
 cases he:confirmedRow rule 0 z.val.items with
 | nil=>
   rw [he] at hbs
   have eb:bs=[]:= (Option.some.inj (show some []=some bs from hbs)).symm
   have em:confirmedRow rule 1 ([]:List (Seg P))=[]:=by
     have v:=confirmedWalk_geometry rule 1 ([]:List (Seg P)) [] 0 (Nat.zero_le _)
     cases hr:confirmedRow rule 1 ([]:List (Seg P)) with
     | nil=>rfl
     | cons j t=>
       change (0::confirmedRow rule 1 _).IsChain _ ∧ ∀x∈0::confirmedRow rule 1 _,_ at v
       rw [hr] at v
       have h:=v.2 j (by simp);have h':=(List.isChain_cons_cons.mp v.1).1;simp at h;omega
   rw [eb,em];unfold confirmedCuts
   cases z.val.items.length <;> simp [confirmedCutsGo,optionRow,bo,he]
 | cons j js=>
   have geo:=confirmedWalk_geometry rule 0 z.val.items [] 0 (Nat.zero_le _)
   change (0::confirmedRow rule 0 _).IsChain _ ∧ ∀x∈0::confirmedRow rule 0 _,_ at geo
   rw [he] at geo hbs
   obtain ⟨bs',bk,asc,good,_⟩:=ascend_chain .firstSegment (good_bottom z.val) geo.1 geo.2
   have same:bs'=bs:=Option.some.inj (bk.symm.trans hbs)
   subst bs'
   have idmap:=bottom_map_raw z.val geo.2
   rw [idmap] at asc good
   have e:z.val.items.length=(z.val.items.length-2)+2:=by have:=enough he;omega
   unfold confirmedCuts
   conv_rhs => arg 1;arg 5;rw [e]
   simp only [confirmedCutsGo,bo,he,idmap,asc,List.getElem?_cons_succ]
   exact (rowOn good _).symm
#print axioms layer
end R2.RowOne
