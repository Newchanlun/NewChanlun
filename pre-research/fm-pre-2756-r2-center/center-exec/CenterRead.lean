import CenterSource
namespace Chan.Exec
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order
universe u
variable {P:Type u} [LinearOrder P]
theorem absorbFields (a:CenterAcc P) (s:Seg P): (a.absorb s).start=a.start ∧ (a.absorb s).core=a.core ∧ (a.absorb s).dir=a.dir ∧ (a.absorb s).len=a.len+1:=by
 unfold CenterAcc.absorb;split <;> exact ⟨rfl,rfl,rfl,rfl⟩
theorem accFields (a:CenterAcc P) (ls:List (Seg P)):
 let b:=ls.foldl CenterAcc.absorb a
 b.start=a.start ∧ b.core=a.core ∧ b.dir=a.dir ∧ b.len=a.len+ls.length:=by
 induction ls generalizing a with
 | nil=>simp
 | cons s t ih=>
   dsimp only [List.foldl_cons,List.length_cons]
   obtain ⟨hs,hc,hd,hl⟩:=ih (a.absorb s)
   obtain ⟨s1,s2,s3,s4⟩:=absorbFields a s
   exact ⟨hs.trans s1,hc.trans s2,hd.trans s3,by rw [hl,s4];omega⟩
theorem ofFields (z:Center P):
 (CenterAcc.ofCenter z).start=z.start ∧ (CenterAcc.ofCenter z).core=z.core ∧ (CenterAcc.ofCenter z).stop=z.stop:=by
 unfold CenterAcc.ofCenter
 obtain ⟨hs,hc,_,hl⟩:=accFields (⟨z.start,z.a.dir,z.core,z.core,0,le_refl _,le_refl _⟩:CenterAcc P) z.cover
 exact ⟨hs,hc,by unfold CenterAcc.stop Center.stop;rw [hs,hl];simp⟩
theorem slotEq (z:Center P) (d:Dir) (xs:List (Seg P)) (k:Nat):
 z.thirdShapeAt d xs k = (decide (xs.extract z.start z.stop=z.cover) && (CenterAcc.ofCenter z).shapeAt d xs k):=by
 rw [thirdShapeAt,CenterAcc.shapeAt];rw [(ofFields z).2.2,(ofFields z).2.1];rfl
theorem execThirdAt_eq (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) :
    execThirdAt z d xs k = z.thirdAt d xs k := by
 simp only [execThirdAt,execThirdAtGate,CenterAcc.thirdAtGate,thirdAt,firstShapeIndex?,List.find?_cons,List.find?_nil,slotEq,
   (ofFields z).1,(ofFields z).2.2]
 generalize decide (xs.extract z.start z.stop=z.cover)=c
 generalize decide (z.start+3≤k)=g
 generalize (CenterAcc.ofCenter z).shapeAt d xs (z.stop-1)=early
 generalize (CenterAcc.ofCenter z).shapeAt d xs z.stop=late
 cases c <;> cases g <;> cases early <;> cases late <;> simp [eq_comm]
#print axioms execZZone_eq
#print axioms execThirdAt_eq
end Chan.Exec
