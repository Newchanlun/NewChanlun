import Vertices
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order ChanLab.Tower R2.CanonDeep R2.BandCert
namespace R2.Vertices.Case
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
abbrev V := Fin 82
def stock (i:V):Nat := 1000+121*(i.val%2)+6*i.val
def option (i:V):Nat := 905+121*(i.val%2)+i.val
/-- 到期 81，执行价 500，路径在实值区；每时点每单位剩余时间价值为 5。 -/
theorem meanPrice : ∀i:V, option i=stock i-500+5*(81-i.val) ∧
 stock i-500≤option i ∧ option i≤stock i := by decide +kernel
theorem v20 : VAgree 20 stock option := by unfold VAgree near;decide +kernel
private theorem alternateIndex : ∀j:Fin 80,
 (stock ⟨j.val,by omega⟩<stock ⟨j.val+1,by omega⟩) ↔
 ¬(stock ⟨j.val+1,by omega⟩<stock ⟨j.val+2,by omega⟩):=by decide +kernel
theorem strictAlt : RawStrict stock ∧ RawAlt stock := by
 constructor
 · unfold RawStrict;decide +kernel
 · intro i hi
   exact alternateIndex ⟨i,by omega⟩
theorem farFlip : stock 1<stock 22 ∧ option 22<option 1 := by decide +kernel
def fineCuts : List Nat := [9,18,27,36,45,54,63,72,81]
def bottom (p : V→Nat) : Stage Nat:= ⟨rowSegs p,List.range ((rowSegs p).length+1)⟩
def coarse (p : V→Nat) := (bottom p).ascend .firstSegment (0::fineCuts)
def upper (p : V→Nat) := (coarse p).map fun (_,up)=>
  (walkRow rule 1 up.items [] 0,confirmedRow rule 1 up.items,
    (confirmedRow rule 1 up.items).map (fun i=>up.raw[i]?.getD 0))
theorem coarseRows : upper stock=some ([8],[8],[72]) ∧ upper option=some ([9],[9],[81]) := by decide +kernel
theorem raw0 : walkRow rule 0 (rowSegs stock) [] 0=fineCuts ∧ confirmedRow rule 0 (rowSegs stock)=fineCuts := by
 decide +kernel
theorem pricedRows : walkRow rule 0 (rowSegs option) [] 0=fineCuts ∧ confirmedRow rule 0 (rowSegs option)=fineCuts := by
 have hr:=(vertexRows v20 strictAlt.2).2
 exact ⟨(hr.1 0 [] 0).symm.trans raw0.1,(hr.2 0).symm.trans raw0.2⟩
def remoteEnds (p:V→Nat) := (coarse p).bind fun (_,up)=> do
 let early ← up.items[0]?
 let late ← up.items[4]?
 pure (early.range.hi,late.range.lo)
theorem lostCoarseComparison :
 remoteEnds stock=some (1175,1216) ∧ remoteEnds option=some (1035,941) := by decide +kernel
#print axioms lostCoarseComparison
#print axioms v20
#print axioms raw0
#print axioms pricedRows
#print axioms coarseRows
end R2.Vertices.Case
