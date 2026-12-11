import Inputs
import Recovery
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Signal ChanLab.Tower
namespace R2.Whole.Cases
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000
def matrix (xs : List (Seg Nat)) :=
  let m:=marks nine 0 xs
  (List.range m.length).flatMap fun i=>((List.range m.length).filter (i<·)).map fun j=>
    (bookOracle xs m none i j).isSome
def last (xs : List (Seg Nat)) :=
  let ms:=marks nine 0 xs
  let E:=fun a b=>(bookOracle xs ms none a b).isSome
  ms[latest E (ms.length-1)]?
theorem p16 : data (family 16)=⟨[0,9,17,26],some ([0,26],[1]),none,none⟩ ∧
  matrix (family 16)=[true,true,true,true,true,true] := by decide +kernel
theorem p17 : data (family 17)=⟨[0,9,17,26],none,none,none⟩ ∧
  matrix (family 17)=[true,false,false,false,false,true] ∧ last (family 17)=some 9 := by decide +kernel
theorem no_rebooked_path : ¬∃ ps,Route (fun a b=>(bookOracle (family 17) (marks nine 0 (family 17)) none a b).isSome) 3 0 ps := by
  rw [←solve_iff];decide +kernel
theorem doubled : data (dd.take 11)=⟨[0,11],some ([0,11],[2]),none,none⟩ ∧
   data dd=⟨[0,11,21],some ([0,21],[2]),none,none⟩ ∧
   obs dd .stored=some ([0,21],[2]) := by decide +kernel
theorem gate : data twelve=⟨[0],some ([0],[]),some ([0],[]),some ([0],[])⟩ ∧
    walkRow nine 0 twelve [] 0=[4,11] := by decide +kernel
#print axioms p17
#print axioms no_rebooked_path
#print axioms doubled
#print axioms gate
end R2.Whole.Cases
