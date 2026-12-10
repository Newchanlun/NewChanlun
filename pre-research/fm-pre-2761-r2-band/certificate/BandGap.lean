import BandFive
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower ChanLab.Tower R2.CanonDeep
namespace R2.BandCert.Gap
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000
def intervals (s : Nat) : List (Nat × Nat) :=
 [(0,1000),(400,1000),(400,600),(500,700),(610,800),(620,625)] ++
 (List.range 23).map (fun i=>(810+3*i,811+3*i)) ++ [(910+s,960+s),(915+s,955+s),(920+s,950+s)]
def items (s : Nat) : List (Seg Nat) :=
 (intervals s).zipIdx.map fun (p,i) =>
   let a:=if i%2=0 then p.1 else p.2
   let b:=if i%2=0 then p.2 else p.1
   if h:a=b then Witness.mkSegNat 0 1 (by decide) else Witness.mkSegNat a b h
abbrev x := items 0
abbrev y := items 1190
#eval (walkRow rule 0 x [] 0, walkRow rule 0 y [] 0, confirmedRow rule 0 x,confirmedRow rule 0 y)
#eval (carryClass prm x [] 0 32,carryClass prm y [] 0 32)
theorem agree : AgreeOn (Band 19) x y := by
 apply ofFinite
 exact ⟨rfl,by decide +kernel,by decide +kernel,by unfold Band; decide +kernel⟩
theorem read : walkRow rule 0 x [] 0=[32] ∧ walkRow rule 0 y [] 0=[4] ∧
 confirmedRow rule 0 x=[32] ∧ confirmedRow rule 0 y=[] := by decide +kernel
theorem alt : x.IsChain (fun a b=>a.dir≠b.dir) ∧ y.IsChain (fun a b=>a.dir≠b.dir) := by decide +kernel
theorem notJoined : ¬(∀ p∈x.zip x.tail,p.1.zigEnd=p.2.zigStart) := by
 intro h;have z:=(zipchain x (fun a b=>a.zigEnd=b.zigStart)).mp h
 exact (by decide +kernel : ¬x.IsChain (fun a b=>a.zigEnd=b.zigStart)) z
#print axioms agree
#print axioms read
end R2.BandCert.Gap
