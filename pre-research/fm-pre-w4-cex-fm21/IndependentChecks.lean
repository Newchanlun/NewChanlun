import Fm21Witnesses
import Fm21Stmts
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open Chan.Proofs.LevelTowerBasics
open ChanTest.LevelTowerWitnesses
namespace FM21Review
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
abbrev sr := sameLevelRule 0 noCapRule
example : (List.range 4).map (fun i => sr.ends 0 reportedBase.items [] i) =
    [[],[(4,0)],[],[]] := by decide +kernel
example (dir : CoarseDirPolicy) :
    ¬ Nonempty (History.LegacyAllStartsDecomp sr dir reportedBase) :=
  History.badTop_no_legacy (i:=1) (by unfold History.BadTop; decide +kernel) dir
example (dir : CoarseDirPolicy) :
    ∃ a : LocalCanonicalDecomp sr dir reportedBase, a.val.cuts = [] ∧
    ∀ b : LocalCanonicalDecomp sr dir reportedBase, a = b := by
  obtain ⟨a,ha,h⟩ := emptyTower_unique (r:=sr) (dir:=dir) (base:=reportedBase) (by decide +kernel)
  exact ⟨a,ha,fun b => localCanonicalDecomp_eq_of_sameCuts (ha.trans (h b).symm)⟩

example : ∀ p : CarryNineParams, ∀ k : Nat, DepthShiftAgreement (carryNineRule p) (carryNineRule p) k :=
  fun _ _ _ _ _ _ _ _ _ => ⟨rfl,rfl⟩
example : ∀ k : Nat, DepthShiftAgreement noCapRule noCapRule k :=
  fun _ _ _ _ _ _ _ _ => ⟨rfl,rfl⟩

def ss (r : BlockRule.{0}) (k : Nat) : BlockRule where
 rank j := r.rank (k+j)
 confirmed j := r.confirmed (k+j)
example (sub : BlockRule.{0}) (d k : Nat) (h : k ≤ d) :
 DepthShiftAgreement (sameLevelRule d sub) (sameLevelRule (d-k) (ss sub k)) k := by
 intro A inst j xs past i e
 by_cases a : j < d-k
 · have b : k+j < d := by omega
   simp [sameLevelRule,ss,a,b]
 · have b : ¬ k+j<d := by omega
   have z : (j == d-k) = (k+j == d) := by
     by_cases z : j = d-k
     · simp [z,show k + (d-k) = d by omega]
     · simp [z,show k+j ≠ d by omega]
   have ze : j = d-k ↔ k+j = d := by omega
   simp [sameLevelRule,a,b,z,ze]
example (sub : BlockRule.{0}) (d k : Nat) (h : d < k) :
 DepthShiftAgreement (sameLevelRule d sub) silentRule k := by
 intro A inst j xs past i e
 simp [silentRule,sameLevelRule,show ¬ k+j < d by omega,show k+j ≠ d by omega]

def prefixItems (n : Nat) := prices ((List.range (n+1)).map (·%2))
def readHigh (n : Nat) := Id.run do
 let st : Stage Nat := ⟨prefixItems n,List.range (n+1)⟩
 let row := (List.range (n/3+1)).map (3*·)
 let some (_,up) := st.ascend .firstSegment row | return false
 return confirmationOmitted.confirmed 1 up.items [] 0 3
example : (List.range 10).map readHigh = List.replicate 9 false ++ [true] ∧
   (List.range 10).all (fun n => !confirmationOmitted.confirmed 0 (prefixItems n) [3,0] 6 9) = true ∧
   IsLocalCanonical confirmationTower = true := by decide +kernel

example : ¬ MinThree singletonRule := by
 intro h
 have e := h 0 soleSegment.items [] 0 1 0 (by decide +kernel)
 omega
example : ¬ InterfaceLaws singletonRule := by
 intro h
 have e := min3_of_laws singletonRule 0 soleSegment.items h (p:=[]) (i:=0) (j:=1) (sc:=0) (by decide +kernel)
 omega
example : !(confirmationOmitted.confirmed 0 alternating9.items [3,0] 6 9) = true ∧
   (confirmationTower.stages?.any fun (ls,_) =>
     ls[1]?.any fun (s,_) => confirmationOmitted.confirmed 1 s.items [] 0 3) = true := by decide +kernel

end FM21Review
