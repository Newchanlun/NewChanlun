import TwoLift
import ChanLab.Proved.Maximality.Defs
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Proofs.CanonicalTower
open ChanLab.Maximality R2.TwoLift
namespace R2.MaxLift
set_option maxRecDepth 32000
set_option maxHeartbeats 500000
def certified (xs : List (Seg Nat)) (i : Nat) (shape : List (Nat × Nat)) : Option (Finished xs) := do
  let stop := i+9
  let zs ← shape.mapM fun (a,b) => Center.window? xs (i+a) (i+b)
  if hl : i<stop ∧ stop≤xs.length then
    if ha : ∀ z ∈ zs, i ≤ z.start ∧ z.stop ≤ stop ∧ xs.extract z.start z.stop = z.cover then
      if ho : zs.Pairwise (fun x y => x.stop ≤ y.start) then
        if hc : ∀ k ∈ List.range stop, i ≤ k → k+3 ≤ stop → CanSeedCenter xs k = true →
            (zs.any fun z => decide (k<z.stop ∧ z.start<k+3)) = true then
          some ⟨i,stop,hl,zs,ha,ho,hc⟩
        else none
      else none
    else none
  else none
def report {xs : List (Seg Nat)} (b : Finished xs) : (Option TrendKind × Bool × Bool × Bool × Bool) :=
  (classifyTrend b,
   b.centers.all (legalA xs b.stop),
   b.centers.all (legalB xs b.stop),
   b.centers.all (legalBx xs b.stop),
   decide (b.centers = ChanLab.Signal.greedyCenters .maxExt xs b.first b.stop))
def readPolicy (xs : List (Seg Nat)) (i : Nat) (shape : List (Nat×Nat)) :=
  (certified xs i shape).map report
def tag (xs : List (Seg Nat)) (i : Nat) (shape : List (Nat×Nat)) :=
  (readPolicy xs i shape).map fun (k,a,b,bx,c) => ((if k = some TrendKind.uptrend then 1 else if k = some TrendKind.downtrend then 2 else 0),a,b,bx,c)
def old := [(0,3),(5,8)]
def a := [(1,5),(5,9)]
def bx := [(1,4),(6,9)]
def c := [(0,5),(5,9)]
/-- At both depths use the identical ordered list of offsets for the selected policy. -/
def carries (shape : List (Nat×Nat)) (fl : Bool×Bool×Bool×Bool) : Prop :=
 (baseOffsets.map fun i => readPolicy base.items i shape) =
    bottomBlocks.map (fun b => some (classifyTrend b,fl)) ∧
 readPolicy level1.items 0 shape = some (some TrendKind.uptrend,fl)
theorem originalPolicies : carries old (false,false,false,false) := by constructor <;> decide +kernel
theorem rightMaxTwoLevels : carries a (true,true,false,false) := by constructor <;> decide +kernel
theorem forcedBTwoLevels : carries bx (false,true,true,false) := by constructor <;> decide +kernel
theorem greedyCUnclassified :
  (baseOffsets.map fun i => readPolicy base.items i c) =
    List.replicate 9 (some (none,true,true,false,true)) ∧
  readPolicy level1.items 0 c = some (none,true,true,false,true) := by constructor <;> decide +kernel
#print axioms originalPolicies
#print axioms rightMaxTwoLevels
#print axioms forcedBTwoLevels
#print axioms greedyCUnclassified
end R2.MaxLift
