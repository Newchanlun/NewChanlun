import Chan.Defs.Level.SameLevelSearchLead
import Chan.Defs.Level.Canonical
import Chan.Defs.Level.NoCap
import Chan.Defs.Alt.Zigzag
import Chan.Defs.Signal.Points
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Signal
namespace Audit2320Trend
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000
theorem fromTowerClosing {r : BlockRule} {base : AltSeq Int} {dir : CoarseDirPolicy}
    (t : LevelTower r dir base) (k : Nat) (cert) (d : Decomposition Int)
    (h : Decomposition.ofTowerStage? t k cert = some d) :
    d.closingDir? = t.closingDir? k := by
  unfold Decomposition.ofTowerStage? at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rfl
def path : List Int := [45, 51, 40, 54, 45, 55, 45, 55, 40, 54, 43, 53, 44, 48, 30, 49, 27, 43, 28, 45, 31, 48, 15, 25, 11, 20, 10, 25, 10, 19, 14, 18, 12, 22, 14, 21, 12, 23, 14, 23, 12, 21, 13, 21, 15, 23, 12, 19, 10, 21, 10, 19, 11, 24, 11, 26, 15, 18, 14, 21, 11, 26, 10, 24, 15, 18, 15, 16, 8, 14, 5, 16, 8, 17, 10, 18, 8, 18, 9, 13, 7, 20, 5, 16, 10, 16, 5]
def seg (i : Nat) (a b : Int) : Seg Int :=
  ⟨if a < b then .up else .down, ⟨min a b,max a b, le_trans (min_le_left ..) (le_max_left ..)⟩,
    ⟨i,i,le_rfl⟩, a,b,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
def base : AltSeq Int := ⟨(path.zip path.tail).zipIdx.map (fun ((a,b),i) => seg i a b), by decide⟩
def zig : Zigzag Int := ⟨base, by decide⟩
def rule : BlockRule.{0} := carryNineRule {CarryNineParams.default with timing := .seeded, entry := .requireEntry}
def row : CutChain base.items.length := ⟨[0, 10, 19, 30, 40, 50, 60, 64, 68, 78, 82, 86],by decide,by decide,by decide⟩
def row2 : CutChain base.items.length := ⟨[0,86],by decide,by decide,by decide⟩
def tower : LevelTower rule .firstSegment base := ⟨⟨[row,row2],by decide⟩,by decide,by decide⟩
def xs := (((tower.stages?).get (by decide)).1[1]'(by decide)).1.items
def a := (Center.window? xs 0 3).get (by decide)
def b := (Center.window? xs 4 9).get (by decide)
def f : Finished xs := ⟨0,11,by decide,[a,b],by decide,by decide,by decide⟩
def led : StageLedger rule 1 xs [0,11] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg xs[i.val]
  legal := by decide
  completed := [f]
  aligned := by decide
  centers := [a,b]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 11
  originBounded := by decide
def cert (ys : List (Seg Int)) (ms : List Nat) : Option (StageLedger rule 1 ys ms) :=
  if h : ys = xs then if hm : ms = [0,11] then some (h ▸ hm ▸ led) else none else none
def extracted := Decomposition.ofTowerStage? tower 1 cert
def d := extracted.get (by decide)
def modified (read : Nat → Option Dir) (d : Decomposition Int) (judge : StrengthJudge Int)
    (side : Dir) (cut : Nat) : Bool :=
  let trend := match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend
  decide (cut = d.origin ∧ phaseAt d cut = some .transition) &&
    d.ledger.completed.any fun b => decide (b.stop = cut ∧ classifyTrend b = some trend) &&
      match b.centers.reverse, d.closingDir? (cut-1), d.prices? (cut-1) with
      | z :: prev :: _, some closing, some (_,lastPrice) =>
        decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
          firstExit z side.flip lastPrice &&
          (List.range (z.start - prev.stop)).any fun n =>
            let i := prev.stop+n
            (d.steps[i]?).any fun _ =>
              decide (read i = some closing) && judge d z i (cut-1)
      | _, _, _ => false

theorem flipReachable : extracted.isSome = true ∧ d.steps[3]?.map Seg.dir = some .up ∧
    d.closingDir? 3 = some .down ∧ d.steps[3]?.bind Seg.priceDir? = some .down ∧
    firstPoint d (fun _ _ _ _ => true) .up 11 = false ∧
    modified d.closingDir? d (fun _ _ _ _ => true) .up 11 = true ∧
    modified (fun i => d.steps[i]?.bind Seg.priceDir?) d (fun _ _ _ _ => true) .up 11 = true := by decide
theorem canon : IsCanonical tower = true ∧ ValidDecomp tower = true := by decide +kernel
#print axioms canon
#print axioms flipReachable
end Audit2320Trend
