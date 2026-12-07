import Chan.Defs.Level.SameLevelSearchLead
import Chan.Defs.Level.Canonical
import Chan.Defs.Level.NoCap
import Chan.Defs.Alt.Zigzag
import Chan.Defs.Signal.Points
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Signal
namespace Audit2320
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
def path : List Int := [10,20,10,20,10,20,10,12,5,8,4]
def seg (i : Nat) (a b : Int) : Seg Int :=
  ⟨if a < b then .up else .down, ⟨min a b,max a b, le_trans (min_le_left ..) (le_max_left ..)⟩,
    ⟨i,i,le_rfl⟩, a,b,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
def base : AltSeq Int := ⟨(path.zip path.tail).zipIdx.map (fun ((a,b),i) => seg i a b), by decide⟩
def zig : Zigzag Int := ⟨base, by decide⟩
def rule : BlockRule.{0} := sameLevelSearchLeadRule 0 noCapRule
def row : CutChain base.items.length := ⟨[0,3,6,10],by decide,by decide,by decide⟩
def tower : LevelTower rule .firstSegment base :=
  ⟨⟨[row],by decide⟩, by decide, by decide⟩
example : IsCanonical tower = true ∧ ValidDecomp tower = true := by decide
def xs := ((tower.stages?).get (by decide)).2.items
def z := (Center.window? xs 0 3).get (by decide)
def led : StageLedger rule 1 xs [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg xs[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [z]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def cert (ys : List (Seg Int)) (ms : List Nat) : Option (StageLedger rule 1 ys ms) :=
  if h : ys = xs then if hm : ms = [0] then some (h ▸ hm ▸ led) else none else none
def extracted := Decomposition.ofTowerStage? tower 1 cert
def d := extracted.get (by decide)
def withDir (read : Nat → Option Dir) (d : Decomposition Int) (side : Dir) (cut : Nat) : Bool :=
  decide (0 < cut ∧ phaseAt d cut = some .oscillation) &&
    match d.recent d.origin cut, d.steps[cut-1]?, d.prices? (cut-1) with
    | some c, some a, some (_, p) =>
      decide (read (cut-1) = some side.flip ∧ c.extendsWith a) && !ahead side p (edge side.flip c.core)
    | _, _, _ => false
theorem reachableOscillation :
    extracted.isSome = true ∧ (d.steps[2]?.map Seg.dir) = some .up ∧
    d.closingDir? 2 = some .down ∧ (d.steps[2]?.bind Seg.priceDir?) = some .down ∧
    oscillationPoint d .up 3 = false ∧ withDir d.closingDir? d .up 3 = true ∧
    withDir (fun i => d.steps[i]?.bind Seg.priceDir?) d .up 3 = true := by decide
theorem ordinaryUnconfirmed {p : CarryNineParams} {xs : List (Seg Int)} {past : List Nat} {k i j : Nat}
    (hr : (carryNineRule p).rank k xs past i j = some 0)
    (hc : atCarryCap p xs i j = false) :
    (carryNineRule p).confirmed k xs past i j = false := by
  change carryScore p xs past i j = some 0 at hr
  simp [carryNineRule, hr, hc]
theorem beforeCapUnconfirmed {p : CarryNineParams} {xs : List (Seg Int)} {past : List Nat} {k i j seed : Nat}
    (hr : (carryNineRule p).rank k xs past i j = some 0)
    (hs : carrySeed? p xs (carryStart p i) = some seed) (hj : j < seed+9) :
    (carryNineRule p).confirmed k xs past i j = false := by
  apply ordinaryUnconfirmed hr
  simp [atCarryCap, hs, Nat.ne_of_lt hj]
end Audit2320
