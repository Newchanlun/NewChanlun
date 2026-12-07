import Probe
namespace Audit2555.JoinedFrame
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Dynamics Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Research2555 Research2555.Reachability Audit2555
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
def prices : List ℚ := [1348,1100,1540,1100,1540,1100,1540,1100,1540,1206,1430,1078,1430,1078,1430,1078,1430,1078,1356,1100,1430,1100,1430,1100,1430,1100,1430,1213,1276,990,1276,990,1276,990,1276,990,1253,946,1210,1012,1144,616,880,550,719,440,836,440,836,440,836,440,836,509,836,330,836,330,836,330,836,330,645,570,730,610,690,370,530,330,560,220,770,220,770,220,770,220,770,220]
def seg (i : Nat) (a b : ℚ) : Seg ℚ :=
  ⟨if a < b then .up else .down, ⟨min a b, max a b, le_trans (min_le_left ..) (le_max_left ..)⟩,
   ⟨i,i+1,by omega⟩,a,b,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
def base : AltSeq ℚ := ⟨(prices.zip prices.tail).zipIdx.map (fun ((a,b),i) => seg i a b),by decide⟩
def zig : Zigzag ℚ := ⟨base,by decide⟩
theorem history : base.items.length = 79 ∧
  (base.items.zip base.items.tail).all (fun p => decide (p.1.exit = p.2.entry ∧ p.1.source.last = p.2.source.first)) = true ∧
  base.items.all (fun s => decide (s.range.lo < s.range.hi ∧ s.entry = s.zigStart ∧ s.exit = s.zigEnd)) = true := by decide +kernel
#print axioms history
def row0 : CutChain base.items.length := ⟨[0,9,18,27,36,44,53,62,70,79],by decide,by decide,by decide⟩
def row1 : CutChain base.items.length := ⟨[0,79],by decide,by decide,by decide⟩
private def mkFPDecomp (r : BlockRule.{0}) (t : LevelTower r .firstSegment base)
    (hs : t.stages?.isSome = true)
    (hl : 1 < ((t.stages?).get hs).1.length)
    (hleg : (r.rank 1 (((t.stages?).get hs).1[1]'hl).1.items [] 0 9).isSome = true) :
    Option (Decomposition ℚ) :=
  let xs := (((t.stages?).get hs).1[1]'hl).1.items
  if ha : (Center.window? xs 0 3).isSome ∧ (Center.window? xs 5 8).isSome then
    let cA := (Center.window? xs 0 3).get ha.1
    let cB := (Center.window? xs 5 8).get ha.2
    if hfin : (0 < 9 ∧ 9 ≤ xs.length) ∧
        (∀ z ∈ [cA, cB], 0 ≤ z.start ∧ z.stop ≤ 9 ∧ xs.extract z.start z.stop = z.cover) ∧
        ([cA, cB] : List (Center ℚ)).Pairwise (fun a b => a.stop ≤ b.start) ∧
        (∀ i ∈ List.range 9, 0 ≤ i → i + 3 ≤ 9 → CanSeedCenter xs i = true →
          ([cA, cB] : List (Center ℚ)).any (fun z => decide (i < z.stop ∧ z.start < i + 3)) = true) then
      let f : Finished xs := ⟨0, 9, hfin.1, [cA, cB], hfin.2.1, hfin.2.2.1, hfin.2.2.2⟩
      let led : StageLedger r 1 xs [0, 9] := {
        validMarks := ⟨by simp, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
        price := fun i => DirectedEndpoints.fromSeg xs[i.val]
        legal := by
          intro p hp
          have heq : p = ((0, 9), 0) := by simpa using hp
          subst heq; simpa using hleg
        completed := [f]
        aligned := by simp [f]
        centers := [cA, cB]
        chronological := hfin.2.2.1
        actual := by
          intro z hz
          have h := hfin.2.1 z hz
          exact ⟨le_trans h.2.1 hfin.1.2, h.2.2⟩
        respectsCuts := by
          intro z hz j hj
          have h := hfin.2.1 z hz
          simp at hj
          rcases hj with rfl | rfl
          · exact Or.inl h.1
          · exact Or.inr h.2.1
        accounts := by
          intro b hb
          simp at hb; subst hb
          have h1 := hfin.2.1 cA (by simp)
          have h2 := hfin.2.1 cB (by simp)
          simp [f, h1.2.1, h2.2.1]
        origin := 9
        originBounded := hfin.1.2
      }
      Decomposition.ofTowerStage? t 1 fun ys ms =>
        if h1 : ys = xs then if h2 : ms = [0, 9] then some (h1 ▸ h2 ▸ led) else none else none
    else none
  else none




private def pot : CausalPotential := ⟨fun _ x => x⟩
def recipe : ForceRecipe := ⟨pot,.endpointDiff,.interiorOnly⟩
def judge := divJudge recipe .strict prices

def towert : LevelTower rCN_sd_may_t .firstSegment base := ⟨⟨[row0,row1],by decide⟩,by decide,by decide⟩
def dec_t := (mkFPDecomp rCN_sd_may_t towert (by decide) (by decide) (by decide)).get (by decide)
def frame_t : DivFrame rCN_sd_may_t 1 prices where
  stage := dec_t
  atRule := rfl
  atDepth := rfl
  observed := by decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by simp
theorem verified_t : ValidDecomp towert = true ∧ IsCanonical towert = true ∧
  firstPoint dec_t judge .up 9 = true ∧ firstPoint_close dec_t judge .up 9 = false ∧
  firstPoint_price dec_t judge .up 9 = true ∧ firstPoint_noConnDir dec_t judge .up 9 = true ∧
  c9 dec_t judge .up 9 = true := by decide +kernel
#print axioms frame_t
#print axioms verified_t

def towerf : LevelTower rCN_sd_may_f .firstSegment base := ⟨⟨[row0,row1],by decide⟩,by decide,by decide⟩
def dec_f := (mkFPDecomp rCN_sd_may_f towerf (by decide) (by decide) (by decide)).get (by decide)
def frame_f : DivFrame rCN_sd_may_f 1 prices where
  stage := dec_f
  atRule := rfl
  atDepth := rfl
  observed := by decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by simp
theorem verified_f : ValidDecomp towerf = true ∧ IsCanonical towerf = true ∧
  firstPoint dec_f judge .up 9 = true ∧ firstPoint_close dec_f judge .up 9 = false ∧
  firstPoint_price dec_f judge .up 9 = true ∧ firstPoint_noConnDir dec_f judge .up 9 = true ∧
  c9 dec_f judge .up 9 = true := by decide +kernel
#print axioms frame_f
#print axioms verified_f
end Audit2555.JoinedFrame
