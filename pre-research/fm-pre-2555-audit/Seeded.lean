import Probe
namespace Audit2555.Seeded
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Research2555 Research2555.Reachability Audit2555
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
/-- 一般交替基底。段号决定起笔，真实首末价均在包络内，不加共端假设。 -/
def vals : List (Int × Int) := [(1100, 1100), (1100, 1540), (1100, 1100), (1254, 1254), (1078, 1430), (1254, 1254), (1100, 1100), (1100, 1430), (1100, 1100), (1276, 1276), (990, 1276), (1276, 1276), (1276, 946), (946, 1210), (1210, 1012), (1012, 1144), (1144, 616), (616, 880), (880, 550), (550, 1300), (638, 638), (440, 836), (638, 638), (836, 836), (330, 836), (836, 836), (770, 570), (570, 730), (730, 610), (610, 690), (690, 370), (370, 530), (530, 330), (330, 430), (220, 220), (220, 770), (220, 220)]
def baseSeg (i : Nat) (a b : Int) : Seg Int :=
 ⟨if i%2 == 0 then .down else .up, ⟨min a b, max a b, le_trans (min_le_left ..) (le_max_left ..)⟩,
   ⟨i,i,le_rfl⟩,a,b,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
def base : AltSeq Int := ⟨vals.zipIdx.map (fun ((a,b),i) => baseSeg i a b),by decide⟩
def row0 : CutChain base.items.length := ⟨[0,3,6,9,12,20,23,26,34,37],by decide,by decide,by decide⟩
def row1 : CutChain base.items.length := ⟨[0,37],by decide,by decide,by decide⟩
private def mkFPDecomp (r : BlockRule.{0}) (t : LevelTower r .firstSegment base)
    (hs : t.stages?.isSome = true)
    (hl : 1 < ((t.stages?).get hs).1.length)
    (hleg : (r.rank 1 (((t.stages?).get hs).1[1]'hl).1.items [] 0 9).isSome = true) :
    Option (Decomposition Int) :=
  let xs := (((t.stages?).get hs).1[1]'hl).1.items
  if ha : (Center.window? xs 0 3).isSome ∧ (Center.window? xs 5 8).isSome then
    let cA := (Center.window? xs 0 3).get ha.1
    let cB := (Center.window? xs 5 8).get ha.2
    if hfin : (0 < 9 ∧ 9 ≤ xs.length) ∧
        (∀ z ∈ [cA, cB], 0 ≤ z.start ∧ z.stop ≤ 9 ∧ xs.extract z.start z.stop = z.cover) ∧
        ([cA, cB] : List (Center Int)).Pairwise (fun a b => a.stop ≤ b.start) ∧
        (∀ i ∈ List.range 9, 0 ≤ i → i + 3 ≤ 9 → CanSeedCenter xs i = true →
          ([cA, cB] : List (Center Int)).any (fun z => decide (i < z.stop ∧ z.start < i + 3)) = true) then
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


def towert : LevelTower rCN_sd_may_t .firstSegment base := ⟨⟨[row0,row1],by decide⟩,by decide,by decide⟩
def dec_t := (mkFPDecomp rCN_sd_may_t towert (by decide) (by decide) (by decide)).get (by decide)
#eval ci dec_t 9
theorem witness_t : ValidDecomp towert = true ∧ IsCanonical towert = true ∧
 firstPoint_open dec_t tj .up 9 = true ∧ firstPoint_close dec_t tj .up 9 = false ∧
 firstPoint_noConnDir dec_t tj .up 9 = true ∧ c9 dec_t tj .up 9 = false ∧ net dec_t 3 5 = some .up := by decide +kernel
#print axioms witness_t

def towerf : LevelTower rCN_sd_may_f .firstSegment base := ⟨⟨[row0,row1],by decide⟩,by decide,by decide⟩
def dec_f := (mkFPDecomp rCN_sd_may_f towerf (by decide) (by decide) (by decide)).get (by decide)
#eval ci dec_f 9
theorem witness_f : ValidDecomp towerf = true ∧ IsCanonical towerf = true ∧
 firstPoint_open dec_f tj .up 9 = true ∧ firstPoint_close dec_f tj .up 9 = false ∧
 firstPoint_noConnDir dec_f tj .up 9 = true ∧ c9 dec_f tj .up 9 = false ∧ net dec_f 3 5 = some .up := by decide +kernel
#print axioms witness_f
end Audit2555.Seeded
