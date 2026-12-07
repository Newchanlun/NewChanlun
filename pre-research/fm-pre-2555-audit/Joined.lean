import Probe
namespace Audit2555.Joined
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Research2555 Research2555.Reachability Audit2555
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
def prices : List Int := [1348,1100,1540,1100,1540,1100,1540,1100,1540,1206,1430,1078,1430,1078,1430,1078,1430,1078,1356,1100,1430,1100,1430,1100,1430,1100,1430,1213,1276,990,1276,990,1276,990,1276,990,1253,946,1210,1012,1144,616,880,550,719,440,836,440,836,440,836,440,836,509,836,330,836,330,836,330,836,330,645,570,730,610,690,370,530,330,560,220,770,220,770,220,770,220,770,220]
def seg (i : Nat) (a b : Int) : Seg Int := { Research2555.Cases.mkSeg i a b with source := ⟨i,i+1,by omega⟩ }
def base : AltSeq Int := ⟨(prices.zip prices.tail).zipIdx.map (fun ((a,b),i) => seg i a b),by decide⟩
def zig : Zigzag Int := ⟨base,by decide⟩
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
 firstPoint_noConnDir dec_t tj .up 9 = true := by decide +kernel
#print axioms witness_t

def towerf : LevelTower rCN_sd_may_f .firstSegment base := ⟨⟨[row0,row1],by decide⟩,by decide,by decide⟩
def dec_f := (mkFPDecomp rCN_sd_may_f towerf (by decide) (by decide) (by decide)).get (by decide)
#eval ci dec_f 9
theorem witness_f : ValidDecomp towerf = true ∧ IsCanonical towerf = true ∧
 firstPoint_open dec_f tj .up 9 = true ∧ firstPoint_close dec_f tj .up 9 = false ∧
 firstPoint_noConnDir dec_f tj .up 9 = true := by decide +kernel
#print axioms witness_f
end Audit2555.Joined
