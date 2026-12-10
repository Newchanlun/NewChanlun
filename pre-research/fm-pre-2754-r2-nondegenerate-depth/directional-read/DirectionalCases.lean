import DirectionalRows
import AtomCases
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Signal ChanLab.Tower
open R2.Directional R2.Atomize.Cases
namespace R2.Directional.Cases
private def c (a b i j : Nat) : Part := ⟨a,b,[(i,j)],some .consolidation⟩
private def left : Marked := ⟨0,9,.oneCenter,[c 0 9 0 7]⟩
private def right : Marked := ⟨17,26,.oneCenter,[c 17 26 17 24]⟩

theorem sixteen (pol : CenterPolicy) : rowRead pol (market false) =
    [some left, some ⟨9,17,.directed,[⟨9,17,[(9,12),(14,17)],some .uptrend⟩]⟩,some right] := by
  cases pol <;> decide +kernel

theorem seventeen :
    rowRead .maxExt (market true) = [some left,
      some ⟨9,17,.split,[c 9 14 9 14,c 14 17 14 17]⟩,some right] ∧
    rowRead .minSeed (market true) = [some left,
      some ⟨9,17,.split,[c 9 12 9 12,c 12 17 13 16]⟩,some right] := by decide +kernel

theorem netMiddle : ∀ v : Bool, target (market v) 9 17 = some .uptrend := by decide +kernel

def nextInput (cuts : List Nat) :=
  ((Stage.mk (market true) (List.range 27)).ascend .firstSegment cuts).map
    fun (_,t) => (t.raw,t.items.map (fun (s : Seg Nat) => (s.entry,s.exit)),
      confirmedRow (carryNineRule CarryNineParams.default) 1 t.items)

theorem feedback_changes_input :
    nextInput [0,9,17,26] = some ([0,9,17,26],[(12,10),(10,17),(17,20)],[]) ∧
    nextInput [0,9,14,17,26] = some ([0,9,14,17,26],[(12,10),(10,20),(20,17),(17,20)],[]) := by
  decide +kernel

#print axioms sixteen
#print axioms seventeen
#print axioms feedback_changes_input
end R2.Directional.Cases
