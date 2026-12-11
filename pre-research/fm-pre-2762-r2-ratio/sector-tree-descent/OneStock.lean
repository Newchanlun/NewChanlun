import Identifiability
import TwinGate
open QSC.Markets ChanLab.Fin.Xidx SectorTree.Native
namespace SectorTree.Worlds
/-- Transfer the two already enrolled complete leaf tapes B,D across sectors. -/
def crossName : Stock → Stock | .a => .a | .b => .d | .c => .c | .d => .b
def crossed (n : Stock) : Quotes := feed .mixed (crossName n)
theorem crossSigned (bound : boundPlan = true) (n : Stock) : signed (crossed n) :=
  enrolledTwins bound .mixed (by simp) (crossName n)

theorem crossSame : root.quote crossed = root.quote (feed .mixed) ∧ crossed .a = feed .mixed .a := by
  constructor
  · funext i; simp [root,R,L,pairQuote,Tree.quote,crossed,crossName]; ring
  · rfl

set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem crossLeft : fullBranch (times.map (L.quote crossed)) = some .expansionUp := by decide +kernel

/-- Seeing root *and all of the nominated stock's prices* certifies its endpoint,
    but cannot in general certify its path. -/
theorem sameNamedTapesDifferentPath :
    ¬ route .mixed .a ∧
      root.Route (fun u => fullBranch (times.map (u.quote crossed)) =
        fullBranch (times.map (root.quote crossed))) .a := by
  refine ⟨fun h => Stock.noConfusion ((twinRoutes .a).1.mp h), ?_⟩
  let G := fun (u : Tree Stock) => fullBranch (times.map (u.quote crossed)) = fullBranch (times.map (root.quote crossed))
  have hroot : fullBranch (times.map (root.quote crossed)) = some .expansionUp := by
    rw [crossSame.1]; exact namedCounter.2.2.2.2
  apply (pairRoute (G:=G) L R).mpr; refine ⟨rfl,Or.inl ?_⟩
  apply (pairRoute (G:=G) (.leaf .a) (.leaf .b)).mpr
  exact ⟨crossLeft.trans hroot.symm,Or.inl ⟨namedCounter.1.trans hroot.symm,rfl⟩⟩
end SectorTree.Worlds
