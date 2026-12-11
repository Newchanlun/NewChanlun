import NestCensus
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower
open R2.WholeDeep R2.CanonDeep R2.StreamDepth R2.Directional
namespace R2.Nested
set_option maxRecDepth 50000
def weak := (shape.take 11)++(shape.drop 11).map (fun x=>11+(x-11)*2/3)
def weakStage := Stage.bottom (closedTicks ((weak.map (·+100))++[144]))
theorem strictSeam : R2.Whole.marks rule 0 weakStage.items=[0,10,21] ∧
 (netBank weakStage.items [0,10,21]).map signs =
 some [(0,10,some .uptrend),(10,21,some .uptrend)] ∧
 reports 0 weakStage=some ([1,2],[(0,10,some .uptrend),(10,21,some .uptrend)]) := by
 constructor <;> decide +kernel
#print axioms strictSeam
end R2.Nested
