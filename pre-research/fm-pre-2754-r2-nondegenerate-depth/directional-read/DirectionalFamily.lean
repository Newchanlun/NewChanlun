import DirectionalRead
import Towers
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Limits
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Tower ChanLab.Signal
open R2.CanonDeep R2.StreamDepth R2.UniversalStream
namespace R2.Directional
/-- 同一无限有理数价格史，在每一层的每个整块里程碑，原界被保留；
    不是另造一份给搜索器的线段，也不是从它所选的内部枢反推上层。 -/
theorem sameMarket (pol : CenterPolicy) (k N : Nat) (hn : 0<N) :
    Through k (Stage.bottom (base (clock k N))) (st (edge k) (9*N) (9^k)) ∧
    (confirmedCuts rule .firstSegment (base (clock k N)))[k]? = some (marks N (width k)) ∧
    ∀ j<N, let stage := st (edge k) (9*N) (9^k)
      ∃ g : Finished (stage.items.take (9*j+9)),
        readBlock pol stage.items (9*j) (9*j+9) = some ⟨.directed,[g]⟩ ∧
        g.first=9*j ∧ g.stop=9*j+9 ∧
        stage.raw[g.first]?=some (idAt k j).first ∧
        stage.raw[g.stop]?=some (idAt k j).stop ∧
        classifyTrend g = some (if j%2=0 then .uptrend else .downtrend) := by
  obtain ⟨travel,_,labs⟩ := labelsAt k N hn
  refine ⟨travel,confirmedAt k N hn,?_⟩
  intro j hj
  let stage := st (edge k) (9*N) (9^k)
  obtain ⟨f,ha,hb,rawA,rawB,hc⟩ := labs j hj
  have net : target stage.items (9*j) (9*j+9) =
      some (if j%2=0 then .uptrend else .downtrend) := by
    have co : BlockRule.coarsen stage.items (9*j) (9*j+9) .firstSegment =
        some (seg (edge (k+1) j) j (9*9^k)) := by
      change BlockRule.coarsen (items (edge k) (9*N) (9^k)) _ _ _ = _
      rw [self k]
      exact coarsenCell (strict (k+1) N j hj) (by simp [items];omega)
        (slice9 (edge (k+1)) hj (9^k))
    unfold target; rw [co]
    exact (netSeg _ (strict (k+1) N j hj) _ _).trans (congrArg some (alternatingKind _ j))
  obtain ⟨g,eq,ga,gb,gc⟩ := whole_directed pol f ha hb net hc
  exact ⟨g,eq,ga,gb,(ga.trans ha.symm) ▸ rawA,(gb.trans hb.symm) ▸ rawB,gc⟩
#print axioms sameMarket
end R2.Directional
