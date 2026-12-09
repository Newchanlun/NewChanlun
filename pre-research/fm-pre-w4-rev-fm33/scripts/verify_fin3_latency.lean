import Chan.Proofs.SegmentBasics
import ChanTest.SegmentBasicsWitnesses

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenBridge Chan.Proofs.SegmentBasics ChanTest.SegmentBasicsWitnesses

namespace RevFin3Latency

def mkFin3 (d : Dir) (v : Fin 3) (i : Nat)
    (h : if d = .up then v.val < 2 else 0 < v.val) : LocalFractal (Fin 3) :=
  match d with
  | .up => mkVertexFin .up v ⟨v.val + 1, by simp at h; omega⟩ i (by simp [Fin.lt_def])
  | .down => mkVertexFin .down v ⟨v.val - 1, by omega⟩ i (by simp at h; simp [Fin.lt_def]; omega)

def fin3LatencyFs (j : Nat) : List (LocalFractal (Fin 3)) :=
  let pref : List (LocalFractal (Fin 3)) :=
    [ mkFin3 .up   ⟨0, by decide⟩ 0  (by decide)
    , mkFin3 .down ⟨1, by decide⟩ 4  (by decide)
    , mkFin3 .up   ⟨0, by decide⟩ 8  (by decide)
    , mkFin3 .down ⟨2, by decide⟩ 12 (by decide) ]
  let rec loop (idx : Nat) : Nat → List (LocalFractal (Fin 3))
    | 0 =>
      [ mkFin3 .up   ⟨1, by decide⟩ idx       (by decide)
      , mkFin3 .down ⟨2, by decide⟩ (idx + 4) (by decide)
      , mkFin3 .up   ⟨0, by decide⟩ (idx + 8) (by decide) ]
    | k + 1 =>
      [ mkFin3 .up   ⟨1, by decide⟩ idx       (by decide)
      , mkFin3 .down ⟨2, by decide⟩ (idx + 4) (by decide) ] ++ loop (idx + 8) k
  pref ++ loop 16 j

def fin3LatencyPens (j : Nat) : List (Pen (Fin 3)) :=
  pensFromFinVerts (fin3LatencyFs j)

theorem fin3_latency_witnesses :
    ([0, 1, 3, 6].all fun j =>
      let ps := fin3LatencyPens j
      let k := 2 * j + 1
      (ps.all fun p => decide (p.range.lo < p.range.hi)) &&
      decide (3 + k < ps.length) &&
      (fm33PenConfirmedEndingAt 0 (ps.take (3 + k + 1)) 3).isEmpty &&
      !(fm33PenConfirmedEndingAt 0 ps 3).isEmpty) = true := by
  decide +kernel

theorem fin3_latency_chain_geom_j3 :
    let ps := fin3LatencyPens 3
    ps.IsChain penLinks ∧ (∀ d', penGeometry d' ps) := by
  refine ⟨?_, ?_⟩
  · show (fin3LatencyPens 3).IsChain (fun p q => p.stop.pivot = q.start.pivot)
    decide +kernel
  · intro d'
    unfold penGeometry penFits penNear penFar
    cases d' <;> decide +kernel

#print axioms fin3_latency_witnesses
#print axioms fin3_latency_chain_geom_j3

end RevFin3Latency
