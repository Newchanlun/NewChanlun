import Chan.Proofs.InterfaceLaws

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center
namespace TimingWitness

def pt (d : Dir) (p : Fin 4) : Seg (Fin 4) :=
  ⟨d, ⟨p, p, le_rfl⟩, ⟨0, 0, le_rfl⟩, p, p, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

def lastCover : Seg (Fin 4) :=
  ⟨.up, ⟨1, 2, by decide⟩, ⟨0, 0, by decide⟩, 1, 2, by decide, by decide⟩

def xs := [pt .up 1, pt .down 1, pt .up 1, lastCover, pt .down 2, pt .up 0]

/-- 真正三买在 3，回试在 4 并在核上方；旧结论还接受 4，回试在 5 并在相反侧。 -/
example : (window? xs 0 4).map (fun z =>
    (z.destroyed xs, z.thirdBuyAt xs 3, z.thirdBuyAt xs 4, z.thirdSellAt xs 4,
     decide (z.leavesUp (pt .down 2)),
     decide ((4 + 1 = z.stop ∨ 4 = z.stop) ∧ xs[4+1]? = some (pt .up 0) ∧
       (z.leavesUp (pt .up 0) ∨ z.leavesDown (pt .up 0))))) =
    some (true, true, false, false, true, true) := by decide
end TimingWitness
