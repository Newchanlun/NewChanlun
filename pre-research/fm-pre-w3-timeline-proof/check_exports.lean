import Chan.Proofs.RhythmTimelineBasics
import Lean

open Lean

run_meta do
  let env ← getEnv
  let modName := `Chan.Proofs.RhythmTimelineBasics
  let some modIdx := env.getModuleIdx? modName
    | throwError s!"module {modName} not found"
  let names := env.header.moduleData[modIdx.toNat]!.constNames
  let pubNames := names.filter fun n =>
    !isPrivateName n && !n.isInternal
  for n in pubNames do
    IO.println s!"PUB: {n}"
  IO.println s!"TOTAL_PUB: {pubNames.size}"
