module
import Lean
import all Chan.Proofs.AltBasics
open Lean Meta
run_meta do
  for n in ["_private.Chan.Proofs.AltBasics.0.Chan.Proofs.AltBasics.altSeq_dir_from_head._proof_1_2", "_private.Chan.Proofs.AltBasics.0.Chan.Proofs.AltBasics.zigzag_adjacent_eq._proof_1_1"] do
    let ci ← getConstInfo n.toName
    logInfo m!"{n}: {ci.type}"

