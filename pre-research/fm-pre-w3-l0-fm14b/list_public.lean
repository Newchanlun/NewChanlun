import Chan.Proofs.SmallModelSegs
import Lean

open Lean

#eval show MetaM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Chan.Proofs.SmallModelSegs
    | throwError "module not found"
  let data := env.header.moduleData[idx.toNat]!
  for n in data.constNames do
    if !isPrivateName n then
      IO.println n
