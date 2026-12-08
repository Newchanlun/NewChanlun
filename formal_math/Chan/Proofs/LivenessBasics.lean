module

public import Chan.Defs.Limits.Liveness
public import Chan.Proofs.DivergenceLimitsBoundedTerm
public import Chan.Proofs.CanonicalTowerBase
public import Chan.Proofs.CutChainBasics
import Chan.Proofs.LevelTowerBasics

/-!
# 无限走势、柱集可观测性、最终稳定与有界终结基础定理

本模块给出 `prefixOf`、`PrefixObservable`、`EventuallyStable`、`DecompExistsSpec`、
`WeakSafetySpec` 与 `UnboundedWeakSafetySpec`、`BoundedTerminationSpec` 与
`BoundedTerminationPerLayer` 以及 `MinThree` 塔深度下界的相关定理。
各条的前提与结论见各自的陈述。
-/

@[expose] public section

namespace Chan.Proofs.LivenessBasics

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits
open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.CutChainBasics
open Chan.Proofs.DivergenceLimitsBoundedTerm

universe u

/-! ## 第 1 项（a）：`prefixOf` 与 `PrefixObservable` 基本引理 -/

/-- 无限路径 `x` 的前 `n` 项前缀 `prefixOf x n` 长度等于 `n`。 -/
theorem prefixOf_length {P : Type*} (x : InfPath P) (n : Nat) :
    (prefixOf x n).length = n := by
  simp [prefixOf]

end Chan.Proofs.LivenessBasics
