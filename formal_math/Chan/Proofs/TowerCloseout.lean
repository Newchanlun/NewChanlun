module

public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Signal.Phase

/-!
# 塔提取收笔方向与九段封顶前未确认的一般定理（#2320 收口，Refs #2557）

本模块收纳票 #2320 独审在 `Reachability.lean` 与 `ReachableTrend.lean` 中证出的三条一般性定理，
并将价格类型由独审原件中的 `Int` 推广至主干同类定理所用的任意线性序类型 `{P : Type u} [LinearOrder P]`：

1. `ofTowerStage_closingDir_eq`：由 `Chan.Defs.Signal.Decomposition.ofTowerStage?` 从固定级别塔成功提取的
   单层分解，其 `closingDir?` 必等于该塔在对应层深处的 `LevelTower.closingDir?`。
2. `carryNine_ordinary_unconfirmed`：`Chan.Defs.Level.carryNineRule` 对普通成块（`rank = some 0`）
   且未到达九段封顶（`atCarryCap = false`）的候选，其 `confirmed` 为 `false`。
3. `carryNine_beforeCap_unconfirmed`：在 `rank = some 0` 且命中首核 `seed` 的前提下，任意早于
   `seed + 9` 的块尾 `j` 均满足 `confirmed = false`。该陈述不涵盖首核后早于九段的途径二升级（`rank` 为 `some 1` 或 `some 2`）。
-/

@[expose] public section

namespace Chan.Proofs.TowerCloseout

open Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal

universe u

/-- 来源票 #2320（独审原名 `Audit2320.fromTowerClosing` 与 `Audit2320Trend.fromTowerClosing`，
已去重并由 `Int` 推广至 `{P : Type u} [LinearOrder P]`）。
对任意线性序价格类型 `P`、块规则 `r`、底层交替段列 `base`、方向策略 `dir`、层深 `k` 与账本认证回调 `cert`，
若 `Chan.Defs.Signal.Decomposition.ofTowerStage? t k cert = some d`，则 `d.closingDir? = t.closingDir? k`。
说明固定级别塔提取出的分解不会出现直接构造 `Decomposition` 时任意填写 `closingDir?` 的自由度；
具体信号读取应采起笔、收笔还是净价方向待 #2555 裁定。 -/
theorem ofTowerStage_closingDir_eq {P : Type u} [LinearOrder P]
    {r : BlockRule.{u}} {base : AltSeq P} {dir : CoarseDirPolicy}
    (t : LevelTower r dir base) (k : Nat)
    (cert : (xs : List (Seg P)) → (marks : List Nat) → Option (StageLedger r k xs marks))
    (d : Decomposition P)
    (h : Decomposition.ofTowerStage? t k cert = some d) :
    d.closingDir? = t.closingDir? k := by
  unfold Decomposition.ofTowerStage? at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rfl

/-- 来源票 #2320（独审原名 `Audit2320.ordinaryUnconfirmed`，已由 `Int` 推广至 `{P : Type u} [LinearOrder P]`）。
对任意九段规则参数 `p`、段列 `xs`、历史切点 `past`、层深 `k` 及起止下标 `i`、`j`，
若 `(carryNineRule p).rank k xs past i j = some 0` 且 `atCarryCap p xs i j = false`，
则 `(carryNineRule p).confirmed k xs past i j = false`。 -/
theorem carryNine_ordinary_unconfirmed {P : Type u} [LinearOrder P]
    {p : CarryNineParams} {xs : List (Seg P)} {past : List Nat} {k i j : Nat}
    (hr : (carryNineRule p).rank k xs past i j = some 0)
    (hc : atCarryCap p xs i j = false) :
    (carryNineRule p).confirmed k xs past i j = false := by
  change carryScore p xs past i j = some 0 at hr
  simp [carryNineRule, hr, hc]

/-- 来源票 #2320（独审原名 `Audit2320.beforeCapUnconfirmed`，已由 `Int` 推广至 `{P : Type u} [LinearOrder P]`）。
对任意九段规则参数 `p`、段列 `xs`、历史切点 `past`、层深 `k` 及下标 `i`、`j`、`seed`，
若 `(carryNineRule p).rank k xs past i j = some 0`、`carrySeed? p xs (carryStart p i) = some seed` 且 `j < seed + 9`，
则 `(carryNineRule p).confirmed k xs past i j = false`。
九段上限相对于首核 `seed` 计算；首核后早于九段的途径二升级得分不为 `some 0`，不在本定理前提范围内。 -/
theorem carryNine_beforeCap_unconfirmed {P : Type u} [LinearOrder P]
    {p : CarryNineParams} {xs : List (Seg P)} {past : List Nat} {k i j seed : Nat}
    (hr : (carryNineRule p).rank k xs past i j = some 0)
    (hs : carrySeed? p xs (carryStart p i) = some seed)
    (hj : j < seed + 9) :
    (carryNineRule p).confirmed k xs past i j = false := by
  apply carryNine_ordinary_unconfirmed hr
  simp [atCarryCap, hs, Nat.ne_of_lt hj]

end Chan.Proofs.TowerCloseout
