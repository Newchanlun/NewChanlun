module

public import Chan.Defs.Limits.Liveness
public import Chan.Proofs.DivergenceLimitsBoundedTerm
public import Chan.Proofs.CanonicalTowerBase
public import Chan.Proofs.CutChainBasics

/-!
# FM-50（#2669）M18 无限走势与可观测性待证陈述（合稿）

本文件只给出主干基线 `93e86d558563463f1765b880ae1eb91b454ee6b6` 上缺失的定理陈述
（均为 `sorry` 目标，非已证事实）。主干已有的同题定理不在本文件重复陈述。
共 26 条：起草稿 25 条中 23 条原样保留；第 20 条删去多余前提 `hnoBot`；第 25 条的待决前提改在
首项非空前缀 `prefixOf x 1` 上、对每个深度阈值各取路径，并去掉 `hcomp`、`hprom` 中冗余的
`blocksOf row ≠ []`；追加第 26 条（按层界的定量逐层指数下界）。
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
  sorry

/-- 两条无限路径的前 `n` 项前缀相等，当且仅当它们在所有小于 `n` 的下标处取值相同。 -/
theorem prefixOf_eq_iff {P : Type*} (x y : InfPath P) (n : Nat) :
    prefixOf x n = prefixOf y n ↔ ∀ i, i < n → x i = y i := by
  sorry

/-- 当 `m ≤ n` 时，无限路径 `x` 的前 `m` 项前缀是前 `n` 项前缀的列表前缀。 -/
theorem prefixOf_isPrefix_of_le {P : Type*} (x : InfPath P) {m n : Nat} (h : m ≤ n) :
    IsPrefix (prefixOf x m) (prefixOf x n) := by
  sorry

/-- 若两条无限路径在较长前缀 `n` 上相等且 `m ≤ n`，则它们在较短前缀 `m` 上也相等。 -/
theorem prefixOf_eq_of_le {P : Type*} {x y : InfPath P} {m n : Nat}
    (hmn : m ≤ n) (h : prefixOf x n = prefixOf y n) :
    prefixOf x m = prefixOf y m := by
  sorry

/-- 恒真路径性质满足柱集可观测 `PrefixObservable`。 -/
theorem prefixObservable_true {P : Type*} :
    PrefixObservable (fun _ : InfPath P => True) := by
  sorry

/-- 恒假路径性质满足柱集可观测 `PrefixObservable`。 -/
theorem prefixObservable_false {P : Type*} :
    PrefixObservable (fun _ : InfPath P => False) := by
  sorry

/-- 若两个路径性质都满足 `PrefixObservable`，则它们的合取也满足 `PrefixObservable`。 -/
theorem prefixObservable_and {P : Type*} {Q₁ Q₂ : InfPath P → Prop}
    (h₁ : PrefixObservable Q₁) (h₂ : PrefixObservable Q₂) :
    PrefixObservable (fun x => Q₁ x ∧ Q₂ x) := by
  sorry

/-- 若两个路径性质都满足 `PrefixObservable`，则它们的析取也满足 `PrefixObservable`。 -/
theorem prefixObservable_or {P : Type*} {Q₁ Q₂ : InfPath P → Prop}
    (h₁ : PrefixObservable Q₁) (h₂ : PrefixObservable Q₂) :
    PrefixObservable (fun x => Q₁ x ∨ Q₂ x) := by
  sorry

/-- 若指标族中的每个路径性质 `Q i` 都满足 `PrefixObservable`，则其存在并 `∃ i, Q i x` 也满足 `PrefixObservable`。 -/
theorem prefixObservable_iExists {P : Type*} {ι : Type*} {Q : ι → InfPath P → Prop}
    (h : ∀ i, PrefixObservable (Q i)) :
    PrefixObservable (fun x => ∃ i, Q i x) := by
  sorry

/-- 对任意有限历史谓词 `pred`，性质「存在某有限前缀满足 `pred`」必满足 `PrefixObservable`。 -/
theorem prefixObservable_exists_prefixPred {P : Type*} (pred : History P → Prop) :
    PrefixObservable (fun x => ∃ n, pred (prefixOf x n)) := by
  sorry

/-- 路径性质 `Q` 满足 `PrefixObservable`，当且仅当存在有限历史谓词 `pred` 使得对一切路径 `x`，`Q x` 等价于存在有限前缀满足 `pred`。 -/
theorem prefixObservable_iff_exists_prefixPred {P : Type*} (Q : InfPath P → Prop) :
    PrefixObservable Q ↔ ∃ pred : History P → Prop, ∀ x, Q x ↔ ∃ n, pred (prefixOf x n) := by
  sorry

/-- 对任意读数器 `readout` 与目标值 `v`，性质「存在有限前缀使 `readout` 已确认且取值等于 `v`」满足 `PrefixObservable`。 -/
theorem prefixObservable_confirmed_value {P V : Type*} (readout : History P → V) (v : V) :
    PrefixObservable (fun x => ∃ n, Confirmed readout (prefixOf x n) ∧ readout (prefixOf x n) = v) := by
  sorry

/-! ## 第 1 项（b）：`EventuallyStable` 基本引理与 `History` 桥接 -/

/-- `readout` 沿无限路径 `x` 最终稳定，当且仅当存在起始长度 `n` 使所有不短于 `n` 的前缀都给出与 `prefixOf x n` 相同的读数。 -/
theorem eventuallyStable_iff_exists_tail {P V : Type*} (readout : History P → V) (x : InfPath P) :
    EventuallyStable readout x ↔
      ∃ n, ∀ m, n ≤ m → readout (prefixOf x m) = readout (prefixOf x n) := by
  sorry

/-- `Chan.Defs.Limits.EventuallyStable` 与 `Chan.Defs.Path.LimitStable` 对任意读数器与无限路径逐点等价。 -/
theorem eventuallyStable_iff_limitStable {P V : Type*} (readout : History P → V) (x : InfPath P) :
    EventuallyStable readout x ↔ LimitStable readout x := by
  sorry

/-- 若读数器 `readout` 在无限路径 `x` 的某有限前缀 `prefixOf x n` 上已确认，则 `readout` 沿 `x` 最终稳定。 -/
theorem eventuallyStable_of_confirmed_prefix {P V : Type*} {readout : History P → V}
    {x : InfPath P} {n : Nat} (hc : Confirmed readout (prefixOf x n)) :
    EventuallyStable readout x := by
  sorry

/-- 若按位置读数器 `f` 满足延迟 `k` 的延迟因果性 `DelayedCausal f k`，则对任意路径 `x` 与位置 `i`，读数 `fun h => f h i` 沿 `x` 最终稳定。 -/
theorem eventuallyStable_of_delayedCausal {P V : Type*} {f : History P → Nat → V} {k : Nat}
    (hd : DelayedCausal f k) (x : InfPath P) (i : Nat) :
    EventuallyStable (fun h => f h i) x := by
  sorry

/-- 若 `readout` 沿无限路径 `x` 最终稳定，则对任意后复合函数 `g`，复合读数 `fun h => g (readout h)` 也沿 `x` 最终稳定。 -/
theorem eventuallyStable_comp {P V W : Type*} {readout : History P → V} (g : V → W)
    {x : InfPath P} (hs : EventuallyStable readout x) :
    EventuallyStable (fun h => g (readout h)) x := by
  sorry

/-- 常值读数器沿任意无限路径 `x` 均最终稳定。 -/
theorem eventuallyStable_const {P V : Type*} (v : V) (x : InfPath P) :
    EventuallyStable (fun _ : History P => v) x := by
  sorry

/-! ## 第 2 项：新式 `DecompExistsSpec` 对一切规则成立 -/

/-- 新式存在规格 `DecompExistsSpec` 对任意线序载体、任意块规则、任意粗化方向策略与任意基底抽取器无条件成立，不要求接口律、确定性或三段下界。 -/
theorem decompExistsSpec_all_rules {P : Type u} [LinearOrder P]
    (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P) :
    DecompExistsSpec rule dir extractBase := by
  sorry

/-! ## 第 3 项（补充）：弱安全两读法在即时登记下的反方向等价 -/

/-- 对任意价格线序（允许有最小元），若读层器保证任一在时刻 `t` 账本中出现且成枢末时刻不晚于 `t` 的中枢在成枢前缀 `z.c.source.last + 1` 上即已入账，则无期限弱安全 `UnboundedWeakSafetySpec` 推出有期限弱安全 `WeakSafetySpec`。 -/
theorem weakSafety_of_unbounded_of_immediate_registration {P : Type u} [LinearOrder P]
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (buyNow : Decomposition P → Prop)
    (hreg : ∀ (x : InfPath P) (depth t : Nat) (z : Center P),
      z ∈ (readStage depth (prefixOf x (t + 1))).val.ledger.centers →
      z.c.source.last ≤ t →
      z ∈ (readStage depth (prefixOf x (z.c.source.last + 1))).val.ledger.centers) :
    UnboundedWeakSafetySpec rule readStage buyNow →
    WeakSafetySpec rule readStage buyNow := by
  sorry

/-! ## 第 4 项（补充）：有界终结的界单调性、有界按层界刻画、零界不可行与 `MinThree` 塔支撑指数下界及共用界否证 -/

/-- 若 `b₁ ≤ b₂` 且跨层共用界 `b₁` 的 `BoundedTerminationSpec` 成立，则更大共用界 `b₂` 的 `BoundedTerminationSpec` 也成立。 -/
theorem boundedTerminationSpec_mono_bound {P : Type u} [LinearOrder P] {Id : Type*}
    {rule : BlockRule.{u}} {readStage : StageReader P rule}
    {live : InfPath P → Prop} {b₁ b₂ : Nat}
    {pending complete promoted : Id → Decomposition P → Prop}
    (hle : b₁ ≤ b₂)
    (h : BoundedTerminationSpec rule readStage live b₁ pending complete promoted) :
    BoundedTerminationSpec rule readStage live b₂ pending complete promoted := by
  sorry

/-- 若按层界函数逐层满足 `f d ≤ g d` 且 `f` 的按层有界终结成立，则 `g` 的按层有界终结也成立。 -/
theorem boundedTerminationPerLayer_mono_bound {P : Type u} [LinearOrder P] {Id : Type*}
    {rule : BlockRule.{u}} {readStage : StageReader P rule}
    {live : InfPath P → Prop} {f g : Nat → Nat}
    {pending complete promoted : Id → Decomposition P → Prop}
    (hle : ∀ d, f d ≤ g d)
    (h : BoundedTerminationPerLayer rule readStage live f pending complete promoted) :
    BoundedTerminationPerLayer rule readStage live g pending complete promoted := by
  sorry

/-- 存在跨层共用常数界使 `BoundedTerminationSpec` 成立，当且仅当存在有统一上界的按层界函数 `boundFn` 使 `BoundedTerminationPerLayer` 成立。 -/
theorem exists_uniform_iff_exists_bounded_perLayer {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (live : InfPath P → Prop)
    (pending complete promoted : Id → Decomposition P → Prop) :
    (∃ bound : Nat, BoundedTerminationSpec rule readStage live bound pending complete promoted) ↔
    (∃ boundFn : Nat → Nat, (∃ B : Nat, ∀ d, boundFn d ≤ B) ∧
      BoundedTerminationPerLayer rule readStage live boundFn pending complete promoted) := by
  sorry

/-- 只要存在满足活性前提的路径以及某时刻、某层深、某对象的待决实例，步数界取 `0` 的 `BoundedTerminationSpec` 必然不成立。 -/
theorem not_boundedTerminationSpec_zero {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (live : InfPath P → Prop)
    (pending complete promoted : Id → Decomposition P → Prop)
    (hinh : ∃ x n depth id, live x ∧ pending id (readStage depth (prefixOf x n)).val) :
    ¬ BoundedTerminationSpec rule readStage live 0 pending complete promoted := by
  sorry

/-- 若规则满足三段下界 `MinThree`，基底抽取段数不超过历史长度，合法塔族为读层器正层深的完成与升级提供对应行支撑，
且对任意深度阈值 `k` 存在活性路径在首项非空前缀 `prefixOf x 1` 上于某层深 `depth ≥ k` 具有待决对象，
则任意跨层共用常数界 `B` 的 `BoundedTerminationSpec` 均不成立。 -/
theorem not_uniform_boundedTermination_of_minThree_tower {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (towerOf : (h : History P) → LevelTower rule dir (extractBase h))
    (readStage : StageReader P rule)
    (live : InfPath P → Prop)
    (pending complete promoted : Id → Decomposition P → Prop)
    (hmin : MinThree rule)
    (hlen : ∀ h, (extractBase h).items.length ≤ h.length)
    (hvalid : ∀ h, ValidDecomp (towerOf h) = true)
    (hcomp : ∀ h depth id, 0 < depth →
      complete id (readStage depth h).val →
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row)
    (hprom : ∀ h depth id, 0 < depth →
      promoted id (readStage depth h).val →
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row)
    (hpend : ∀ k, ∃ x depth id, live x ∧ k ≤ depth ∧
      pending id (readStage depth (prefixOf x 1)).val) :
    ∀ B : Nat, ¬ BoundedTerminationSpec rule readStage live B pending complete promoted := by
  sorry

/-- 定量逐层指数下界：若规则满足三段下界 `MinThree`，基底抽取段数不超过历史长度，
合法塔族为读层器正层深的完成与升级提供对应行支撑，且按层界 `boundFn` 满足 `BoundedTerminationPerLayer`，
则对任意起始前缀长度 `n` 与存在待决对象的正层深 `depth`，必有 `3 ^ depth ≤ n + boundFn depth`。 -/
theorem three_pow_le_add_perLayer_of_minThree_tower {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (towerOf : (h : History P) → LevelTower rule dir (extractBase h))
    (readStage : StageReader P rule)
    (live : InfPath P → Prop)
    (boundFn : Nat → Nat)
    (pending complete promoted : Id → Decomposition P → Prop)
    (hmin : MinThree rule)
    (hlen : ∀ h, (extractBase h).items.length ≤ h.length)
    (hvalid : ∀ h, ValidDecomp (towerOf h) = true)
    (hcomp : ∀ h depth id, 0 < depth →
      complete id (readStage depth h).val →
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row)
    (hprom : ∀ h depth id, 0 < depth →
      promoted id (readStage depth h).val →
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row)
    (hbt : BoundedTerminationPerLayer rule readStage live boundFn pending complete promoted)
    {n depth : Nat} (hdep : 0 < depth)
    (hpend : ∃ x id, live x ∧ pending id (readStage depth (prefixOf x n)).val) :
    3 ^ depth ≤ n + boundFn depth := by
  sorry

/-- 对满足三段下界 `MinThree` 的规则上的合法塔（`ValidDecomp t = true`），若切点行数至少为 1，
则 3 的切点行数次方不超过底层段数。 -/
theorem three_pow_rows_le {P : Type u} [LinearOrder P]
    {rule : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower rule dir base) (hvalid : ValidDecomp t = true) (hmin : MinThree rule)
    (hne : 0 < t.partition.rows.length) :
    3 ^ t.partition.rows.length ≤ base.items.length := by
  sorry

end Chan.Proofs.LivenessBasics
