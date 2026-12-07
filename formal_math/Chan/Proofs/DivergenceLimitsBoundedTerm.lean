module

public import Chan.Defs.Limits.Liveness
public import Chan.Hypotheses.Dynamics
public import Chan.Defs.Level.CarryNine
public import Chan.Proofs.RealEndpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# #2556 第 4 处：有界终结三种规格的关系与补前提版有界终结定理

本模块承载票 #2556 第 4 处（有界终结的跨层界）的候选规格定义与一般性定理。

## 候选定义的放置说明

按 `formal_math/verification/runner/run.py` 的导入道规则，`Chan.Proofs.*` 不得导入 `ChanTest.*`。
因此，被一般性定理陈述直接引用的三种有界终结规格记号及桥接前提
（`Chan.Proofs.DivergenceLimitsBoundedTerm.BoundedTerminationUniform`、
`Chan.Proofs.DivergenceLimitsBoundedTerm.BoundedTerminationPerLayer`、
`Chan.Proofs.DivergenceLimitsBoundedTerm.BoundedTerminationAtDepth`、
`Chan.Proofs.DivergenceLimitsBoundedTerm.maxUpTo`、
`Chan.Proofs.DivergenceLimitsBoundedTerm.StepsMonotone`、
`Chan.Proofs.DivergenceLimitsBoundedTerm.HasDisjointStepsFrom`、
`Chan.Proofs.DivergenceLimitsBoundedTerm.CarryCapBridge`）放置在本证明命名空间内，
不放进 `Chan/Defs/`，不属于主干受锁声明。

## 教义口径（以 #2556 结论为准）

1. `Chan.Defs.Limits.BoundedTerminationSpec` 的界量的是同一条输入价格路径新增的底层样本数。
   跨层常数界（T1，主干现行）、按层给界（T2）、指定层陈述（T3）三种规格并列，主干现行定义不改；
   T1 是更强的统一时限规格，不是错误规格。
2. 关系已证：T2 等价于逐层的 T3；T1 等价于各层取同一常数的 T3；T1 蕴含常函数版 T2；
   当 `pending` 仅在 `d₀` 层成立，且该层的层界等于统一界时，T1、T2 与该层取相同界的 T3 等价；
   若活跃层深至多为 `K`，T2 推出以 `maxUpTo boundFn K` 为统一界的 T1
   （充分条件，不是必要条件；双向读数器见证见 `ChanTest.Fm2556NestedAndLimitsWitnesses`）。
3. 原命题「指定层有界活性加九段升级封顶推出有界终结」未证。
   本模块所证版本（`t3_of_liveness_and_cap_bridge` 与 `t2_of_all_layer_liveness_and_cap_bridge`）
   显式引入两个桥接前提：`StepsMonotone`（段表随前缀保留）与 `CarryCapBridge`
   （段数足够就产生同一对象的完成或升级）。其中第二个前提 `CarryCapBridge` 已经把
   「段数足够就产生同一对象的完成或升级」放进了假设，不能算从 `Chan.Defs.Level.carryNineRule` 证出。
4. 几何引理 `joined_alt_four_must_seed` 仅陈述五个有理数满足该不等式链时两组三重闭区间交条件至少一组非空，
   不涉及 `firstSeedFrom`、`CarryCapBridge` 或十段内触顶。
-/

@[expose] public section

namespace Chan.Proofs.DivergenceLimitsBoundedTerm

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Limits Chan.Hypotheses

universe u

/-- #2556 研究的 T1（跨层常数界）候选规格记号，未落地为独立主干定义。
主干现行的是 `Chan.Defs.Limits.BoundedTerminationSpec`，两者逐定义相等，
见 `Chan.Proofs.DivergenceLimitsBoundedTerm.t1_eq_main`。 -/
def BoundedTerminationUniform {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (live : InfPath P → Prop) (bound : Nat)
    (pending complete promoted : Id → Decomposition P → Prop) : Prop :=
  BoundedTerminationSpec rule readStage live bound pending complete promoted

/-- #2556 研究的 T2（按层给界 `boundFn : Nat → Nat`）候选规格，未落地为主干定义。
主干现行的是跨层常数界 `Chan.Defs.Limits.BoundedTerminationSpec`（对应
`Chan.Proofs.DivergenceLimitsBoundedTerm.BoundedTerminationUniform`，相等见
`Chan.Proofs.DivergenceLimitsBoundedTerm.t1_eq_main`）。三种规格在 #2556 结论中并列登记。 -/
def BoundedTerminationPerLayer {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (live : InfPath P → Prop) (boundFn : Nat → Nat)
    (pending complete promoted : Id → Decomposition P → Prop) : Prop :=
  ∀ x, live x → ∀ n depth id, pending id (readStage depth (prefixOf x n)).val →
    ∃ m, n < m ∧ m ≤ n + boundFn depth ∧
      (complete id (readStage depth (prefixOf x m)).val ∨
       ∃ higher, depth < higher ∧ promoted id (readStage higher (prefixOf x m)).val)

/-- #2556 研究的 T3（指定层 `depth` 陈述）候选规格，未落地为主干定义。
主干现行的是跨层常数界 `Chan.Defs.Limits.BoundedTerminationSpec`（对应
`Chan.Proofs.DivergenceLimitsBoundedTerm.BoundedTerminationUniform`，相等见
`Chan.Proofs.DivergenceLimitsBoundedTerm.t1_eq_main`）。三种规格在 #2556 结论中并列登记。 -/
def BoundedTerminationAtDepth {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (depth : Nat) (live : InfPath P → Prop) (bound : Nat)
    (pending complete promoted : Id → Decomposition P → Prop) : Prop :=
  ∀ x, live x → ∀ n id, pending id (readStage depth (prefixOf x n)).val →
    ∃ m, n < m ∧ m ≤ n + bound ∧
      (complete id (readStage depth (prefixOf x m)).val ∨
       ∃ higher, depth < higher ∧ promoted id (readStage higher (prefixOf x m)).val)

/-- T1 记号 `Chan.Proofs.DivergenceLimitsBoundedTerm.BoundedTerminationUniform` 与主干现行
`Chan.Defs.Limits.BoundedTerminationSpec` 逐定义相等。 -/
theorem t1_eq_main {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (live : InfPath P → Prop) (bound : Nat)
    (pending complete promoted : Id → Decomposition P → Prop) :
    BoundedTerminationUniform rule readStage live bound pending complete promoted =
    BoundedTerminationSpec rule readStage live bound pending complete promoted :=
  rfl

/-! ### T1、T2、T3 之间的蕴含与一致域定理 -/

/-- T1 无条件蕴含常函数界 `fun _ => bound` 的 T2。 -/
theorem t1_implies_t2 {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (live : InfPath P → Prop) (bound : Nat)
    (pending complete promoted : Id → Decomposition P → Prop) :
    BoundedTerminationUniform rule readStage live bound pending complete promoted →
    BoundedTerminationPerLayer rule readStage live (fun _ => bound) pending complete promoted :=
  fun h x hx n depth id hp => h x hx n depth id hp

/-- T2 等价于对每个层深 `depth` 成立 `BoundedTerminationAtDepth ... depth ... (boundFn depth)`。 -/
theorem t2_iff_forall_t3 {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (live : InfPath P → Prop) (boundFn : Nat → Nat)
    (pending complete promoted : Id → Decomposition P → Prop) :
    BoundedTerminationPerLayer rule readStage live boundFn pending complete promoted ↔
    ∀ depth, BoundedTerminationAtDepth rule readStage depth live (boundFn depth)
      pending complete promoted := by
  constructor
  · intro h depth x hx n id hp
    exact h x hx n depth id hp
  · intro h x hx n depth id hp
    exact h depth x hx n id hp

/-- T1 等价于对每个层深 `depth` 成立同一常数界 `bound` 的 T3。 -/
theorem t1_iff_forall_t3_const {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (live : InfPath P → Prop) (bound : Nat)
    (pending complete promoted : Id → Decomposition P → Prop) :
    BoundedTerminationUniform rule readStage live bound pending complete promoted ↔
    ∀ depth, BoundedTerminationAtDepth rule readStage depth live bound
      pending complete promoted := by
  constructor
  · intro h depth x hx n id hp
    exact h x hx n depth id hp
  · intro h x hx n depth id hp
    exact h depth x hx n id hp

/-- 单层一致域：若 `pending` 将对象限定在单一层深 `d₀`（`d.depth = d₀`）且 `boundFn d₀ = bound`，
则 T1、T2 与指定层 `d₀` 的 T3 三者等价。 -/
theorem t1_t2_t3_equiv_on_single_depth {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (d₀ bound : Nat) (boundFn : Nat → Nat) (hbf : boundFn d₀ = bound)
    (live : InfPath P → Prop)
    (pending complete promoted : Id → Decomposition P → Prop)
    (hpin : ∀ id d, pending id d → d.depth = d₀) :
    (BoundedTerminationUniform rule readStage live bound pending complete promoted ↔
      BoundedTerminationAtDepth rule readStage d₀ live bound pending complete promoted) ∧
    (BoundedTerminationPerLayer rule readStage live boundFn pending complete promoted ↔
      BoundedTerminationAtDepth rule readStage d₀ live bound pending complete promoted) := by
  constructor
  · constructor
    · intro h x hx n id hp
      exact h x hx n d₀ id hp
    · intro h x hx n depth id hp
      have hdep : depth = d₀ := by
        have h1 := hpin id (readStage depth (prefixOf x n)).val hp
        have h2 := (readStage depth (prefixOf x n)).property.2
        omega
      subst hdep
      exact h x hx n id hp
  · constructor
    · intro h x hx n id hp
      rw [← hbf]
      exact h x hx n d₀ id hp
    · intro h x hx n depth id hp
      have hdep : depth = d₀ := by
        have h1 := hpin id (readStage depth (prefixOf x n)).val hp
        have h2 := (readStage depth (prefixOf x n)).property.2
        omega
      subst hdep
      rw [hbf]
      exact h x hx n id hp

/-- 取函数 `f : Nat → Nat` 在 `[0, k]` 上的最大值，用于有限活跃层深时的统一界构造。 -/
def maxUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | k + 1 => max (maxUpTo f k) (f (k + 1))

private theorem le_maxUpTo (f : Nat → Nat) : ∀ K d, d ≤ K → f d ≤ maxUpTo f K := by
  intro K
  induction K with
  | zero =>
    intro d hd
    have : d = 0 := by omega
    subst this; exact le_refl _
  | succ k ih =>
    intro d hd
    by_cases heq : d = k + 1
    · subst heq; exact le_max_right _ _
    · exact le_trans (ih d (by omega)) (le_max_left _ _)

/-- 有限活跃层深充分条件：若 `pending` 仅在 `d.depth ≤ K` 成立，则 T2（任意 `boundFn`）推出
界为 `maxUpTo boundFn K` 的 T1。此为充分条件而非必要条件（无界活跃层深亦可满足 T1，
见 `ChanTest.Fm2556NestedAndLimitsWitnesses.unboundedDepthUniform`）。 -/
theorem t2_implies_t1_of_bounded_depth {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (K : Nat) (boundFn : Nat → Nat) (live : InfPath P → Prop)
    (pending complete promoted : Id → Decomposition P → Prop)
    (hcap : ∀ id d, pending id d → d.depth ≤ K) :
    BoundedTerminationPerLayer rule readStage live boundFn pending complete promoted →
    BoundedTerminationUniform rule readStage live (maxUpTo boundFn K) pending complete promoted := by
  intro h x hx n depth id hp
  have hle : depth ≤ K := by
    have h1 := hcap id (readStage depth (prefixOf x n)).val hp
    have h2 := (readStage depth (prefixOf x n)).property.2
    omega
  obtain ⟨m, hnm, hmb, hres⟩ := h x hx n depth id hp
  exact ⟨m, hnm, le_trans hmb (Nat.add_le_add_left (le_maxUpTo boundFn K depth hle) n), hres⟩

/-! ### 补前提版有界终结定理（原命题未证，两项桥接前提显式记入陈述） -/

/-- #2556 研究的桥接前提 1（段表随前缀成员保留），未落地为主干定义。
要求同一路径、同一层深 `d₀` 在前缀增长时，先前已出现在 `steps` 中的已完成段仍保留在后续前缀的 `steps` 中
（不要求顺序不变）。主干现行 `Chan.Defs.Limits.BoundedTerminationSpec` 不内置此前提
（见 `Chan.Proofs.DivergenceLimitsBoundedTerm.t1_eq_main`）。 -/
def StepsMonotone (rule : BlockRule.{0}) (readStage : StageReader ℚ rule) (d₀ : Nat) (x : InfPath ℚ) : Prop :=
  ∀ t₁ t₂, t₁ ≤ t₂ → ∀ s ∈ (readStage d₀ (prefixOf x t₁)).val.steps,
    s ∈ (readStage d₀ (prefixOf x t₂)).val.steps

/-- #2556 研究的辅助谓词，未落地为主干定义：在段表 `xs` 中存在至少 `k` 个两两来源跨度严格不交
（`s.source.last + 1 ≤ next.source.first`）且起点不早于 `n` 的段。 -/
def HasDisjointStepsFrom (xs : List (Seg ℚ)) (n : Nat) : Nat → Prop
  | 0 => True
  | k + 1 => ∃ s ∈ xs, n ≤ s.source.first ∧ HasDisjointStepsFrom xs (s.source.last + 1) k

private theorem hasDisjointStepsFrom_mono_xs {xs ys : List (Seg ℚ)}
    (hsub : ∀ s ∈ xs, s ∈ ys) {n k : Nat} :
    HasDisjointStepsFrom xs n k → HasDisjointStepsFrom ys n k := by
  induction k generalizing n with
  | zero => intro _; trivial
  | succ k ih =>
    rintro ⟨s, hs, hle, hrest⟩
    exact ⟨s, hsub s hs, hle, ih hrest⟩

/-- 在指定层 `d₀` 的有界活性 `Chan.Hypotheses.LivenessHyp`（界 `L`）与段表成员保留
`Chan.Proofs.DivergenceLimitsBoundedTerm.StepsMonotone` 之下，对任意 `K` 与起始时刻 `n`，
存在 `m ∈ [n, n + K * (L + 1)]` 使前缀 `m` 的段表累积至少 `K` 个起点不早于 `n` 且来源严格不交的段。 -/
theorem liveness_accumulates_K_disjoint_steps
    (rule : BlockRule.{0}) (readStage : StageReader ℚ rule)
    (d₀ L : Nat) (x : InfPath ℚ)
    (hlive : LivenessHyp rule readStage d₀ L x)
    (hmono : StepsMonotone rule readStage d₀ x) :
    ∀ K n, ∃ m, n ≤ m ∧ m ≤ n + K * (L + 1) ∧
      HasDisjointStepsFrom (readStage d₀ (prefixOf x m)).val.steps n K := by
  intro K
  induction K with
  | zero =>
    intro n
    exact ⟨n, le_refl _, by simp, trivial⟩
  | succ k ih =>
    intro n
    obtain ⟨t, htle, s, hs_mem, hsf, hsl, _, _⟩ := hlive n .up
    have hord := s.source.ordered
    obtain ⟨m, hm1, hm2, hrest⟩ := ih (t + 1)
    refine ⟨m, by omega, ?_, ?_⟩
    · have : (k + 1) * (L + 1) = (L + 1) + k * (L + 1) := by ring
      omega
    · refine ⟨s, hmono (t + 1) m hm1 s hs_mem, hsf, ?_⟩
      have hstart_mono : ∀ {a b j : Nat} {ys : List (Seg ℚ)},
          a ≤ b → HasDisjointStepsFrom ys b j → HasDisjointStepsFrom ys a j := by
        intro a b j ys hab hj
        cases j with
        | zero => trivial
        | succ j' =>
          rcases hj with ⟨s', hs', hle', hr'⟩
          exact ⟨s', hs', le_trans hab hle', hr'⟩
      exact hstart_mono (by omega) hrest

/-- #2556 研究的桥接前提 2，未落地为主干定义。
本前提直接假设：对任意路径 `x`、时刻 `n < m` 与待决对象 `id`，若在 `n` 时 `id` 待决且在 `m` 时
已在 `d₀` 层新累积至少 `K` 个来源严格不交的段，则同一对象 `id` 在 `m` 时已完成或已升层。
注意：该前提已经把「段数足够就产生同一对象的完成或升级」放进了假设，并非从
`Chan.Defs.Level.carryNineRule` 证出；主干现行 `Chan.Defs.Limits.BoundedTerminationSpec`
不内置此前提（见 `Chan.Proofs.DivergenceLimitsBoundedTerm.t1_eq_main`）。 -/
def CarryCapBridge {Id : Type*} (rule : BlockRule.{0}) (readStage : StageReader ℚ rule)
    (d₀ K : Nat) (pending complete promoted : Id → Decomposition ℚ → Prop) : Prop :=
  ∀ x n m id, n < m →
    pending id (readStage d₀ (prefixOf x n)).val →
    HasDisjointStepsFrom (readStage d₀ (prefixOf x m)).val.steps n K →
    complete id (readStage d₀ (prefixOf x m)).val ∨
      ∃ higher, d₀ < higher ∧ promoted id (readStage higher (prefixOf x m)).val

/-- 补前提版有界终结定理（T3 规格）：在 `1 ≤ K`、指定层 `d₀` 的 `Chan.Hypotheses.LivenessHyp`、
前缀保段 `Chan.Proofs.DivergenceLimitsBoundedTerm.StepsMonotone` 与桥接前提
`Chan.Proofs.DivergenceLimitsBoundedTerm.CarryCapBridge` 之下，推出指定层 `d₀` 的 T3，
步数界为 `K * (L + 1)`。
注意：第二个桥接前提 `CarryCapBridge` 已把「段数足够就产生同一对象的完成或升级」放进假设，
原命题「指定层有界活性加九段升级封顶推出有界终结」未证。 -/
theorem t3_of_liveness_and_cap_bridge {Id : Type*}
    (rule : BlockRule.{0}) (readStage : StageReader ℚ rule)
    (d₀ L K : Nat) (hK : 1 ≤ K)
    (pending complete promoted : Id → Decomposition ℚ → Prop)
    (hcap : CarryCapBridge rule readStage d₀ K pending complete promoted) :
    BoundedTerminationAtDepth rule readStage d₀
      (fun x => LivenessHyp rule readStage d₀ L x ∧ StepsMonotone rule readStage d₀ x)
      (K * (L + 1)) pending complete promoted := by
  intro x ⟨hlive, hmono⟩ n id hp
  obtain ⟨m, hnm, hmle, hdisj⟩ := liveness_accumulates_K_disjoint_steps rule readStage d₀ L x hlive hmono K n
  have hm_lt : n < max m (n + 1) := by omega
  have hm'_le : max m (n + 1) ≤ n + K * (L + 1) := by
    have : 1 ≤ K * (L + 1) := Nat.mul_pos (by omega) (Nat.succ_pos L)
    omega
  have hdisj' : HasDisjointStepsFrom (readStage d₀ (prefixOf x (max m (n + 1)))).val.steps n K :=
    hasDisjointStepsFrom_mono_xs (fun s hs => hmono m (max m (n + 1)) (le_max_left _ _) s hs) hdisj
  exact ⟨max m (n + 1), hm_lt, hm'_le, hcap x n (max m (n + 1)) id hm_lt hp hdisj'⟩

/-- 补前提版有界终结定理（T2 规格）：若对每一层 `d` 均具备 `1 ≤ K d`、逐层活性、
逐层 `StepsMonotone` 与逐层 `CarryCapBridge`，则推出按层界 `fun d => K d * (L d + 1)` 的 T2。
其中 `CarryCapBridge` 已将「段数足够就产生同一对象的完成或升级」放进假设，原命题未证。 -/
theorem t2_of_all_layer_liveness_and_cap_bridge {Id : Type*}
    (rule : BlockRule.{0}) (readStage : StageReader ℚ rule)
    (L K : Nat → Nat) (hK : ∀ d, 1 ≤ K d)
    (pending complete promoted : Id → Decomposition ℚ → Prop)
    (hcap : ∀ d, CarryCapBridge rule readStage d (K d) pending complete promoted) :
    BoundedTerminationPerLayer rule readStage
      (fun x => ∀ d, LivenessHyp rule readStage d (L d) x ∧ StepsMonotone rule readStage d x)
      (fun d => K d * (L d + 1)) pending complete promoted := by
  rw [t2_iff_forall_t3]
  intro d x hall n id hp
  exact t3_of_liveness_and_cap_bridge rule readStage d (L d) (K d) (hK d)
    pending complete promoted (hcap d) x (hall d) n id hp

/-! ### 四段交替价格的闭区间三重交引理 -/

/-- 四段几何不等式引理：当五个有理数满足 `p₀ < p₁ ∧ p₂ < p₁ ∧ p₂ < p₃ ∧ p₄ < p₃` 时，
两组三重闭区间交条件 `max (max p₀ p₂) p₂ ≤ min (min p₁ p₁) p₃` 与
`max (max p₂ p₂) p₄ ≤ min (min p₁ p₃) p₃` 至少一组成立。
本引理仅陈述这五个价格上的闭区间交析取，不调用 `firstSeedFrom` 或 `CarryCapBridge`，
亦不声称十段内触顶。 -/
theorem joined_alt_four_must_seed (p₀ p₁ p₂ p₃ p₄ : ℚ)
    (h01 : p₀ < p₁) (h21 : p₂ < p₁) (h23 : p₂ < p₃) (h43 : p₄ < p₃) :
    (max (max p₀ p₂) p₂ ≤ min (min p₁ p₁) p₃) ∨
    (max (max p₂ p₂) p₄ ≤ min (min p₁ p₃) p₃) := by
  by_cases h03 : p₀ ≤ p₃
  · left
    simp only [max_le_iff, le_min_iff]
    repeat (first | constructor | linarith)
  · right
    simp only [max_le_iff, le_min_iff]
    repeat (first | constructor | linarith)

end Chan.Proofs.DivergenceLimitsBoundedTerm
