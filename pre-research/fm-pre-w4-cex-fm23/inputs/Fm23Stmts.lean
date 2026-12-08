module

public import Chan.Proofs.LevelTowerBasics

/-!
# FM-23（#2668）M8 同级别与不设上限对照实例：待证陈述草稿

本文件为票 #2668 待证清单中主干尚未覆盖部分的 Lean 陈述草稿，
仅作陈述类型检查与后续反例先行审阅之用，不是已证事实。
主干已有同题定理的项不在本文件重写，另见任务目录 `REPORT.md`。
-/

@[expose] public section

namespace Chan.Proofs.SameLevelNoCapBasics

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CanonicalTower.History Chan.Proofs.LevelTowerBasics

universe u

/-! ## 一、辅助定义（永久震荡条件与输入族） -/

/-- 同核持续延伸条件：有限段列首三段成核，且序列中每一段均与该首核重叠。 -/
def AllExtendInitialCore {P : Type u} [LinearOrder P] (xs : List (Seg P)) : Prop :=
  ∃ z : Center P, Center.window? xs 0 3 = some z ∧ ∀ s ∈ xs, z.extendsWith s

/-- 第 `i` 段固定区间 `[0, 1]` 的交替段：偶数下标向上、奇数下标向下。 -/
def oscSeg (i : Nat) : Seg Nat :=
  let d : Dir := if i % 2 == 0 then .up else .down
  Seg.ofBounds d ⟨0, 1, by decide⟩ ⟨i, i + 1, Nat.le_succ i⟩
    (if i % 2 == 0 then 0 else 1) (if i % 2 == 0 then 1 else 0)
    (by split <;> decide) (by split <;> decide)

/-- 从索引 `start` 起连续生成 `n` 段 `[0, 1]` 交替段列。 -/
def oscSegsFrom : Nat → Nat → List (Seg Nat)
  | _, 0 => []
  | start, n + 1 => oscSeg start :: oscSegsFrom (start + 1) n

/-- 长度为 `n` 的 `[0, 1]` 严格共端永久震荡交替段列。 -/
def oscAltSeq (n : Nat) : AltSeq Nat :=
  ⟨oscSegsFrom 0 n, by
    have hdir : ∀ i : Nat, (oscSeg i).dir ≠ (oscSeg (i + 1)).dir := by
      intro i
      unfold oscSeg Seg.ofBounds
      dsimp only
      by_cases h : i % 2 = 0
      · have h1 : (i + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h0 : i % 2 = 1 := by omega
        have h1 : (i + 1) % 2 = 0 := by omega
        simp [h0, h1]
    have hchain : ∀ start m : Nat, (oscSegsFrom start m).IsChain (fun a b => a.dir ≠ b.dir) := by
      intro start m
      induction m generalizing start with
      | zero => exact List.isChain_nil
      | succ k ih =>
        cases k with
        | zero => exact List.isChain_singleton _
        | succ r => exact List.isChain_cons_cons.mpr ⟨hdir start, ih (start + 1)⟩
    exact hchain 0 n⟩

/-- 长度为 `n` 的 `[0, 1]` 严格共端永久震荡折线（`Zigzag Nat`）。 -/
def oscZigzag (n : Nat) : Zigzag Nat :=
  ⟨oscAltSeq n, by
    have hjoin : ∀ i : Nat, (oscSeg i).zigEnd = (oscSeg (i + 1)).zigStart := by
      intro i
      unfold oscSeg Seg.ofBounds Seg.zigEnd Seg.zigStart
      dsimp only
      by_cases h : i % 2 = 0
      · have h1 : (i + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h0 : i % 2 = 1 := by omega
        have h1 : (i + 1) % 2 = 0 := by omega
        simp [h0, h1]
    have hseg : ∀ start m : Nat,
        ∀ p ∈ (oscSegsFrom start m).zip (oscSegsFrom start m).tail, p.1.zigEnd = p.2.zigStart := by
      intro start m
      induction m generalizing start with
      | zero => intro p hp; simp [oscSegsFrom] at hp
      | succ k ih =>
        cases k with
        | zero => intro p hp; simp [oscSegsFrom] at hp
        | succ r =>
          intro p hp
          simp only [oscSegsFrom, List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | htail
          · exact hjoin start
          · exact ih (start + 1) p htail
    exact hseg 0 n⟩

/-! ## 二、第 1 项与第 3 项：延伸界（`CarryBoundedProp` 与 `BlockLengthBounded`） -/

/-- 目标深度 0 的同级别规则对任意委托子规则满足单核延伸界 3。 -/
theorem sameLevel_zero_carryBounded3 (sub : BlockRule.{u}) :
    CarryBoundedProp (sameLevelRule 0 sub) 3 := by
  sorry

/-- 若上界 `bound ≥ 3` 且委托子规则 `sub` 满足单核延伸界 `bound`，
则任意目标深度 `d` 的同级别规则 `sameLevelRule d sub` 亦满足单核延伸界 `bound`。 -/
theorem sameLevel_carryBounded (d bound : Nat) (sub : BlockRule.{u})
    (h3 : 3 ≤ bound) (hsub : CarryBoundedProp sub bound) :
    CarryBoundedProp (sameLevelRule d sub) bound := by
  sorry

/-- 委托不设上限规则的正深度同级别规则 `sameLevelRule (d + 1) noCapRule`
对任意自然数上界 `bound` 均不满足全局单核延伸界 `CarryBoundedProp`。 -/
theorem sameLevel_succ_nocap_not_carryBounded (d bound : Nat) :
    ¬ CarryBoundedProp (sameLevelRule (d + 1) noCapRule) bound := by
  sorry

/-- 不设上限规则 `noCapRule` 对任意自然数上界 `bound` 均不满足全局单核延伸界 `CarryBoundedProp`。 -/
theorem nocap_not_carryBounded (bound : Nat) :
    ¬ CarryBoundedProp noCapRule bound := by
  sorry

/-- 对任意自然数上界 `bound`，均存在自然数价位段列使不设上限规则的总块长检查
`BlockLengthBounded noCapRule bound 0 xs [] 0` 返回 `false`。 -/
theorem nocap_not_blockLengthBounded (bound : Nat) :
    ∃ (xs : List (Seg Nat)), BlockLengthBounded noCapRule bound 0 xs [] 0 = false := by
  sorry

/-! ## 三、第 4 项：永久震荡在不设上限时永不升级 -/

/-- 在任意满足同核持续延伸条件 `AllExtendInitialCore xs` 的段列上，
不设上限规则在任意层深与历史下自起点 0 均无合法块尾。 -/
theorem nocap_allExtendInitialCore_ends_nil {A : Type} [LinearOrder A]
    {xs : List (Seg A)} (hcore : AllExtendInitialCore xs) (k : Nat) (past : List Nat) :
    noCapRule.ends k xs past 0 = [] := by
  sorry

/-- 在任意满足 `AllExtendInitialCore base.items` 的交替段列与任意粗化方向策略下，
不设上限规则的任意合法塔切点皆为空，且唯一局部规范塔为空塔（既无深度 0 块也无深度 1 块）。 -/
theorem nocap_allExtendInitialCore_unique_empty_tower {A : Type} [LinearOrder A]
    (dir : CoarseDirPolicy) {base : AltSeq A} (hcore : AllExtendInitialCore base.items) :
    (∀ t : LevelTower noCapRule dir base, ValidDecomp t = true → t.cuts = []) ∧
    (∃ a : LocalCanonicalDecomp noCapRule dir base,
      a.val.cuts = [] ∧ ∀ b : LocalCanonicalDecomp noCapRule dir base, b.val.cuts = []) := by
  sorry

/-- 在任意长度 `n` 的 `[0, 1]` 严格共端永久震荡输入 `oscAltSeq n` 与任意粗化方向策略下，
不设上限规则的局部规范塔与旧全起点规范塔均唯一存在且切点为空表 `[]`（永不升级）。 -/
theorem nocap_oscAltSeq_never_upgrades (n : Nat) (dir : CoarseDirPolicy) :
    (∃ a : LocalCanonicalDecomp noCapRule dir (oscAltSeq n),
      a.val.cuts = [] ∧ ∀ b : LocalCanonicalDecomp noCapRule dir (oscAltSeq n), b.val.cuts = []) ∧
    (∃ a : LegacyAllStartsDecomp noCapRule dir (oscAltSeq n),
      a.val.cuts = [] ∧ ∀ b : LegacyAllStartsDecomp noCapRule dir (oscAltSeq n), b.val.cuts = []) := by
  sorry

/-! ## 四、第 5 项：三实例分块分离的最小长度下界 -/

/-- 在任意长度不超过 4 的交替段列上，默认九段规则、不设上限规则与目标深度 0 同级别规则
三者的局部规范塔切点必有至少两者相等。 -/
theorem three_rules_no_separation_len_le_four {A : Type} [LinearOrder A]
    (dir : CoarseDirPolicy) {base : AltSeq A} (hlen : base.items.length ≤ 4)
    (tC : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base)
    (tN : LocalCanonicalDecomp noCapRule dir base)
    (tS : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) dir base) :
    tC.val.cuts = tN.val.cuts ∨ tC.val.cuts = tS.val.cuts ∨ tN.val.cuts = tS.val.cuts := by
  sorry

/-- 在任意长度不超过 5 的共端折线 `Zigzag` 上，默认九段规则、不设上限规则与目标深度 0
同级别规则三者的局部规范塔切点必有至少两者相等。 -/
theorem three_rules_no_zigzag_separation_len_le_five {A : Type} [LinearOrder A]
    (dir : CoarseDirPolicy) {z : Zigzag A} (hlen : z.val.items.length ≤ 5)
    (tC : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir z.val)
    (tN : LocalCanonicalDecomp noCapRule dir z.val)
    (tS : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) dir z.val) :
    tC.val.cuts = tN.val.cuts ∨ tC.val.cuts = tS.val.cuts ∨ tN.val.cuts = tS.val.cuts := by
  sorry

/-- 在任意长度不超过 6 的交替段列上，只要不设上限规则的局部规范塔切点非空，
该切点表必与默认九段规则的局部规范塔切点表相等，从而三者不可能全部非空且两两不同。 -/
theorem three_rules_no_all_nonempty_separation_len_le_six {A : Type} [LinearOrder A]
    (dir : CoarseDirPolicy) {base : AltSeq A} (hlen : base.items.length ≤ 6)
    (tC : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base)
    (tN : LocalCanonicalDecomp noCapRule dir base)
    (hne : tN.val.cuts ≠ []) :
    tC.val.cuts = tN.val.cuts := by
  sorry

/-! ## 五、第 6 项：两条负面结果的一般结构陈述 -/

/-- 第 6 项前件（现行局部规范性）：对任意首三段不成核的交替段列与任意委托子规则，
目标深度 0 同级别规则的任意合法塔切点均为空，且存在唯一的现行局部规范塔并为空塔。 -/
theorem sameLevel_zero_unseeded_head_local_empty {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u}) (dir : CoarseDirPolicy) {base : AltSeq P}
    (hno : Center.window? base.items 0 3 = none) :
    (∀ t : LevelTower (sameLevelRule 0 sub) dir base, ValidDecomp t = true → t.cuts = []) ∧
    (∃ a : LocalCanonicalDecomp (sameLevelRule 0 sub) dir base,
      a.val.cuts = [] ∧ ∀ b : LocalCanonicalDecomp (sameLevelRule 0 sub) dir base, b.val.cuts = []) := by
  sorry

/-- 第 6 项前件（旧全起点规范性）：若交替段列首三段不成核，且存在某有效位置 `i` 可三段成核，
则对任意委托子规则与方向策略，目标深度 0 同级别规则不存在旧全起点规范塔。 -/
theorem sameLevel_zero_unseeded_head_with_later_seed_no_legacy {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u}) (dir : CoarseDirPolicy) {base : AltSeq P}
    (hno : Center.window? base.items 0 3 = none)
    {i : Nat} (hi : i < base.items.length)
    (hlater : (Center.window? base.items i (i + 3)).isSome = true) :
    ¬ Nonempty (LegacyAllStartsDecomp (sameLevelRule 0 sub) dir base) := by
  sorry

/-- 第 6 项后件（块级）：在任意长度不超过 4 的段列上，不设上限规则在任意层深、历史与起止下标处
评分恒为 `none`（不闭块）。 -/
theorem nocap_rank_none_of_len_le_four {A : Type} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length ≤ 4)
    (k : Nat) (past : List Nat) (i j : Nat) :
    noCapRule.rank k xs past i j = none := by
  sorry

/-- 第 6 项后件（塔级）：在任意长度不超过 4 的交替段列与任意方向策略下，不设上限规则的任意合法塔
切点为空，且在现行局部规范性与旧全起点规范性下均恰有一座空规范塔。 -/
theorem nocap_empty_canonical_of_len_le_four {A : Type} [LinearOrder A]
    (dir : CoarseDirPolicy) {base : AltSeq A} (hlen : base.items.length ≤ 4) :
    (∀ t : LevelTower noCapRule dir base, ValidDecomp t = true → t.cuts = []) ∧
    (∃ a : LocalCanonicalDecomp noCapRule dir base,
      a.val.cuts = [] ∧ ∀ b : LocalCanonicalDecomp noCapRule dir base, b.val.cuts = []) ∧
    (∃ a : LegacyAllStartsDecomp noCapRule dir base,
      a.val.cuts = [] ∧ ∀ b : LegacyAllStartsDecomp noCapRule dir base, b.val.cuts = []) := by
  sorry

/-! ## 六、第 7 项：塔的移位（`DepthShiftRank` 与 `DepthShiftAgreement`） -/

/-- 不设上限规则对任意移位深度 `k` 自身满足 `DepthShiftRank noCapRule noCapRule k`。 -/
theorem nocap_depthShiftRank (k : Nat) :
    DepthShiftRank noCapRule noCapRule k := by
  sorry

/-- 不设上限规则对任意移位深度 `k` 自身满足 `DepthShiftAgreement noCapRule noCapRule k`。 -/
theorem nocap_depthShiftAgreement (k : Nat) :
    DepthShiftAgreement noCapRule noCapRule k := by
  sorry

/-- 同级别规则保持绝对目标深度 `d` 不平移时，对任意正移位深度 `0 < k` 与任意委托子规则 `sub`，
均不满足 `DepthShiftRank (sameLevelRule d sub) (sameLevelRule d sub) k`。 -/
theorem sameLevel_unshifted_not_depthShiftRank (d k : Nat) (sub : BlockRule.{u})
    (hk : 0 < k) :
    ¬ DepthShiftRank (sameLevelRule d sub) (sameLevelRule d sub) k := by
  sorry

/-- 当 `k ≤ d` 且委托规则在所有严格低于 `d - k` 的局部深度上评分与原委托规则深度 `k + j` 一致时，
将目标深度平移为 `d - k` 后的同级别规则满足 `DepthShiftRank`。 -/
theorem sameLevel_shifted_depthShiftRank_of_lt
    (d k : Nat) (hk : k ≤ d) (sub subRestart : BlockRule.{u})
    (hsub : ∀ {A : Type u} [LinearOrder A] (j : Nat) (xs : List (Seg A)) (past : List Nat)
      (i stop : Nat), j < d - k → subRestart.rank j xs past i stop = sub.rank (k + j) xs past i stop) :
    DepthShiftRank (sameLevelRule d sub) (sameLevelRule (d - k) subRestart) k := by
  sorry

/-- 当 `k ≤ d` 且委托规则满足 `DepthShiftRank sub subRestart k` 时，
平移目标深度后的同级别规则满足 `DepthShiftRank (sameLevelRule d sub) (sameLevelRule (d - k) subRestart) k`。 -/
theorem sameLevel_shifted_depthShiftRank
    (d k : Nat) (hk : k ≤ d) (sub subRestart : BlockRule.{u})
    (hsub : DepthShiftRank sub subRestart k) :
    DepthShiftRank (sameLevelRule d sub) (sameLevelRule (d - k) subRestart) k := by
  sorry

/-- 当 `k ≤ d` 且委托规则满足 `DepthShiftAgreement sub subRestart k` 时，
平移目标深度后的同级别规则同时保持评分与确认标志一致。 -/
theorem sameLevel_shifted_depthShiftAgreement
    (d k : Nat) (hk : k ≤ d) (sub subRestart : BlockRule.{u})
    (hsub : DepthShiftAgreement sub subRestart k) :
    DepthShiftAgreement (sameLevelRule d sub) (sameLevelRule (d - k) subRestart) k := by
  sorry

/-- 当移位深度恰好等于目标深度 `d` 时，平移至目标深度 0 的同级别规则对任意委托子规则均满足
`DepthShiftAgreement (sameLevelRule d sub) (sameLevelRule 0 subRestart) d`。 -/
theorem sameLevel_shifted_to_zero_depthShiftAgreement
    (d : Nat) (sub subRestart : BlockRule.{u}) :
    DepthShiftAgreement (sameLevelRule d sub) (sameLevelRule 0 subRestart) d := by
  sorry

/-- 当 `k ≤ d` 时，委托不设上限规则的同级别规则平移目标深度为 `d - k` 后满足 `DepthShiftRank`。 -/
theorem sameLevel_shifted_nocap_depthShiftRank (d k : Nat) (hk : k ≤ d) :
    DepthShiftRank (sameLevelRule d noCapRule) (sameLevelRule (d - k) noCapRule) k := by
  sorry

/-- 当 `k ≤ d` 时，委托任意参数九段规则的同级别规则平移目标深度为 `d - k` 后满足 `DepthShiftRank`。 -/
theorem sameLevel_shifted_carry_depthShiftRank (d k : Nat) (hk : k ≤ d) (p : CarryNineParams) :
    DepthShiftRank (sameLevelRule d (carryNineRule p)) (sameLevelRule (d - k) (carryNineRule p)) k := by
  sorry

/-- 当移位深度严格超过目标深度（`d < k`）时，同级别规则在深度 `k + j` 处恒不出块，
其匹配的移位重起规则为静默规则 `silentRule`。 -/
theorem sameLevel_past_target_depthShiftAgreement (d k : Nat) (hk : d < k) (sub : BlockRule.{u}) :
    DepthShiftAgreement (sameLevelRule d sub) (silentRule.{u}) k := by
  sorry

end Chan.Proofs.SameLevelNoCapBasics
