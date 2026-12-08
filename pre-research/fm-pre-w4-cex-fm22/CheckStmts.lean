module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Level.CarryNine
public import Chan.Proofs.LevelTowerBasics

/-!
# FM-22 默认九段进位规则目标陈述（草案）

本文件列出票 #2667 待证清单中主干尚未覆盖的五项内容（第 2、3、4、5、8 项）的一般陈述。
这些陈述是待反例先行检验与后续证明的目标，不是已证事实。
主干已有完全覆盖定理的第 1 项（接口律）与第 7 项（规则级确定性）不在此重写。
-/

@[expose] public section

namespace Chan.Proofs.CarryNineBasics

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.LevelTowerBasics

universe u

/-- 由相邻价位端点对构造单步段，方向按两端严格大小判定，值域与起止价均取该两端。 -/
def segFromPair {P : Type u} [LinearOrder P] (a b : P) (i : Nat) : Seg P :=
  Seg.ofBounds (if a < b then .up else .down)
    ⟨min a b, max a b, le_trans (min_le_left a b) (le_max_left a b)⟩
    ⟨i, i + 1, Nat.le_succ i⟩ a b
    ⟨min_le_left a b, le_max_left a b⟩
    ⟨min_le_right a b, le_max_right a b⟩

/-- 由有限价位表生成相邻端点相接的段列。 -/
def polySegs {P : Type u} [LinearOrder P] (ps : List P) : List (Seg P) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) => segFromPair a b i

/-- 七段标准两枢上涨折线的价位序条件：七段方向严格交替为下、上、下、上、下、上、下，
前后三段各自成核，且前枢教义外缘上沿严格低于后枢教义外缘下沿。 -/
def StandardUpPrices {P : Type u} [LinearOrder P]
    (p0 p1 p2 p3 p4 p5 p6 p7 : P) : Prop :=
  p1 < p0 ∧ p1 < p2 ∧ p3 < p2 ∧ p3 < p4 ∧ p5 < p4 ∧ p5 < p6 ∧ p7 < p6 ∧
  p3 ≤ p0 ∧ p7 ≤ p4 ∧ max p0 p2 < min p5 p7

/-! ## 第 2 项：块内连续延伸界 -/

/-- 对任意参数档 `p : CarryNineParams`，`carryNineRule p` 满足主干进位有界律
`CarryBoundedProp (carryNineRule p) p.carryBound`（可含首段档界为 9，独立进入段档界为 10）。 -/
theorem carryNine_carryBounded (p : CarryNineParams) :
    CarryBoundedProp (carryNineRule.{u} p) p.carryBound := by
  sorry

/-- 默认参数九段规则满足块内单核连续延伸界 9（`CarryBoundedProp (carryNineRule CarryNineParams.default) 9`）。 -/
theorem carryNine_default_carryBounded :
    CarryBoundedProp (carryNineRule.{u} CarryNineParams.default) 9 := by
  sorry

/-! ## 第 3 项：扫描器与 `departureIndex?` 一致 -/

/-- 对任意 `Type 0` 线性序价格载体、任意段列与任意起点 `seed`，离线扫描器 `firstBreakOrExpand?`
的 `requireThird = true` 档与从 `seed` 起最大延伸枢的 `departureIndex?`（上侧或下侧）同输入同输出，
且命中时的块尾切点恒等于最大延伸枢的 `stop`。 -/
theorem firstBreakOrExpand_true_eq_departureIndex {P : Type} [LinearOrder P]
    (xs : List (Seg P)) (seed : Nat) :
    firstBreakOrExpand? xs seed true =
      (Center.window? xs seed (seed + extRun xs seed)).bind fun z =>
        (z.departureIndex? .up xs <|> z.departureIndex? .down xs).map fun k =>
          (z.stop, hasExpansionAfter xs z k) := by
  sorry

/-- 对任意 `Type 0` 线性序价格载体、任意段列与任意起点 `seed`，在线扫描器 `firstOnlineBreakOrExpand?`
的 `requireThird = true` 档命中当且仅当最大延伸枢存在 `departureIndex?`，
命中切点恒等于该枢的 `stop`，且第二分量扩展标志恒为 `false`。 -/
theorem firstOnlineBreakOrExpand_true_eq_departureIndex {P : Type} [LinearOrder P]
    (xs : List (Seg P)) (seed : Nat) :
    firstOnlineBreakOrExpand? xs seed true =
      (Center.window? xs seed (seed + extRun xs seed)).bind fun z =>
        (z.departureIndex? .up xs <|> z.departureIndex? .down xs).map fun _ =>
          (z.stop, false) := by
  sorry

/-- 对任意 `Type 0` 线性序价格载体上严格交替且相邻端点相接的折线 `z : Zigzag P`，
离线扫描器 `firstBreakOrExpand?` 的 `requireThird = false` 档与 `requireThird = true` 档逐输入相等。 -/
theorem firstBreakOrExpand_false_eq_true_of_zigzag {P : Type} [LinearOrder P]
    (z : Zigzag P) (seed : Nat) :
    firstBreakOrExpand? z.val.items seed false =
      firstBreakOrExpand? z.val.items seed true := by
  sorry

/-! ## 第 4 项：途径二蕴含正式第三类事件且两枢按 `zZone` 扩展 -/

/-- 当 `earlyTimingPullback xs seed j = true` 时，必有 `j ≤ xs.length`，
且存在不超过九段的前枢 `z`、在原段列 `xs` 上成立的正式第三类事件 `z.thirdAt d xs k = true`、
离开后首个成核点 `firstSeedFrom xs (k + 1) = some n` 以及不超过九段的后枢 `next`，
且两枢按教义外缘 `zZone` 构成向上或向下扩展关系。 -/
theorem earlyTimingPullback_implies_third_and_zZone_expansion {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {seed j : Nat}
    (h : earlyTimingPullback xs seed j = true) :
    j ≤ xs.length ∧
    ∃ (z next : Center P) (d : Dir) (k n : Nat),
      Center.window? xs seed z.stop = some z ∧
      z.cover.length ≤ 9 ∧
      z.thirdAt d xs k = true ∧
      firstSeedFrom xs (k + 1) = some n ∧
      Center.window? xs n j = some next ∧
      next.cover.length ≤ 9 ∧
      (relPos z.zZone next.zZone = .expansionUp ∨ relPos z.zZone next.zZone = .expansionDown) := by
  sorry

/-- 任一参数档九段规则判为升级块（`carryClass p xs past i j = some 1`）时，
必由途径一九段进位或途径二波动回拉之一触发。 -/
theorem carryNine_upgrade_cases {P : Type u} [LinearOrder P]
    (p : CarryNineParams) {xs : List (Seg P)} {past : List Nat} {i j : Nat}
    (h : carryClass p xs past i j = some 1) :
    ∃ seed, carrySeed? p xs (carryStart p i) = some seed ∧
      ((j = seed + 9 ∧ (Center.window? xs seed (seed + 9)).isSome = true ∧ nineAt xs seed = true) ∨
       (earlyTimingPullback xs seed j = true ∧ blockExtWithin p.carryBound (xs.extract i j) = true)) := by
  sorry

/-! ## 第 5 项：标准上涨折线不判升级 -/

/-- 对任意线性序价格载体上满足 `StandardUpPrices` 的七段标准两枢上涨折线，
对全部 `j` 均有途径二为假，且全部参数档的九段规则在起点 0 均不判为升级块（`carryClass ≠ some 1`）。 -/
theorem standardUp_not_upgrade {P : Type u} [LinearOrder P]
    {p0 p1 p2 p3 p4 p5 p6 p7 : P}
    (h : StandardUpPrices p0 p1 p2 p3 p4 p5 p6 p7)
    (p : CarryNineParams) (past : List Nat) (j : Nat) :
    let xs := polySegs [p0, p1, p2, p3, p4, p5, p6, p7]
    earlyTimingPullback xs 0 j = false ∧
    carryClass p xs past 0 j ≠ some 1 := by
  sorry

/-- 对满足 `StandardUpPrices` 的七段标准两枢上涨折线，前枢 `[0, 4)` 与后枢 `[4, 7)` 存在，
全包络 `zone` 判为向上扩展而教义外缘 `zZone` 判为向上分离（`expandsWith = false`），
且默认九段规则在起点 0 仅于 `j = 4` 给出普通块 `some 0`。 -/
theorem standardUp_zZone_separated_and_default_ordinary {P : Type u} [LinearOrder P]
    {p0 p1 p2 p3 p4 p5 p6 p7 : P}
    (h : StandardUpPrices p0 p1 p2 p3 p4 p5 p6 p7) (past : List Nat) :
    let xs := polySegs [p0, p1, p2, p3, p4, p5, p6, p7]
    (∃ z1 z2 : Center P,
      Center.window? xs 0 4 = some z1 ∧
      Center.window? xs 4 7 = some z2 ∧
      relPos z1.zone z2.zone = .expansionUp ∧
      relPos z1.zZone z2.zZone = .separatedUp ∧
      expandsWith z1 z2 = false) ∧
    (∀ j, carryClass CarryNineParams.default xs past 0 j = if j == 4 then some 0 else none) := by
  sorry

/-! ## 第 8 项：塔的移位（层深一致与重起） -/

/-- 对任意参数档 `p : CarryNineParams` 与任意层深平移量 `k`，
`carryNineRule p` 的评分与确认标志均不依赖层深，满足 `DepthShiftAgreement`。 -/
theorem carryNine_depthShiftAgreement (p : CarryNineParams) (k : Nat) :
    DepthShiftAgreement (carryNineRule.{u} p) (carryNineRule.{u} p) k := by
  sorry

/-- 对任意参数档 `p : CarryNineParams` 与任意层深平移量 `k`，
`carryNineRule p` 满足 `DepthShiftRank`。 -/
theorem carryNine_depthShiftRank (p : CarryNineParams) (k : Nat) :
    DepthShiftRank (carryNineRule.{u} p) (carryNineRule.{u} p) k := by
  sorry

/-- 对任意参数档 `p : CarryNineParams` 与满足 `IsLocalCanonical t = true` 的塔 `t`，
从前 `k` 行切点实现出的阶段 `st` 按深度 0 重起运行 `carryNineRule p` 恰好对应剩余切点行 `t.cuts.drop k`。 -/
theorem carryNine_local_canonical_restart_cuts_iff {P : Type u} [LinearOrder P]
    (p : CarryNineParams) {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower (carryNineRule.{u} p) dir base) (hc : IsLocalCanonical t = true)
    {k : Nat} {lower : List (Stage P × List Nat)} {st : Stage P}
    (hprefix : realize dir (Stage.bottom base) (t.cuts.take k) = some (lower, st))
    (hk : k ≤ t.cuts.length) (rows : List (List Nat)) :
    Run (carryNineRule.{u} p) dir 0 st rows ↔ rows = t.cuts.drop k := by
  sorry

end Chan.Proofs.CarryNineBasics

#print axioms Chan.Proofs.CarryNineBasics.carryNine_carryBounded
#print axioms Chan.Proofs.CarryNineBasics.carryNine_default_carryBounded
#print axioms Chan.Proofs.CarryNineBasics.firstBreakOrExpand_true_eq_departureIndex
#print axioms Chan.Proofs.CarryNineBasics.firstOnlineBreakOrExpand_true_eq_departureIndex
#print axioms Chan.Proofs.CarryNineBasics.firstBreakOrExpand_false_eq_true_of_zigzag
#print axioms Chan.Proofs.CarryNineBasics.earlyTimingPullback_implies_third_and_zZone_expansion
#print axioms Chan.Proofs.CarryNineBasics.carryNine_upgrade_cases
#print axioms Chan.Proofs.CarryNineBasics.standardUp_not_upgrade
#print axioms Chan.Proofs.CarryNineBasics.standardUp_zZone_separated_and_default_ordinary
#print axioms Chan.Proofs.CarryNineBasics.carryNine_depthShiftAgreement
#print axioms Chan.Proofs.CarryNineBasics.carryNine_depthShiftRank
#print axioms Chan.Proofs.CarryNineBasics.carryNine_local_canonical_restart_cuts_iff
