module

public import Chan.Defs.Signal.Points
public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.Canonical
public import Chan.Defs.Level.SameLevel
public import Chan.Defs.Level.NoCap
public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Path.History

/-!
# 票 #2320 分离路径主干回归集（Refs #2557）

本模块将票 #2320 独审文件 `Regressions.lean`（sha256 `ef029ec9e62e57fc0341c05e2c77c33e3c269df9d5194810fc7ab64326cc31ae`）
中的全部 44 条断言整理入库，覆盖 30 条历史分离定理中 27 条的路径改写、2 条已由 B-11 改回五段的现行取值回归（`W19a`、`W19b`）、
1 条反向对照（`w5bData`，对应旧稿私有表示的 `w5b_opus_two_lifts`）以及对撞报告中 10 组未写成历史定理的见证
（`W2`、`W3`、`W6`、`W9a`、`W12`、`W13`、`W15`、`W16`、`W20b`、`W20c`）。

本模块记录主干现行定义在具体输入上的取值，以及各声明显式量化的性质。具体见证的结论限于列出的输入和条件。不搬入旧盲写稿或历史 `Fm10cSeparation.lean`。
-/

@[expose] public section

namespace ChanTest.Closeout2320Regressions

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- 构造单点来源跨度、两端点取区间极值的段，供本模块具体输入复用。 -/
def mkSeg (d : Dir) (lo hi : Int) (i : Nat) (h : lo ≤ hi := by decide) : Seg Int :=
  let r : Bar Int := ⟨lo, hi, h⟩
  match d with
  | .up => ⟨.up, r, ⟨i, i, le_rfl⟩, lo, hi, ⟨le_rfl, h⟩, ⟨h, le_rfl⟩⟩
  | .down => ⟨.down, r, ⟨i, i, le_rfl⟩, hi, lo, ⟨h, le_rfl⟩, ⟨le_rfl, h⟩⟩

/-- 空交替段列。 -/
def emptySeq : AltSeq Int := ⟨[], by decide⟩

/-- `CarryNineParams.default` 缩写。 -/
def defaultParams : CarryNineParams := CarryNineParams.default

/-- 三段成核档（`timing := .seeded`）的九段规则实例。 -/
def seededRule : BlockRule.{0} := carryNineRule { defaultParams with timing := .seeded }

/-- 默认档（单段脱核）的九段规则实例。 -/
def carryRule : BlockRule.{0} := carryNineRule defaultParams

/-- 目标层深为 0、委托 `noCapRule` 的同级别规则实例。 -/
def sameRule0 : BlockRule.{0} := sameLevelRule 0 noCapRule

/-- 仅在 `(0, stop)` 处返回 `some 0` 的测试用块规则，供人工账本构造使用。 -/
def permitStop (stop : Nat) : BlockRule.{0} where
  rank _ _ _ i j := if i == 0 && j == stop then some 0 else none
  confirmed _ _ _ _ _ := false

/-- 按起笔方向读取段列中指定下标的方向。 -/
def segDirAt (xs : List (Seg Int)) (i : Nat) : Option Dir := xs[i]?.map Seg.dir

/-- 恒真力度判定回调，供检验结构门（不代表具体力度指标）。 -/
def alwaysTrueJudge : StrengthJudge Int := fun _ _ _ _ => true

def zigPair : List (Seg Int) := [mkSeg .up 0 10 0, mkSeg .down 2 8 1]
def zigSingle : List (Seg Int) := [mkSeg .up 0 10 0]
def w8aSteps : List (Seg Int) :=
  [mkSeg .down 10 20 0, mkSeg .up 10 20 1, mkSeg .down 10 20 2, mkSeg .up 10 30 3, mkSeg .down 25 30 4]
def w8bSteps : List (Seg Int) :=
  [mkSeg .up 10 20 0, mkSeg .down 10 20 1, mkSeg .up 10 20 2, mkSeg .down 5 20 3, mkSeg .up 5 8 4]
def w9bNine : List (Seg Int) :=
  [mkSeg .up 10 20 0, mkSeg .down 10 20 1, mkSeg .up 10 20 2, mkSeg .down 10 20 3,
   mkSeg .up 10 20 4, mkSeg .down 10 20 5, mkSeg .up 10 20 6, mkSeg .down 10 20 7, mkSeg .up 10 20 8]
def w9cSteps : List (Seg Int) :=
  [mkSeg .down 0 5 0, mkSeg .up 10 20 1, mkSeg .down 10 20 2, mkSeg .up 10 20 3, mkSeg .down 10 20 4,
   mkSeg .up 10 20 5, mkSeg .down 10 20 6, mkSeg .up 10 20 7, mkSeg .down 10 20 8, mkSeg .up 10 20 9]
def w9dSteps : List (Seg Int) :=
  [mkSeg .up 0 1 0, mkSeg .down 10 20 1, mkSeg .up 10 20 2, mkSeg .down 10 20 3]
def w10aSteps : List (Seg Int) :=
  [mkSeg .up 10 20 0, mkSeg .down 10 20 1, mkSeg .up 10 20 2, mkSeg .down 10 20 3,
   mkSeg .up 30 40 4, mkSeg .down 30 40 5, mkSeg .up 30 40 6, mkSeg .down 50 60 7]
def w11aSteps : List (Seg Int) :=
  [mkSeg .up 10 20 0, mkSeg .down 10 20 1, mkSeg .up 10 20 2, mkSeg .down 0 10 3, mkSeg .up 0 10 4,
   mkSeg .down 0 10 5, mkSeg .up 20 30 6, mkSeg .down 20 30 7, mkSeg .up 20 30 8]
def w11bSteps : List (Seg Int) :=
  [mkSeg .up 0 5 0, mkSeg .down 10 20 1, mkSeg .up 10 20 2, mkSeg .down 10 20 3,
   mkSeg .up 25 30 4, mkSeg .down 26 30 5]
def w11cSteps : List (Seg Int) :=
  [mkSeg .up 10 20 0, mkSeg .down 10 20 1, mkSeg .up 10 20 2, mkSeg .down 0 5 3]
def w11dSteps : List (Seg Int) :=
  [mkSeg .down 0 20 0, mkSeg .up 10 20 1, mkSeg .down 10 20 2, mkSeg .up 25 35 3,
   mkSeg .down 22 35 4, mkSeg .up 18 30 5, mkSeg .down 18 30 6]
def w17bSingle : List (Seg Int) :=
  [mkSeg .up 10 20 0, mkSeg .down 10 20 1, mkSeg .up 10 20 2, mkSeg .down 2 15 3]
def w17bPrior : List (Seg Int) :=
  [mkSeg .down 50 60 0, mkSeg .up 40 50 1, mkSeg .down 40 50 2, mkSeg .up 40 50 3, mkSeg .down 20 40 4,
   mkSeg .up 10 25 5, mkSeg .down 5 20 6, mkSeg .up 10 20 7, mkSeg .down 2 20 8, mkSeg .up 2 15 9,
   mkSeg .down 11 15 10]
def w19aSteps : List (Seg Int) :=
  [mkSeg .down 10 30 0, mkSeg .up 10 20 1, mkSeg .down 5 20 2, mkSeg .up 5 8 3]
def w19bSteps : List (Seg Int) :=
  [mkSeg .up 0 20 0, mkSeg .down 10 20 1, mkSeg .up 10 25 2, mkSeg .down 22 25 3]
def w20aSteps : List (Seg Int) :=
  [mkSeg .down 0 5 0, mkSeg .up 10 20 1, mkSeg .down 10 20 2, mkSeg .up 10 20 3, mkSeg .down 8 15 4]
def w17aSteps : List (Seg Int) :=
  [mkSeg .up 40 50 0, mkSeg .down 40 50 1, mkSeg .up 40 50 2, mkSeg .down 20 40 3, mkSeg .up 10 25 4,
   mkSeg .down 5 20 5, mkSeg .up 10 20 6, mkSeg .down 8 20 7, mkSeg .up 8 15 8, mkSeg .down 11 15 9]
def w17sellSteps : List (Seg Int) :=
  [mkSeg .down 10 20 0, mkSeg .up 10 20 1, mkSeg .down 10 20 2, mkSeg .up 20 40 3, mkSeg .down 35 50 4,
   mkSeg .up 40 55 5, mkSeg .down 40 50 6, mkSeg .up 40 52 7, mkSeg .down 45 52 8, mkSeg .up 45 49 9]
def w18Steps : List (Seg Int) :=
  [mkSeg .up 40 50 0, mkSeg .down 40 50 1, mkSeg .up 40 50 2, mkSeg .down 20 40 3, mkSeg .up 10 25 4,
   mkSeg .down 5 20 5, mkSeg .up 10 20 6, mkSeg .down 3 20 7, mkSeg .up 3 28 8, mkSeg .down 20 28 9]
def q029 : List (Seg Int) :=
  [mkSeg .down 10 20 0, mkSeg .up 10 20 1, mkSeg .down 10 20 2, mkSeg .up 10 30 3,
   mkSeg .down 22 30 4, mkSeg .up 22 29 5]
def q040 : List (Seg Int) :=
  [mkSeg .down 10 20 0, mkSeg .up 10 20 1, mkSeg .down 10 20 2, mkSeg .up 10 30 3,
   mkSeg .down 22 30 4, mkSeg .up 22 40 5]
def q129 : List (Seg Int) :=
  [mkSeg .down 10 20 0, mkSeg .up 10 20 1, mkSeg .down 10 20 2, mkSeg .up 25 30 3,
   mkSeg .down 26 30 4, mkSeg .up 26 29 5]
def q140 : List (Seg Int) :=
  [mkSeg .down 10 20 0, mkSeg .up 10 20 1, mkSeg .down 10 20 2, mkSeg .up 25 30 3,
   mkSeg .down 26 30 4, mkSeg .up 26 40 5]
def phaseSeq : List (Seg Int) :=
  [mkSeg .down 0 5 0, mkSeg .up 10 20 1, mkSeg .down 10 20 2, mkSeg .up 10 20 3,
   mkSeg .down 30 40 4, mkSeg .up 30 40 5, mkSeg .down 30 40 6]
def sellTouch : List (Seg Int) :=
  [mkSeg .up 30 35 0, mkSeg .down 10 20 1, mkSeg .up 10 20 2, mkSeg .down 10 20 3, mkSeg .up 15 22 4]
def bounceSteps : List (Seg Int) := w20aSteps ++ [mkSeg .up 8 18 5]
def gapBounceSteps : List (Seg Int) := w20aSteps ++ [mkSeg .up 9 18 5]

def readAt (h : List Nat) (i : Nat) : Option Nat :=
  if i = 0 then (if h.contains 2 then none else some 10) else if i = 1 then some 20 else none

/-- 来源票 #2320，历史见证 W1（原历史定理 `w1_revision_count`，独审原名 `w1`）。
在前缀 `[0, 1]` 追加 `[2]` 后，稳定地址 `0` 的读值被撤回、地址 `1` 保持不变，
主干 `RevisionCount.measure` 取值为 `⟨1, some 0⟩`。 -/
theorem w1_revision_count :
    RevisionCount.measure [0, 1] [2] [0, 1] (by decide) (fun _ => 0) readAt = ⟨1, some 0⟩ := by
  decide

/-- 来源票 #2320，历史见证 W4（原历史定理 `w4_empty_direction`，独审原名 `w4mirror`）。
主干 `dualAltSeq` 作用在空 `AltSeq` 上仍返回空列表 `[]`。 -/
theorem w4_empty_direction : (dualAltSeq emptySeq).items = [] := by
  decide

/-- 来源票 #2320，历史见证 W4（原历史定理 `w4_astra_empty_unique`，独审原名 `w4unique`）。
任意 `items = []` 的 `AltSeq Int` 与 `emptySeq` 相等。 -/
theorem w4_empty_unique (x : AltSeq Int) (h : x.items = []) : x = emptySeq := by
  cases x
  cases h
  rfl

/-- 来源票 #2320，历史见证 W5a（原历史定理 `w5a_non_extremal_joint`，独审原名 `w5a`）。
段列 `zigPair` 中第 0 段极值终点 `10` 与第 1 段极值起点 `8` 不相等。 -/
theorem w5a_non_extremal_joint :
    (zigPair[0]?.map Seg.zigEnd) ≠ (zigPair[1]?.map Seg.zigStart) := by
  decide

/-- 单段 `[0, 10]` 向上构成的 `Zigzag Int`。 -/
def singleZig : Zigzag Int := ⟨⟨zigSingle, by decide⟩, by decide⟩

/-- 来源票 #2320，历史见证 W5b（原历史定理 `w5b_astra_unique_lift`，独审原名 `w5b`）。
在单段 `(0, 10)` 上，投影 `toAltSeq` 相等推出 `Zigzag` 相等（主干一般结论已有 `Zigzag.toAltSeq_injective`）。 -/
theorem w5b_unique_lift (z : Zigzag Int) (h : z.toAltSeq = singleZig.toAltSeq) : z = singleZig := by
  cases z
  cases h
  rfl

/-- 来源票 #2320，历史见证 W7（原历史定理 `w7_empty_and_reversed_blocks`，独审原名 `w7`）。
空跨度 `[(3, 3)]` 与倒序区间 `[(1, 4), (3, 2)]` 在主干 `Laminar` 下均为假。 -/
theorem w7_empty_and_reversed_blocks : ¬ Laminar [(3, 3)] ∧ ¬ Laminar [(1, 4), (3, 2)] := by
  decide

/-- 来源票 #2320，历史见证 W8a（原历史定理 `w8a_continuous_buy`，独审原名 `w8a`）。
在五段连续买例 `w8aSteps` 上，三段种子 `[0, 3)` 对第 3、4 段满足 `thirdBuyEvent`，
计入连续离开段的四段覆盖 `[0, 4)` 满足 `destroyed = true`。 -/
theorem w8a_continuous_buy :
    ((Center.window? w8aSteps 0 3).any fun z => decide (z.thirdBuyEvent w8aSteps[3] w8aSteps[4])) = true ∧
    ((Center.window? w8aSteps 0 4).any fun z => z.destroyed w8aSteps) = true := by
  decide

/-- 来源票 #2320，历史见证 W8b（原历史定理 `w8b_continuous_sell`，独审原名 `w8b`）。
在五段连续卖例 `w8bSteps` 上，三段种子 `[0, 3)` 对第 3、4 段满足 `thirdSellEvent`，
计入连续离开段的四段覆盖 `[0, 4)` 满足 `destroyed = true`。 -/
theorem w8b_continuous_sell :
    ((Center.window? w8bSteps 0 3).any fun z => decide (z.thirdSellEvent w8bSteps[3] w8bSteps[4])) = true ∧
    ((Center.window? w8bSteps 0 4).any fun z => z.destroyed w8bSteps) = true := by
  decide

/-- 来源票 #2320，历史见证 W9b（原历史定理 `w9b_seeded_prefix_stability`，独审原名 `w9b`）。
在 `seededRule` 下，三段前缀 `[0, 3)` 得 `rank = some 0` 且 `confirmed = false`；
延拓至九段 `w9bNine` 后，该三段块不再占优（`preferred = false`）。 -/
theorem w9b_seeded_prefix_stability :
    seededRule.rank 0 (w9bNine.take 3) [] 0 3 = some 0 ∧
    seededRule.confirmed 0 (w9bNine.take 3) [] 0 3 = false ∧
    seededRule.preferred 0 w9bNine [] 0 3 = false := by
  decide

/-- 来源票 #2320，历史见证 W9c（原历史定理 `w9c_extension_count_not_block_length`，独审原名 `w9c`）。
独立进入段档（`entry := .requireEntry`）在十段块 `w9cSteps` 上 `rank = some 2`，
块内单核延伸不超过 9（`blockExtWithin 9 = true`），而块总长不超过 9 为假（`BlockLengthBounded = false`）。 -/
theorem w9c_extension_count_not_block_length :
    (carryNineRule { defaultParams with entry := .requireEntry }).rank 0 w9cSteps [] 0 10 = some 2 ∧
    blockExtWithin 9 w9cSteps = true ∧
    BlockLengthBounded (carryNineRule { defaultParams with entry := .requireEntry }) 9 0 w9cSteps [] 0 = false := by
  decide

/-- 来源票 #2320，历史见证 W9d（原历史定理 `w9d_later_seed_breaks_tail_monotonicity`，独审原名 `w9d`）。
本模块的 `sameRule0`（即主干的 `sameLevelRule 0 noCapRule`）在 `w9dSteps` 切点 `[0]` 上满足 `DeterministicBlocks = true`。 -/
theorem w9d_deterministic_blocks : DeterministicBlocks sameRule0 0 w9dSteps [0] = true := by
  decide

/-- 来源票 #2320，历史见证 W9d（原历史定理 `w9d_refutes_opus_tail_exhaust`，独审原名 `w9dTail`）。
在 `w9dSteps` 上，`sameRule0` 从起点 `0` 无合法块尾（`isEmpty = true`），从起点 `1` 有合法块尾（`isEmpty = false`）。 -/
theorem w9d_tail_nonmonotonic :
    (sameRule0.ends 0 w9dSteps [] 0).isEmpty = true ∧
    (sameRule0.ends 0 w9dSteps [] 1).isEmpty = false := by
  decide

/-- `w10aSteps` 对应的底层 `Stage`。 -/
def w10aBottom : Stage Int := Stage.bottom (⟨w10aSteps, by decide⟩ : AltSeq Int)

/-- 来源票 #2320，历史见证 W10a（原历史定理 `w10a_even_block_before_another`，独审原名 `w10a`）。
在 `w10aSteps` 上沿切点 `[0, 4, 7]` 按 `.firstSegment` 升层，上层两段方向均为 `.up`。
此处陈述几何升层结果，不表示 `[0, 4, 7]` 满足 `noCapRule` 合法性（见 `w10a_nocap_rule_ranks`）。 -/
theorem w10a_even_block_before_another :
    ((w10aBottom.ascend .firstSegment [0, 4, 7]).map (fun p => p.2.items.map Seg.dir)) = some [.up, .up] := by
  decide

/-- 来源票 #2320，历史见证 W10b（原历史定理 `w10b_legal_nonpreferred_seed_split`，独审原名 `w10b`）。
在 `w9bNine` 上，`seededRule` 对三段分法的三块均给 `some 0`，首三段不占优而九段整块占优。 -/
theorem w10b_legal_nonpreferred_seed_split :
    seededRule.rank 0 w9bNine [] 0 3 = some 0 ∧
    seededRule.preferred 0 w9bNine [] 0 3 = false ∧
    seededRule.preferred 0 w9bNine [] 0 9 = true ∧
    seededRule.rank 0 w9bNine [0] 3 6 = some 0 ∧
    seededRule.rank 0 w9bNine [3, 0] 6 9 = some 0 := by
  decide

/-- 来源票 #2320，历史见证 W11a（原历史定理 `w11a_nine_with_disjoint_hulls`，独审原名 `w11a`）。
在 `w11aSteps` 上 `nineAt = false`（三凸包无公共交，不构成升级），默认档 `carryRule` 仍以 `some 0` 封顶且 `confirmed = true`。 -/
theorem w11a_nine_with_disjoint_hulls :
    nineAt w11aSteps 0 = false ∧
    carryRule.rank 0 w11aSteps [] 0 9 = some 0 ∧
    carryRule.confirmed 0 w11aSteps [] 0 9 = true := by
  decide

/-- 来源票 #2320，历史见证 W11b（原历史定理 `w11b_non_seed_lead`，独审原名 `w11b`）。
在 `w11bSteps` 上首核下标为 `some 1`，默认档 `carryRule` 对带前导块 `[0, 4)` 给 `some 0`。 -/
theorem w11b_non_seed_lead :
    firstSeedFrom w11bSteps 0 = some 1 ∧ carryRule.rank 0 w11bSteps [] 0 4 = some 0 := by
  decide

/-- 来源票 #2320，历史见证 W11c（原历史定理 `w11c_core_break_without_retest`，独审原名 `w11c`）。
在单段脱核无回试输入 `w11cSteps` 上，默认档 `carryRule` 对 `[0, 3)` 给 `some 0`。 -/
theorem w11c_core_break_without_retest : carryRule.rank 0 w11cSteps [] 0 3 = some 0 := by
  decide

/-- 来源票 #2320，历史见证 W11d（原历史定理 `w11d_gap_pullback_upgrades`，独审原名 `w11d`）。
在跳空回拉输入 `w11dSteps` 上，默认档 `carryRule` 对 `[0, 7)` 给升级首选 `some 2`。 -/
theorem w11d_gap_pullback_upgrades : carryRule.rank 0 w11dSteps [] 0 7 = some 2 := by
  decide

/-- 来源票 #2320，历史见证 W14a（原历史定理 `w14a_continuous_leave`，独审原名 `w14a`）。
连续离开例在推进高点为 `40`（`q040`）时 `TrendFormingProspect = true`，在 `29`（`q029`）时为 `false`。 -/
theorem w14a_continuous_leave :
    ((Center.window? q040 0 4).any fun z => TrendFormingProspect q040 [z] .up 6) = true ∧
    ((Center.window? q029 0 4).any fun z => TrendFormingProspect q029 [z] .up 6) = false := by
  decide

/-- 来源票 #2320，历史见证 W14b（原历史定理 `w14b_gap_leave_requires_progress`，独审原名 `w14b`）。
跳空离开例在推进高点为 `40`（`q140`）时 `TrendFormingProspect = true`，在 `29`（`q129`）时为 `false`。 -/
theorem w14b_gap_leave_requires_progress :
    ((Center.window? q140 0 3).any fun z => TrendFormingProspect q140 [z] .up 6) = true ∧
    ((Center.window? q129 0 3).any fun z => TrendFormingProspect q129 [z] .up 6) = false := by
  decide

def w17aDz0 : Center Int := (Center.window? w17aSteps 0 3).get (by decide)
def w17aDz4 : Center Int := (Center.window? w17aSteps 4 7).get (by decide)
def w17aDF : Finished w17aSteps := ⟨0, 8, by decide, [w17aDz0, w17aDz4], by decide, by decide, by decide⟩
def w17aDL : StageLedger (permitStop 8) 1 w17aSteps [0, 8] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w17aSteps[i.val]
  legal := by decide
  completed := [w17aDF]
  aligned := by decide
  centers := [w17aDz0, w17aDz4]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 8
  originBounded := by decide
def w17aDecomp : Decomposition Int :=
  ⟨1, permitStop 8, w17aSteps, [0, 8], w17aDL, segDirAt w17aSteps, by intros; rfl⟩

/-- 来源票 #2320，历史见证 W17a（原历史定理 `w17a_core_vs_hull_buy`，独审原名 `w17aPoint`）。
在两中枢买侧分解 `w17aDecomp` 与恒真力度回调下，`isFirstBuy` 在切点 `8` 为真，`isSecondBuy` 在切点 `10` 为真。 -/
theorem w17a_core_vs_hull_buy :
    isFirstBuy w17aDecomp alwaysTrueJudge 8 = true ∧
    isSecondBuy w17aDecomp alwaysTrueJudge 10 = true := by
  decide

def w17sellDz0 : Center Int := (Center.window? w17sellSteps 0 3).get (by decide)
def w17sellDz4 : Center Int := (Center.window? w17sellSteps 4 7).get (by decide)
def w17sellDF : Finished w17sellSteps :=
  ⟨0, 8, by decide, [w17sellDz0, w17sellDz4], by decide, by decide, by decide⟩
def w17sellDL : StageLedger (permitStop 8) 1 w17sellSteps [0, 8] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w17sellSteps[i.val]
  legal := by decide
  completed := [w17sellDF]
  aligned := by decide
  centers := [w17sellDz0, w17sellDz4]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 8
  originBounded := by decide
def w17sellDecomp : Decomposition Int :=
  ⟨1, permitStop 8, w17sellSteps, [0, 8], w17sellDL, segDirAt w17sellSteps, by intros; rfl⟩

/-- 来源票 #2320，历史见证 W17a 卖侧镜像（原历史定理 `w17a_core_vs_hull_sell`，独审原名 `w17sellPoint`）。
在对买侧价格作 `x ↦ 60 - x` 后的卖侧分解 `w17sellDecomp` 上，`isFirstSell` 在切点 `8` 为真，`isSecondSell` 在切点 `10` 为真。 -/
theorem w17a_core_vs_hull_sell :
    isFirstSell w17sellDecomp alwaysTrueJudge 8 = true ∧
    isSecondSell w17sellDecomp alwaysTrueJudge 10 = true := by
  decide

def w18Dz0 : Center Int := (Center.window? w18Steps 0 3).get (by decide)
def w18Dz4 : Center Int := (Center.window? w18Steps 4 7).get (by decide)
def w18DF : Finished w18Steps := ⟨0, 8, by decide, [w18Dz0, w18Dz4], by decide, by decide, by decide⟩
def w18DL : StageLedger (permitStop 8) 1 w18Steps [0, 8] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w18Steps[i.val]
  legal := by decide
  completed := [w18DF]
  aligned := by decide
  centers := [w18Dz0, w18Dz4]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 8
  originBounded := by decide
def w18Decomp : Decomposition Int :=
  ⟨1, permitStop 8, w18Steps, [0, 8], w18DL, segDirAt w18Steps, by intros; rfl⟩

/-- 来源票 #2320，历史见证 W18（原历史定理 `w18_touch_zg_is_not_merged`，独审原名 `w18Point`）。
在回试触及 `ZG` 的分解 `w18Decomp` 上，一买（切点 `8`）与二买（切点 `10`）均成立，
二买强度 `secondStrength?` 为 `some .intermediate` 而非 `.strongest`。 -/
theorem w18_touch_zg_is_not_merged :
    isFirstBuy w18Decomp alwaysTrueJudge 8 = true ∧
    isSecondBuy w18Decomp alwaysTrueJudge 10 = true ∧
    secondStrength? w18Decomp alwaysTrueJudge .up 10 = some .intermediate := by
  decide

def singz0 : Center Int := (Center.window? w17bSingle 0 3).get (by decide)
def singF : Finished w17bSingle := ⟨0, 4, by decide, [singz0], by decide, by decide, by decide⟩
def singL : StageLedger (permitStop 4) 1 w17bSingle [0, 4] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w17bSingle[i.val]
  legal := by decide
  completed := [singF]
  aligned := by decide
  centers := [singz0]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def singDecomp : Decomposition Int :=
  ⟨1, permitStop 4, w17bSingle, [0, 4], singL, segDirAt w17bSingle, by intros; rfl⟩

/-- 来源票 #2320，历史见证 W17b（原历史定理 `w17b_fabricated_prev_and_underflow`，独审原名 `w17bFake`）。
单中枢账本 `singF` 的 `classifyTrend` 为 `some .consolidation`，`isFirstBuy` 在切点 `4` 为假。 -/
theorem w17b_fabricated_prev_and_underflow :
    classifyTrend singF = some .consolidation ∧ isFirstBuy singDecomp alwaysTrueJudge 4 = false := by
  decide

def priorDz1 : Center Int := (Center.window? w17bPrior 1 4).get (by decide)
def priorDz5 : Center Int := (Center.window? w17bPrior 5 8).get (by decide)
def priorDF : Finished w17bPrior :=
  ⟨0, 9, by decide, [priorDz1, priorDz5], by decide, by decide, by decide⟩
def priorDL : StageLedger (permitStop 9) 1 w17bPrior [0, 9] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w17bPrior[i.val]
  legal := by decide
  completed := [priorDF]
  aligned := by decide
  centers := [priorDz1, priorDz5]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 9
  originBounded := by decide
def priorDecomp : Decomposition Int :=
  ⟨1, permitStop 9, w17bPrior, [0, 9], priorDL, segDirAt w17bPrior, by intros; rfl⟩

/-- 来源票 #2320，历史见证 W17b（原历史定理 `w17b_prior_before_first_center`，独审原名 `w17bPriorGate`）。
在 `priorDecomp` 上，仅对首中枢之前的段对 `(0, 8)` 返回真的力度判定不能触发切点 `9` 的一买；
仅对两枢间连接段与离开段 `(4, 8)` 返回真时触发一买。 -/
theorem w17b_prior_before_first_center :
    isFirstBuy priorDecomp (fun _ _ i j => decide (i = 0 ∧ j = 8)) 9 = false ∧
    isFirstBuy priorDecomp (fun _ _ i j => decide (i = 4 ∧ j = 8)) 9 = true := by
  decide

def w19a0z0 : Center Int := (Center.window? w19aSteps 0 3).get (by decide)
def w19a0L : StageLedger (permitStop 0) 0 w19aSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w19aSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [w19a0z0]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def w19a0 : Decomposition Int :=
  ⟨0, permitStop 0, w19aSteps, [0], w19a0L, segDirAt w19aSteps, by intros; rfl⟩

def w19a1z0 : Center Int := (Center.window? w19aSteps 0 3).get (by decide)
def w19a1L : StageLedger (permitStop 0) 1 w19aSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w19aSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [w19a1z0]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def w19a1 : Decomposition Int :=
  ⟨1, permitStop 0, w19aSteps, [0], w19a1L, segDirAt w19aSteps, by intros; rfl⟩

/-- 来源票 #2320，历史见证 W19a（原历史定理 `w19a_third_segment_is_leave`，独审原名 `w19a`）。
原四段放宽已被 B-11 改回五段门；此处断言的是主干现行取值：
四段卖例 `w19aSteps` 上 `thirdShapeAt .down` 在位置 `2` 为真，而深度 1 正式三卖与深度 0 类三卖在切点 `4` 均为假。 -/
theorem w19a_third_segment_is_leave_current :
    isThirdSell w19a1 4 = false ∧
    isPseudoThirdSell w19a0 4 = false ∧
    w19a0z0.thirdShapeAt .down w19aSteps 2 = true := by
  decide

def w19b0z0 : Center Int := (Center.window? w19bSteps 0 3).get (by decide)
def w19b0L : StageLedger (permitStop 0) 0 w19bSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w19bSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [w19b0z0]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def w19b0 : Decomposition Int :=
  ⟨0, permitStop 0, w19bSteps, [0], w19b0L, segDirAt w19bSteps, by intros; rfl⟩

def w19b1z0 : Center Int := (Center.window? w19bSteps 0 3).get (by decide)
def w19b1L : StageLedger (permitStop 0) 1 w19bSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w19bSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [w19b1z0]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def w19b1 : Decomposition Int :=
  ⟨1, permitStop 0, w19bSteps, [0], w19b1L, segDirAt w19bSteps, by intros; rfl⟩

/-- 来源票 #2320，历史见证 W19b（原历史定理 `w19b_third_segment_leaves_up`，独审原名 `w19b`）。
原四段放宽已被 B-11 改回五段门；此处断言的是主干现行取值：
四段买例 `w19bSteps` 上 `thirdShapeAt .up` 在位置 `2` 为真，而深度 1 正式三买与深度 0 类三买在切点 `4` 均为假。 -/
theorem w19b_third_segment_leaves_up_current :
    isThirdBuy w19b1 4 = false ∧
    isPseudoThirdBuy w19b0 4 = false ∧
    w19b0z0.thirdShapeAt .up w19bSteps 2 = true := by
  decide

def w19c3z0 : Center Int := (Center.window? w8aSteps 0 3).get (by decide)
def w19c3L : StageLedger (permitStop 0) 0 w8aSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w8aSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [w19c3z0]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def w19c3 : Decomposition Int :=
  ⟨0, permitStop 0, w8aSteps, [0], w19c3L, segDirAt w8aSteps, by intros; rfl⟩

def w19c4z0 : Center Int := (Center.window? w8aSteps 0 4).get (by decide)
def w19c4L : StageLedger (permitStop 0) 0 w8aSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w8aSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [w19c4z0]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def w19c4 : Decomposition Int :=
  ⟨0, permitStop 0, w8aSteps, [0], w19c4L, segDirAt w8aSteps, by intros; rfl⟩

/-- 来源票 #2320，历史见证 W19c（原历史定理 `w19c_depth_zero_routes_to_pseudo`，独审原名 `w19c`）。
在 `w8aSteps` 深度 0 上，账本中枢覆盖为 `[0, 3)` 时正式三买与类三买均为假；
账本中枢覆盖为 `[0, 4)` 时正式三买为假、类三买为真。 -/
theorem w19c_depth_zero_routes_to_pseudo :
    isThirdBuy w19c3 5 = false ∧
    isPseudoThirdBuy w19c3 5 = false ∧
    isThirdBuy w19c4 5 = false ∧
    isPseudoThirdBuy w19c4 5 = true := by
  decide

def touchz1 : Center Int := (Center.window? w20aSteps 1 5).get (by decide)
def touchL : StageLedger (permitStop 0) 0 w20aSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg w20aSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [touchz1]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def touchDecomp : Decomposition Int :=
  ⟨0, permitStop 0, w20aSteps, [0], touchL, segDirAt w20aSteps, by intros; rfl⟩

def reversalz1 : Center Int := (Center.window? bounceSteps 1 5).get (by decide)
def reversalL : StageLedger (permitStop 0) 0 bounceSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg bounceSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [reversalz1]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide
def reversalDecomp : Decomposition Int :=
  ⟨0, permitStop 0, bounceSteps, [0], reversalL, segDirAt bounceSteps, by intros; rfl⟩

def gapRevz1 : Center Int := (Center.window? gapBounceSteps 1 5).get (by decide)
def gapRevL : StageLedger (permitStop 0) 0 gapBounceSteps [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg gapBounceSteps[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [gapRevz1]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 1
  originBounded := by decide
def gapRevDecomp : Decomposition Int :=
  ⟨0, permitStop 0, gapBounceSteps, [0], gapRevL, segDirAt gapBounceSteps, by intros; rfl⟩

def touchSellz1 : Center Int := (Center.window? sellTouch 1 5).get (by decide)
def touchSellL : StageLedger (permitStop 0) 0 sellTouch [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg sellTouch[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [touchSellz1]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 1
  originBounded := by decide
def touchSellDecomp : Decomposition Int :=
  ⟨0, permitStop 0, sellTouch, [0], touchSellL, segDirAt sellTouch, by intros; rfl⟩

/-- 来源票 #2320，历史见证 W20a（原历史定理 `w20a_oscillation_waits_for_reversal`，独审原名 `w20a`）。
在 `touchDecomp`（无后继段）上在线震荡买为真、确认震荡买为假；
补入 `(8, 18)` 向上后继段得 `reversalDecomp` 后，确认震荡买为真。 -/
theorem w20a_oscillation_waits_for_reversal :
    isOscillationBuy touchDecomp 5 = true ∧
    isConfirmedOscillationBuy touchDecomp 5 = false ∧
    isConfirmedOscillationBuy reversalDecomp 5 = true := by
  decide

/-- 来源票 #2320，历史见证 W20b（对撞报告 428 行，独审原名 `w20b`）。
在 `8` 跳至 `9` 的向上后继反转输入 `gapRevDecomp` 上，在线与确认震荡买均为真（确认版不要求两段端价相等）。 -/
theorem w20b_gap_reversal_confirmed :
    isOscillationBuy gapRevDecomp 5 = true ∧ isConfirmedOscillationBuy gapRevDecomp 5 = true := by
  decide

/-- 来源票 #2320，历史见证 W20c（对撞报告 429 行，独审原名 `w20c`）。
在无后继段的卖侧触边输入 `touchSellDecomp` 上，在线震荡卖为真、确认震荡卖为假。 -/
theorem w20c_sell_touch_unconfirmed :
    isOscillationSell touchSellDecomp 5 = true ∧ isConfirmedOscillationSell touchSellDecomp 5 = false := by
  decide

/-- 来源票 #2320，历史见证 W2（对撞报告 271 至 276 行，独审原名 `w2`）。
对 `f xs = min xs.length 2`，有限样本 `[[], [0], [1]]` 在 `sampleCandidatesOn` 下去重得 `[0, 1]`，
而尾 `[0, 0]` 可达值 `2`。 -/
theorem w2_sample_candidates :
    sampleCandidatesOn (fun _ => true) (fun (xs : List Nat) => min xs.length 2) [] [[], [0], [1]] = [0, 1] ∧
    min ([0, 0] : List Nat).length 2 = 2 := by
  decide

/-- 来源票 #2320，历史见证 W2 精确像（对撞报告 271 至 276 行，独审原名 `w2exact`）。
任意满足 `PendingCandidates (fun xs => min xs.length 2) [] (fun _ => True)` 的对象 `x`，
经 `x.exactImage` 均含候选值 `2`。 -/
theorem w2_exact_image_contains_two
    (x : PendingCandidates (fun (xs : List Nat) => min xs.length 2) [] (fun _ => True)) :
    2 ∈ x.values :=
  (x.exactImage _).mpr ⟨[0, 0], trivial, by decide⟩

/-- 来源票 #2320，历史见证 W3（对撞报告 278 至 283 行，独审原名 `w3`）。
区间 `[10, 20]` 与 `[20, 30]` 经 `SmallModel.compress` 压缩为 `[(0, 1), (1, 2)]`。 -/
theorem w3_small_model_compress :
    ((SmallModel.compress ([⟨10, 20, by decide⟩, ⟨20, 30, by decide⟩] : List (Bar Int))).cells.map
      (fun b => (b.lo.val, b.hi.val))) = [(0, 1), (1, 2)] := by
  decide

def w6Row : CutChain 6 := ⟨[2, 5], by decide, by decide, by decide⟩
def w6Nested : NestedCuts 6 := ⟨[w6Row, w6Row], by decide⟩

/-- 来源票 #2320，历史见证 W6（对撞报告 298 至 303 行，独审原名 `w6`）。
长度 6 上的切点链 `[2, 5]` 合法且两行可嵌套，但 `anchoredZero` 为假。 -/
theorem w6_non_zero_anchored_nested : ¬ w6Row.anchoredZero ∧ w6Nested.rows.length = 2 := by
  decide

/-- 来源票 #2320，历史见证 W6 非空性（对撞报告 298 至 303 行，独审原名 `w6empty`）。
任意 `CutChain 6` 的切点表非空。 -/
theorem w6_cutchain_nonempty (c : CutChain 6) : c.marks ≠ [] := c.nonempty

/-- 来源票 #2320，历史见证 W9a（对撞报告 324 行，独审原名 `w9a`）。
对单段 `[10, 20]` 越界查询 `BlockRule.coarsen _ 0 5 .firstSegment` 返回 `none`。 -/
theorem w9a_coarsen_out_of_bounds :
    BlockRule.coarsen [mkSeg .up 10 20 0] 0 5 .firstSegment = none := by
  decide

def w12Upper : List (Seg Int) :=
  (((Stage.bottom (⟨w9bNine, by decide⟩ : AltSeq Int)).ascend .firstSegment [0, 3, 6, 9]).get (by decide)).2.items

/-- 来源票 #2320，历史见证 W12（对撞报告 362 至 366 行，独审原名 `w12`）。
在九段同区间 `w9bNine` 上，`sameRule0`（目标 0）在上一层返回 `none`；
`sameLevelRule 1 seededRule` 在第 0 层对 `[0, 9)` 返回 `some 2`，在粗化后的第 1 层 `w12Upper` 上对 `[0, 3)` 返回 `some 0`。
后两项是两个独立的 `rank` 查询，不代表同一座规范塔轨迹。 -/
theorem w12_same_level_depth_dispatch :
    sameRule0.rank 1 w12Upper [] 0 3 = none ∧
    (sameLevelRule 1 seededRule).rank 0 w9bNine [] 0 9 = some 2 ∧
    (sameLevelRule 1 seededRule).rank 1 w12Upper [] 0 3 = some 0 := by
  decide

/-- 来源票 #2320，历史见证 W13（对撞报告 368 至 373 行，独审原名 `w13`）。
`noCapRule` 在五段连续破坏例 `w8bSteps` 上对 `[0, 4)` 给 `some 0`，在四段无回试例 `w11cSteps` 上对 `[0, 3)` 给 `none`。 -/
theorem w13_nocap_continuous_vs_unretested :
    noCapRule.rank 0 w8bSteps [] 0 4 = some 0 ∧ noCapRule.rank 0 w11cSteps [] 0 3 = none := by
  decide

def phaseDz1 : Center Int := (Center.window? phaseSeq 1 4).get (by decide)
def phaseDz4 : Center Int := (Center.window? phaseSeq 4 7).get (by decide)
def phaseDL : StageLedger (permitStop 0) 0 phaseSeq [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg phaseSeq[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [phaseDz1, phaseDz4]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 1
  originBounded := by decide
def phaseDecomp : Decomposition Int :=
  ⟨0, permitStop 0, phaseSeq, [0], phaseDL, segDirAt phaseSeq, by intros; rfl⟩

/-- 来源票 #2320，历史见证 W15（对撞报告 382 至 387 行，独审原名 `w15`）。
七段双枢分解 `phaseDecomp`（`origin = 1`）在切点 `7` 处于 `.oscillation`，在切点 `8` 与 `0` 返回 `none`。 -/
theorem w15_phase_at_boundaries :
    phaseAt phaseDecomp 7 = some .oscillation ∧
    phaseAt phaseDecomp 8 = none ∧
    phaseAt phaseDecomp 0 = none := by
  decide

def refZone : Bar Int := ⟨10, 20, by decide⟩

def breakoutTest (gap actual : Bool) (xs : List (Seg Int)) (p : Int × Int) : Bool :=
  BreakoutRetest .up refZone xs 2 (fun _ => some p) gap actual

def twoGapSteps : List (Seg Int) := [mkSeg .up 22 30 0, mkSeg .down 25 30 1]
def wickSeg : Seg Int := ⟨.up, ⟨15, 30, by decide⟩, ⟨0, 0, le_rfl⟩, 15, 18, by decide, by decide⟩
def twoWickSteps : List (Seg Int) := [wickSeg, mkSeg .down 25 30 1]

/-- 来源票 #2320，历史见证 W16（对撞报告 389 至 393 行，独审原名 `w16`）。
无触界前段的两段跳空例 `twoGapSteps` 在 `BreakoutRetest` 四种开关组合下均为假；
带长影线 `(15, 18)` 收束、极高 `30` 的刺破例 `twoWickSteps` 在固定 `allowGapLeave = true` 下，`useExitEndpoint = true` 时为假，改为 `false` 时为真。 -/
theorem w16_breakout_retest_switches :
    ([false, true].all fun gap => [false, true].all fun act => !(breakoutTest gap act twoGapSteps (22, 30))) = true ∧
    breakoutTest true true twoWickSteps (15, 18) = false ∧
    breakoutTest true false twoWickSteps (15, 18) = true := by
  decide

def reversedEndSeg : Seg Int := ⟨.up, ⟨0, 10, by decide⟩, ⟨0, 0, le_rfl⟩, 9, 1, by decide, by decide⟩
def reversedSingleZig : Zigzag Int := ⟨⟨[reversedEndSeg], by decide⟩, by decide⟩

/-- 来源票 #2320，历史见证 W5b 反向对照（原历史定理 `w5b_opus_two_lifts` 依赖旧稿私有表示，
独审原名 `w5bData`）。主干无旧稿遗忘映射，用原 `(9, 1)` 与 `(0, 10)` 构造的两条 `Zigzag`
在主干现行 `toAltSeq` 下取值不相等。 -/
theorem w5b_opus_two_lifts_reverse_contrast : reversedSingleZig.toAltSeq ≠ singleZig.toAltSeq := by
  decide

/-- 来源票 #2320，历史见证 W8 种子覆盖对照（独审原名 `w8seedOnly`）。
在 `w8aSteps` 与 `w8bSteps` 上，仅取三段种子覆盖 `[0, 3)` 时 `destroyed` 均为 `false`（对照 `w8a_continuous_buy`
与 `w8b_continuous_sell` 中四段覆盖的 `destroyed = true`）。 -/
theorem w8_seed_only_not_destroyed :
    ((Center.window? w8aSteps 0 3).any fun z => z.destroyed w8aSteps) = false ∧
    ((Center.window? w8bSteps 0 3).any fun z => z.destroyed w8bSteps) = false := by
  decide

/-- 来源票 #2320，历史见证 W10a 规则合法性对照（独审原名 `w10aRule`）。
在 `w10aSteps` 上，`noCapRule` 对首块 `[0, 4)` 给 `some 0`，对次块 `[4, 7)` 给 `none`。 -/
theorem w10a_nocap_rule_ranks :
    noCapRule.rank 0 w10aSteps [] 0 4 = some 0 ∧ noCapRule.rank 0 w10aSteps [0] 4 7 = none := by
  decide

end ChanTest.Closeout2320Regressions
