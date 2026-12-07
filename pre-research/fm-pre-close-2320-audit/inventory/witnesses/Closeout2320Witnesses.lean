module

import Chan.Defs.Signal.Points
import Chan.Defs.Level.CarryNine

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal

namespace Closeout2320Witnesses

private def mkSeg (d : Dir) (lo hi en ex : Int) (i : Nat)
    (h1 : lo ≤ hi := by decide)
    (h2 : lo ≤ en ∧ en ≤ hi := by decide)
    (h3 : lo ≤ ex ∧ ex ≤ hi := by decide) : Seg Int :=
  ⟨d, ⟨lo, hi, h1⟩, ⟨i, i, le_rfl⟩, en, ex, h2, h3⟩

/-- 仅用于 F2/F3 构造合法 `StageLedger` 的测试用块规则（允许任意 `[0, 8)` 块）。 -/
private def acceptWholeRule : BlockRule.{0} where
  rank _ xs _ i j := if i < j && j ≤ xs.length then some 0 else none
  confirmed _ _ _ _ _ := true

/-- 构造 8 段下跌趋势序列（用于 F2 与 F3）：
- 中枢 A = [0, 3): 区间 [40, 50]
- 连接段 b = 3: 区间 [20, 40]，真实起止价 (40, 20)（净价严格向下），方向参数 `bDir` 可设 `.down` 或 `.up`（模拟深度 >= 1 的偶数长度下跌块）
- 中枢 B = [4, 7): 核 [10, 20]，Z 段外缘 [5, 25]，满足 `B.zZone.hull.hi = 25 < 40 = A.zZone.hull.lo`
- 离开段 c = 7: 区间 [8, 20]，真实起止价 (20, 8)（`8 < 10 = ZD`） -/
private def trendSteps (bDir : Dir) : List (Seg Int) :=
  [ mkSeg .up   40 50 40 50 0
  , mkSeg .down 40 50 50 40 1
  , mkSeg .up   40 50 40 50 2
  , mkSeg bDir  20 40 40 20 3
  , mkSeg .up   10 25 20 25 4
  , mkSeg .down  5 20 20  5 5
  , mkSeg .up   10 20 10 20 6
  , mkSeg .down  8 20 20  8 7
  ]

private def centerA (bDir : Dir) : Center Int :=
  let s := trendSteps bDir
  ⟨0, s[0]'(by cases bDir <;> decide), s[1]'(by cases bDir <;> decide), s[2]'(by cases bDir <;> decide), [], by cases bDir <;> decide, by cases bDir <;> decide⟩

private def centerB (bDir : Dir) : Center Int :=
  let s := trendSteps bDir
  ⟨4, s[4]'(by cases bDir <;> decide), s[5]'(by cases bDir <;> decide), s[6]'(by cases bDir <;> decide), [], by cases bDir <;> decide, by cases bDir <;> decide⟩

private def finishedTrend (bDir : Dir) : Finished (trendSteps bDir) where
  first := 0
  stop := 8
  bounded := by cases bDir <;> decide
  centers := [centerA bDir, centerB bDir]
  inside := by cases bDir <;> decide
  ordered := by cases bDir <;> decide
  accounted := by cases bDir <;> decide

private def trendLedger (bDir : Dir) :
    StageLedger acceptWholeRule 1 (trendSteps bDir) [0, 8] where
  validMarks := by cases bDir <;> decide
  price i := DirectedEndpoints.fromSeg ((trendSteps bDir)[i.val])
  legal := by cases bDir <;> decide
  completed := [finishedTrend bDir]
  aligned := by cases bDir <;> decide
  centers := [centerA bDir, centerB bDir]
  chronological := by cases bDir <;> decide
  actual := by cases bDir <;> decide
  respectsCuts := by cases bDir <;> decide
  accounts := by cases bDir <;> decide
  origin := 8
  originBounded := by cases bDir <;> decide

private def trivialJudge : StrengthJudge Int := fun _ _ _ _ => true

/-- F2 见证：完全相同的 `depth = 1`、`rule`、`steps`、`marks`、`ledger`，
可分别自由填入 `closingDir? := fun _ => some .down` 与 `fun _ => some .up`，
两个 `Decomposition` 都合法（`closingAtBase` 空真成立），且在同一 `cut = 8` 处把 `isFirstBuy` 从 `true` 翻转为 `false`。 -/
private def f2DecompDown : Decomposition Int where
  depth := 1
  rule := acceptWholeRule
  steps := trendSteps .down
  marks := [0, 8]
  ledger := trendLedger .down
  closingDir? := fun _ => some .down
  closingAtBase := by intro h; cases h

private def f2DecompUp : Decomposition Int where
  depth := 1
  rule := acceptWholeRule
  steps := trendSteps .down
  marks := [0, 8]
  ledger := trendLedger .down
  closingDir? := fun _ => some .up
  closingAtBase := by intro h; cases h

theorem f2_depth1_free_closingDir_flips_firstBuy :
    f2DecompDown.depth = 1 ∧
    f2DecompUp.depth = 1 ∧
    f2DecompDown.steps = f2DecompUp.steps ∧
    f2DecompDown.marks = f2DecompUp.marks ∧
    isFirstBuy f2DecompDown trivialJudge 8 = true ∧
    isFirstBuy f2DecompUp trivialJudge 8 = false := by
  decide

/-- F3 见证：`depth = 1` 下，连接段 `steps[3]` 的净价格方向为 `some .down`（`40 -> 20`）、
收笔方向 `closingDir? 3 = some .down`，但当该连接段为偶数块（起笔方向 `steps[3].dir = .up`）时，
`firstPoint` 第 75 行读 `connector.dir = closing` 而不是 `closingDir?` 或 `priceDir?`，导致 `isFirstBuy = false`；
仅把 `steps[3].dir` 改为 `.down` 后 `isFirstBuy = true`。 -/
private def f3DecompEvenConnector : Decomposition Int where
  depth := 1
  rule := acceptWholeRule
  steps := trendSteps .up
  marks := [0, 8]
  ledger := trendLedger .up
  closingDir? := fun _ => some .down
  closingAtBase := by intro h; cases h

theorem f3_depth1_connector_dir_asymmetry :
    ((trendSteps .up)[3]'(by decide)).priceDir? = some .down ∧
    f3DecompEvenConnector.closingDir? 3 = some .down ∧
    f3DecompEvenConnector.closingDir? 7 = some .down ∧
    isFirstBuy f3DecompEvenConnector trivialJudge 8 = false ∧
    isFirstBuy f2DecompDown trivialJudge 8 = true := by
  decide

/-- F4 见证：在主干真实规则 `carryNineRule CarryNineParams.default` 下：
5 段前缀 `f4Prefix` 在中枢 `[0, 3)` 核 `[10, 20]` 之后，第 3 段 `[10, 30]` 向上离开、第 4 段 `[25, 30]` 向下回抽不触核，
已构成正式向上第三类破坏（`z.thirdBuyAt f4Prefix 3 = true`）。
但 `carryNineRule.default` 对普通块 `[0, 4)` 给 `rank = some 0`、`confirmed = false`（`preferred = true`）；
延拓 3 段形成与前枢波动 `[0, 20]` 重叠的后枢 `[18, 35]` 后，途径二在 `[0, 7)` 给出 `rank = some 2`（`confirmed = true`），
使原普通块 `[0, 4)` 的 `preferred` 翻转为 `false`（证：不取消途径二无界前看就不能让第三类事件确认普通块）。 -/
private def f4Prefix : List (Seg Int) :=
  [ mkSeg .down  0 20 20  0 0
  , mkSeg .up   10 20 10 20 1
  , mkSeg .down 10 20 20 10 2
  , mkSeg .up   10 30 10 30 3
  , mkSeg .down 22 30 30 22 4
  ]

private def f4Extended : List (Seg Int) :=
  f4Prefix ++
  [ mkSeg .up   18 30 22 30 5
  , mkSeg .down 18 30 30 18 6
  ]

private def f4Center : Center Int :=
  ⟨0, f4Prefix[0]'(by decide), f4Prefix[1]'(by decide), f4Prefix[2]'(by decide),
    [f4Prefix[3]'(by decide)], by decide, by decide⟩

theorem f4_ordinary_block_confirmed_false_and_overridden_by_pullback :
    let r := carryNineRule CarryNineParams.default
    f4Center.thirdBuyAt f4Prefix 3 = true ∧
    r.rank 0 f4Prefix [] 0 4 = some 0 ∧
    r.confirmed 0 f4Prefix [] 0 4 = false ∧
    r.preferred 0 f4Prefix [] 0 4 = true ∧
    r.rank 0 f4Extended [] 0 7 = some 2 ∧
    r.confirmed 0 f4Extended [] 0 7 = true ∧
    r.preferred 0 f4Extended [] 0 4 = false := by
  decide

/-- F7 见证：`depth = 1` 震荡阶段下，触边段 `steps[3]`（区间 `[8, 18]`，起止价 `18 -> 8`，
净价向下且收笔方向为 `.down`，触破 `ZD = 10`）若为偶数长度块（起笔方向 `.up`），
主干 `oscillationPoint`（`Points.lean:197`）检查 `a.dir = .down` 导致 `isOscillationBuy = false`；
仅将 `steps[3].dir` 改为 `.down` 后 `isOscillationBuy = true`。 -/
private def f7Steps (touchDir : Dir) : List (Seg Int) :=
  [ mkSeg .up   10 20 10 20 0
  , mkSeg .down 10 20 20 10 1
  , mkSeg .up   10 20 10 20 2
  , mkSeg touchDir 8 18 18 8 3
  ]

private def f7Center (touchDir : Dir) : Center Int :=
  let s := f7Steps touchDir
  ⟨0, s[0]'(by cases touchDir <;> decide), s[1]'(by cases touchDir <;> decide), s[2]'(by cases touchDir <;> decide), [s[3]'(by cases touchDir <;> decide)], by cases touchDir <;> decide, by cases touchDir <;> decide⟩

private def f7Ledger (touchDir : Dir) :
    StageLedger (carryNineRule CarryNineParams.default) 1 (f7Steps touchDir) [0] where
  validMarks := by cases touchDir <;> decide
  price i := DirectedEndpoints.fromSeg ((f7Steps touchDir)[i.val])
  legal := by cases touchDir <;> decide
  completed := []
  aligned := by cases touchDir <;> decide
  centers := [f7Center touchDir]
  chronological := by cases touchDir <;> decide
  actual := by cases touchDir <;> decide
  respectsCuts := by cases touchDir <;> decide
  accounts := by cases touchDir <;> decide
  origin := 0
  originBounded := by cases touchDir <;> decide

private def f7Decomp (touchDir : Dir) : Decomposition Int where
  depth := 1
  rule := carryNineRule CarryNineParams.default
  steps := f7Steps touchDir
  marks := [0]
  ledger := f7Ledger touchDir
  closingDir? := fun i => if i == 3 then some .down else (f7Steps touchDir)[i]?.map Seg.dir
  closingAtBase := by intro h; cases h

theorem f7_depth1_oscillationPoint_reads_opening_dir :
    ((f7Steps .up)[3]'(by decide)).priceDir? = some .down ∧
    (f7Decomp .up).closingDir? 3 = some .down ∧
    phaseAt (f7Decomp .up) 4 = some .oscillation ∧
    isOscillationBuy (f7Decomp .up) 4 = false ∧
    isOscillationBuy (f7Decomp .down) 4 = true := by
  decide

#print axioms f2_depth1_free_closingDir_flips_firstBuy
#print axioms f3_depth1_connector_dir_asymmetry
#print axioms f4_ordinary_block_confirmed_false_and_overridden_by_pullback
#print axioms f7_depth1_oscillationPoint_reads_opening_dir

end Closeout2320Witnesses
