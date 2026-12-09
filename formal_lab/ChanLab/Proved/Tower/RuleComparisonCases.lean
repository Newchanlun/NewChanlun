module

public import ChanLab.Proved.Tower.RuleComparison
public import ChanLab.Proved.Tower.RewriteDynamicsCases

/-!
# 跨规则比较的内核见证判例（#2634 猜想第二批丁）

本模块给出第 14 条猜想各否证项与边界现象的最小 `Zigzag Nat` 见证，全部经 `decide +kernel` 核验：
1. `naiveEqWitness4`（4 段 `[0, 1, 0, 3, 2]`）：`R = [3]`、`noCapRule = []`，
   否证「每块九段内脱核且无途径二即两行相同」（漏掉 3 段脱核块）；
2. `ncEarlierWitness5`（5 段 `[0, 3, 2, 3, 0, 1]`）与 `ncEarlierWitness7`（7 段 `[0, 3, 2, 3, 0, 1, 0, 1]`）：
   - 7 段上 `R = [7]`、`noCapRule = [4]`，否证「首个不同位置上 `R` 不晚于 `noCapRule`」；
   - 5 段上 `R = [4]`、`noCapRule = [4]` 且块后已确立向下第三类离开，延长至 7 段后 `R` 改写为 `[7]`，
     否证「两行共有且块后已离开即对两规则都终局」，并同时见证 `cleanSplitRule` 改写 1 次；
3. `rEarlierWitness11`（11 段 `[2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1]`）：
   10 段同核延伸后在第 11 段脱核，`R = [9]`、`noCapRule = [10]`，见证 `R < noCapRule`；
4. `delayNineWitness14_cleanSplit_kernel`：验证 14 段反例 `delayNineWitness14` 在 `cleanSplitRule` 下
   同样满足 13 段前缀 `[4]`、14 段改写为 `[14]`，证明 `cleanSplitRule` 终局延迟常数不能降到 `N = 9`。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Proofs.CanonicalTower

@[expose] public section

/-- 4 段最小反例（`R = [3]`、`noCapRule = []`，首三段成核第 4 段即脱核）。 -/
def naiveEqWitness4 : Zigzag Nat :=
  ⟨⟨prices [0, 1, 0, 3, 2], by decide +kernel⟩, by decide +kernel⟩

/-- 5 段前缀（`R = [4]`、`noCapRule = [4]`，两行共有且第 5 段已确立第三类离开）。 -/
def ncEarlierWitness5 : Zigzag Nat :=
  ⟨⟨prices [0, 3, 2, 3, 0, 1], by decide +kernel⟩, by decide +kernel⟩

/-- 7 段最小反例（`R = [7]`、`noCapRule = [4]`，途径二扩张合并使 `noCapRule` 严格早于 `R`）。 -/
def ncEarlierWitness7 : Zigzag Nat :=
  ⟨⟨prices [0, 3, 2, 3, 0, 1, 0, 1], by decide +kernel⟩, by decide +kernel⟩

/-- 11 段最小见证（10 段同核延伸后脱核，`R = [9]`、`noCapRule = [10]`，`R` 严格早于 `noCapRule`）。 -/
def rEarlierWitness11 : Zigzag Nat :=
  ⟨⟨prices [2, 3, 2, 3, 2, 3, 2, 3, 2, 3, 0, 1], by decide +kernel⟩, by decide +kernel⟩

end

public section

/-- 内核判例（4 段 3 段脱核块分离 `R` 与 `noCapRule`）：
在 `naiveEqWitness4` 上，首核在下标 0、延伸 3 段并在第 4 段脱核且无途径二，
但 `R` 切出 `[3]` 而 `noCapRule` 返回 `[]`。 -/
theorem naiveEqWitness4_kernel :
    naiveEqWitness4.toAltSeq.items.length = 4 ∧
    firstSeedFrom naiveEqWitness4.toAltSeq.items 0 = some 0 ∧
    extRun naiveEqWitness4.toAltSeq.items 0 = 3 ∧
    walkRow (carryNineRule CarryNineParams.default) 0 naiveEqWitness4.toAltSeq.items [] 0 = [3] ∧
    walkRow noCapRule 0 naiveEqWitness4.toAltSeq.items [] 0 = [] ∧
    (∀ t ≤ 4, earlyTimingPullback naiveEqWitness4.toAltSeq.items 0 t = false) := by
  decide +kernel

/-- 内核判例（5→7 段途径二反例）：
- 5 段上 `R = [4]`、`noCapRule = [4]`、`cleanSplitRule = [4]`，且前枢 `[0, 4)` 已确立第三类离开；
- 延长至 7 段后，`R = [7]`、`cleanSplitRule = [7]` 而 `noCapRule = [4]`。 -/
theorem ncEarlierWitness7_kernel :
    ncEarlierWitness5.toAltSeq.items <+: ncEarlierWitness7.toAltSeq.items ∧
    ncEarlierWitness5.toAltSeq.items.length = 5 ∧
    ncEarlierWitness7.toAltSeq.items.length = 7 ∧
    walkRow (carryNineRule CarryNineParams.default) 0 ncEarlierWitness5.toAltSeq.items [] 0 = [4] ∧
    walkRow noCapRule 0 ncEarlierWitness5.toAltSeq.items [] 0 = [4] ∧
    walkRow cleanSplitRule 0 ncEarlierWitness5.toAltSeq.items [] 0 = [4] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 ncEarlierWitness7.toAltSeq.items [] 0 = [7] ∧
    walkRow noCapRule 0 ncEarlierWitness7.toAltSeq.items [] 0 = [4] ∧
    walkRow cleanSplitRule 0 ncEarlierWitness7.toAltSeq.items [] 0 = [7] ∧
    (match Center.window? ncEarlierWitness5.toAltSeq.items 0 4 with
     | some z => (z.departureIndex? .up ncEarlierWitness5.toAltSeq.items <|>
                  z.departureIndex? .down ncEarlierWitness5.toAltSeq.items).isSome
     | none => false) = true := by
  decide +kernel

/-- 内核判例（11 段 `R < noCapRule` 见证）：
10 段同核延伸后在第 11 段脱核，`R` 在第 9 段提前封顶切出 `[9]`，`noCapRule` 在脱核处切出 `[10]`。 -/
theorem rEarlierWitness11_kernel :
    rEarlierWitness11.toAltSeq.items.length = 11 ∧
    firstSeedFrom rEarlierWitness11.toAltSeq.items 0 = some 0 ∧
    extRun rEarlierWitness11.toAltSeq.items 0 = 10 ∧
    walkRow (carryNineRule CarryNineParams.default) 0 rEarlierWitness11.toAltSeq.items [] 0 = [9] ∧
    walkRow noCapRule 0 rEarlierWitness11.toAltSeq.items [] 0 = [10] := by
  decide +kernel

/-- 内核判例（14 段 `cleanSplitRule` 的 `N = 9` 延迟反例）：
13 段前缀上 `walkRow cleanSplitRule` 为 `[4]`（满足 `4 + 9 = 13 ≤ 13`），延长至 14 段后被改写为 `[14]`。 -/
theorem delayNineWitness14_cleanSplit_kernel :
    delayNineWitness13.toAltSeq.items <+: delayNineWitness14.toAltSeq.items ∧
    delayNineWitness13.toAltSeq.items.length = 13 ∧
    delayNineWitness14.toAltSeq.items.length = 14 ∧
    walkRow cleanSplitRule 0 delayNineWitness13.toAltSeq.items [] 0 = [4] ∧
    walkRow cleanSplitRule 0 delayNineWitness14.toAltSeq.items [] 0 = [14] := by
  decide +kernel

end

end ChanLab.Tower
