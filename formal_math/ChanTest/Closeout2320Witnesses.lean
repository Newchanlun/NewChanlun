module

public import Chan.Defs.Level.SameLevelSearchLead
public import Chan.Defs.Level.Canonical
public import Chan.Defs.Level.NoCap
public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Signal.Points

/-!
# 两座真实规范塔上的方向读取与信号翻转见证（#2320 收口，Refs #2557）

本模块收纳票 #2320 独审在 `Reachability.lean` 与 `ReachableTrend.lean` 中构造的两座真实规范塔见证：

1. 震荡买翻转见证（`oscillationTower_canonical_valid`、`oscillationBuy_flip_reachable`）：
   在 10 段共端交替折线与 `sameLevelSearchLeadRule 0 noCapRule` 的规范塔上，经 `Decomposition.ofTowerStage?`
   提取深度 1 分解，第 2 号粗段起笔向上、收笔向下、净价向下；固定同一账本在 `cut = 3` 处，主干现行
   `oscillationPoint` 买侧为假，仅改读收笔方向或净价方向均为真。
2. 一买翻转见证（`trendTower_canonical_valid`、`trendFirstBuy_flip_reachable`，独审对 F3 的规范塔补证）：
   在 86 段共端交替折线与 `carryNineRule { default with timing := .seeded, entry := .requireEntry }` 的规范塔上，
   经 `Decomposition.ofTowerStage?` 提取深度 1 分解，连接段 3 起笔向上、收笔向下、净价向下；固定同一账本与恒真力度判定
   在 `cut = 11` 处，主干现行 `firstPoint` 买侧为假，仅改读连接段收笔方向或净价方向均为真。

说明：两例均以显式回调交付经过主干 `StageLedger` 字段校验的账本，不假设存在自动产账器；
两例均为存在性见证，不给出发生频率。两例涉及的信号方向读法均待 #2555 裁定，此处只陈述主干现行取值及改读对照，不判对错。
-/

@[expose] public section

namespace ChanTest.Closeout2320Witnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Signal

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- 由单步下标与起止整数价构造段，起笔方向按 `a < b` 取 `.up` 或 `.down`。 -/
def mkStepSeg (i : Nat) (a b : Int) : Seg Int :=
  ⟨if a < b then .up else .down,
    ⟨min a b, max a b, le_trans (min_le_left ..) (le_max_left ..)⟩,
    ⟨i, i, le_rfl⟩, a, b,
    ⟨min_le_left .., le_max_left ..⟩,
    ⟨min_le_right .., le_max_right ..⟩⟩

section OscillationTower

/-- 震荡买翻转见证的 11 个端价点（10 段共端折线）。 -/
def oscPath : List Int := [10, 20, 10, 20, 10, 20, 10, 12, 5, 8, 4]

def oscBase : AltSeq Int :=
  ⟨(oscPath.zip oscPath.tail).zipIdx.map (fun ((a, b), i) => mkStepSeg i a b), by decide⟩

def oscZig : Zigzag Int := ⟨oscBase, by decide⟩

def oscRule : BlockRule.{0} := sameLevelSearchLeadRule 0 noCapRule

def oscRow : CutChain oscBase.items.length := ⟨[0, 3, 6, 10], by decide, by decide, by decide⟩

def oscTower : LevelTower oscRule .firstSegment oscBase :=
  ⟨⟨[oscRow], by decide⟩, by decide, by decide⟩

/-- 来源票 #2320（`Reachability.lean` 第 30 行匿名 `example`）。
震荡买见证所用的 `oscTower` 满足 `IsCanonical = true` 与 `ValidDecomp = true`。 -/
theorem oscillationTower_canonical_valid :
    IsCanonical oscTower = true ∧ ValidDecomp oscTower = true := by
  decide

def oscXs : List (Seg Int) := ((oscTower.stages?).get (by decide)).2.items

def oscCenter : Center Int := (Center.window? oscXs 0 3).get (by decide)

def oscLedger : StageLedger oscRule 1 oscXs [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg oscXs[i.val]
  legal := by decide
  completed := []
  aligned := by decide
  centers := [oscCenter]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 0
  originBounded := by decide

def oscCert (ys : List (Seg Int)) (ms : List Nat) : Option (StageLedger oscRule 1 ys ms) :=
  if h : ys = oscXs then if hm : ms = [0] then some (h ▸ hm ▸ oscLedger) else none else none

def oscExtracted : Option (Decomposition Int) := Decomposition.ofTowerStage? oscTower 1 oscCert

def oscDecomp : Decomposition Int := oscExtracted.get (by decide)

/-- 保持 `oscillationPoint` 其余条件不变，仅把触边段方向读取替换为参数 `read` 的对照判据。 -/
def oscillationWithDir (read : Nat → Option Dir) (d : Decomposition Int) (side : Dir) (cut : Nat) : Bool :=
  decide (0 < cut ∧ phaseAt d cut = some .oscillation) &&
    match d.recent d.origin cut, d.steps[cut - 1]?, d.prices? (cut - 1) with
    | some c, some a, some (_, p) =>
      decide (read (cut - 1) = some side.flip ∧ c.extendsWith a) && !ahead side p (edge side.flip c.core)
    | _, _, _ => false

/-- 来源票 #2320（`Reachability.lean`，独审原名 `Audit2320.reachableOscillation`）。
在真实规范塔 `oscTower` 经 `ofTowerStage?` 提取出的深度 1 分解 `oscDecomp` 上，第 2 号粗段起笔为 `.up`、
收笔为 `.down`、净价方向为 `.down`；`cut = 3` 处主干 `oscillationPoint` 买侧取 `false`，
仅改读收笔或净价方向均取 `true`。该处读法待 #2555 裁定，此处只陈述现行取值与对照读数，不判对错。 -/
theorem oscillationBuy_flip_reachable :
    oscExtracted.isSome = true ∧
    (oscDecomp.steps[2]?.map Seg.dir) = some .up ∧
    oscDecomp.closingDir? 2 = some .down ∧
    (oscDecomp.steps[2]?.bind Seg.priceDir?) = some .down ∧
    oscillationPoint oscDecomp .up 3 = false ∧
    oscillationWithDir oscDecomp.closingDir? oscDecomp .up 3 = true ∧
    oscillationWithDir (fun i => oscDecomp.steps[i]?.bind Seg.priceDir?) oscDecomp .up 3 = true := by
  decide

end OscillationTower

section TrendTower

/-- 一买翻转见证的 87 个端价点（86 段共端折线）。 -/
def trendPath : List Int :=
  [45, 51, 40, 54, 45, 55, 45, 55, 40, 54, 43, 53, 44, 48, 30, 49, 27, 43, 28, 45, 31, 48,
   15, 25, 11, 20, 10, 25, 10, 19, 14, 18, 12, 22, 14, 21, 12, 23, 14, 23, 12, 21, 13, 21,
   15, 23, 12, 19, 10, 21, 10, 19, 11, 24, 11, 26, 15, 18, 14, 21, 11, 26, 10, 24, 15, 18,
   15, 16, 8, 14, 5, 16, 8, 17, 10, 18, 8, 18, 9, 13, 7, 20, 5, 16, 10, 16, 5]

def trendBase : AltSeq Int :=
  ⟨(trendPath.zip trendPath.tail).zipIdx.map (fun ((a, b), i) => mkStepSeg i a b), by decide⟩

def trendZig : Zigzag Int := ⟨trendBase, by decide⟩

def trendRule : BlockRule.{0} :=
  carryNineRule { CarryNineParams.default with timing := .seeded, entry := .requireEntry }

def trendRow0 : CutChain trendBase.items.length :=
  ⟨[0, 10, 19, 30, 40, 50, 60, 64, 68, 78, 82, 86], by decide, by decide, by decide⟩

def trendRow1 : CutChain trendBase.items.length :=
  ⟨[0, 86], by decide, by decide, by decide⟩

def trendTower : LevelTower trendRule .firstSegment trendBase :=
  ⟨⟨[trendRow0, trendRow1], by decide⟩, by decide, by decide⟩

def trendXs : List (Seg Int) :=
  (((trendTower.stages?).get (by decide)).1[1]'(by decide)).1.items

def trendCenterA : Center Int := (Center.window? trendXs 0 3).get (by decide)
def trendCenterB : Center Int := (Center.window? trendXs 4 9).get (by decide)

def trendFinished : Finished trendXs :=
  ⟨0, 11, by decide, [trendCenterA, trendCenterB], by decide, by decide, by decide⟩

def trendLedger : StageLedger trendRule 1 trendXs [0, 11] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg trendXs[i.val]
  legal := by decide
  completed := [trendFinished]
  aligned := by decide
  centers := [trendCenterA, trendCenterB]
  chronological := by decide
  actual := by decide
  respectsCuts := by decide
  accounts := by decide
  origin := 11
  originBounded := by decide

def trendCert (ys : List (Seg Int)) (ms : List Nat) : Option (StageLedger trendRule 1 ys ms) :=
  if h : ys = trendXs then if hm : ms = [0, 11] then some (h ▸ hm ▸ trendLedger) else none else none

def trendExtracted : Option (Decomposition Int) := Decomposition.ofTowerStage? trendTower 1 trendCert

def trendDecomp : Decomposition Int := trendExtracted.get (by decide)

/-- 保持 `firstPoint` 其余条件不变，仅把连接段方向读取替换为参数 `read` 的对照判据。 -/
def firstPointWithConnectorDir (read : Nat → Option Dir) (d : Decomposition Int)
    (judge : StrengthJudge Int) (side : Dir) (cut : Nat) : Bool :=
  let trend := match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend
  decide (cut = d.origin ∧ phaseAt d cut = some .transition) &&
    d.ledger.completed.any fun b => decide (b.stop = cut ∧ classifyTrend b = some trend) &&
      match b.centers.reverse, d.closingDir? (cut - 1), d.prices? (cut - 1) with
      | z :: prev :: _, some closing, some (_, lastPrice) =>
        decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
          firstExit z side.flip lastPrice &&
          (List.range (z.start - prev.stop)).any fun n =>
            let i := prev.stop + n
            (d.steps[i]?).any fun _ =>
              decide (read i = some closing) && judge d z i (cut - 1)
      | _, _, _ => false

/-- 来源票 #2320，独审对 F3 的规范塔补证（`ReachableTrend.lean`，独审原名 `Audit2320Trend.canon`）。
一买翻转见证所用的 86 段规范塔 `trendTower` 满足 `IsCanonical = true` 与 `ValidDecomp = true`。 -/
theorem trendTower_canonical_valid :
    IsCanonical trendTower = true ∧ ValidDecomp trendTower = true := by
  decide +kernel

/-- 来源票 #2320，独审对 F3 的规范塔补证（`ReachableTrend.lean`，独审原名 `Audit2320Trend.flipReachable`）。
在真实规范塔 `trendTower` 经 `ofTowerStage?` 提取出的深度 1 分解 `trendDecomp` 上，
连接段 3 起笔为 `.up`、收笔为 `.down`、净价方向为 `.down`；固定同一账本、恒真力度判定与 `cut = 11`，
主干 `firstPoint` 买侧取 `false`，仅改读连接段收笔方向或净价方向均取 `true`。
该处读法待 #2555 裁定，此处只陈述现行取值与对照读数，不判对错。 -/
theorem trendFirstBuy_flip_reachable :
    trendExtracted.isSome = true ∧
    trendDecomp.steps[3]?.map Seg.dir = some .up ∧
    trendDecomp.closingDir? 3 = some .down ∧
    trendDecomp.steps[3]?.bind Seg.priceDir? = some .down ∧
    firstPoint trendDecomp (fun _ _ _ _ => true) .up 11 = false ∧
    firstPointWithConnectorDir trendDecomp.closingDir? trendDecomp (fun _ _ _ _ => true) .up 11 = true ∧
    firstPointWithConnectorDir (fun i => trendDecomp.steps[i]?.bind Seg.priceDir?)
      trendDecomp (fun _ _ _ _ => true) .up 11 = true := by
  decide

end TrendTower

end ChanTest.Closeout2320Witnesses
