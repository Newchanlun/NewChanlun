module

public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.NoCap
public import Chan.Defs.Level.SameLevel
public import Chan.Defs.Level.Canonical
public import Chan.Defs.Level.TrendType
public import Chan.Proofs.CanonicalTowerBase
public import Chan.Proofs.InterfaceLaws
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Proofs.TrendTypeBasics
public import Chan.Defs.Signal.Phase
public import Chan.Defs.Limits.Liveness

/-!
# WF1M9RevRule：#2754 走势类型层修订合稿（m9b，修订工位，非起草方；草稿，不冻结）

起草稿 `Scratch/WF1M9TrendTypeRule.lean` 经反例先行（`out/wf1/m9b/CEX.md`）与三视角复核后的修订版。
本文件只放定义段、行走引理与全部陈述；具体输入上的核内判例在 `Scratch/WF1M9RevWit.lean`、
`Scratch/WF1M9RevWitTower.lean`（各自逐字复制本文件定义段，Scratch 文件之间不能互相 import）。

与起草稿相比的定义改动（逐条理由见 `out/wf1/m9b/REVISED.md`）：
1. `subWalk`、`blockCenters` 的 `if h :` 改为 `if _h :`（主线 `--wfail` 下 unusedVariables 警告升格为错误）；
2. 默认参数由 `⟨.witnessed, .relay⟩` 改为 `⟨.witnessed, .ownRow⟩`：`relay` 把乙层块首当作子规则的 `past`，
   违反 `BlockRule` 的 `past` 约定（逆序的本规则既往块首），对读 `past` 的子规则（`cleanSplitRule`）会静默截断；
   `relay` 只留作对照（`TrendTypeParams.relayed`）。现行九段规则不读 `past`（`carry_pastFree`），两种读法在其上的规范行一致。
3. 其余定义体不变；参数轴（极大性、`past`、升级屏障、组界扩张）都待 12-12 声明评审裁定，冻结前不上锁。

标签：U 对一切满足所列前提的子规则；R(rule) 特定规则；M 具体模型；N 不涉规则。
状态：「已证」无 `sorry`；「sorry」只有陈述；「见 Wit」在判例文件中以 `decide +kernel` 证明（同名定理）。
-/

@[expose] public section

namespace Scratch.WF1M9Rev

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path

universe u

section Defs

variable {P : Type u} [LinearOrder P]

/-- 子规则在给定上下文下全部取最大评分的合法块尾（与 `Chan.Proofs.CanonicalTower.winners` 同式，
见 `subWinners_eq_winners`；定义层不引 Proofs，故自给一份）。 -/
def subWinners (sub : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    List Nat :=
  ((sub.ends k xs past i).filter (fun q => sub.preferred k xs past i q.1)).map Prod.fst

/-- 子规则占优行走：从块首 `i` 起逐步取唯一占优块尾，同时记下该步是否已由子规则确认；
占优块尾不唯一或没有块尾即停。行走内部把每个子块块首压入 `past`。
子规则有同分歧义时在歧义处就地停下（歧义被截断而不是外显，见 `subWalk_stop_iff` 与 Wit 的 `ambRule` 判例）。 -/
def subWalk (sub : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    List (Nat × Bool) :=
  match subWinners sub k xs past i with
  | [j] =>
    if _h : i < j ∧ j ≤ xs.length then
      (j, sub.confirmed k xs past i j) :: subWalk sub k xs (i :: past) j
    else []
  | _ => []
termination_by xs.length - i
decreasing_by omega

/-- 子块 `[pos, hi)` 内的最大延伸中枢列：从不早于 `pos` 的最早三段成核点起，沿固定核延伸到脱核或 `hi`，
再从其右开边界续找。块内每个可成核三段位置都与某个所取中枢相交。
（冻结前应与 #2758 的 `canonicalCenters`、研究库 `greedyCenters .maxExt` 合为一份燃料版读法，见报告。） -/
def blockCenters (xs : List (Seg P)) (pos hi : Nat) : List (Center P) :=
  if pos + 3 ≤ hi then
    match ((List.range (hi - 2 - pos)).map (pos + ·)).find? (fun s => CanSeedCenter xs s) with
    | none => []
    | some s =>
      match Center.window? xs s (min hi (s + extRun xs s)) with
      | none => []
      | some z =>
        if _h : pos < min hi (s + extRun xs s) ∧ min hi (s + extRun xs s) ≤ hi then
          z :: blockCenters xs (min hi (s + extRun xs s)) hi
        else []
  else []
termination_by hi - pos
decreasing_by omega

/-- 中枢列逐对依次同向分离的方向：至少两个中枢且逐对 `gapUp`（教义外缘）取上，逐对 `gapDown` 取下，
其余无值。与 `classifyTrend` 的趋势分支同式（`classifyTrend_eq_kindOfCenters`）。
[017:46] 缠中说禅趋势：在任何级别的任何走势中，某完成的走势类型至少包含两个以上依次同向的缠中说禅走势中枢，就称为该级别的缠中说禅趋势。
[020:58] 缠中说禅走势中枢中心定理二：前后同级别的两个缠中说禅走势中枢，后GG<前DD，等价于下跌及其延续；后DD>前GG等价于上涨及其延续。后ZG<前ZD且后GG>=前DD，或后ZD>前ZG且后DD=<前GG，则等价于形成高级别的走势中枢。 -/
def chainDir? (cs : List (Center P)) : Option Dir :=
  if 2 ≤ cs.length then
    if (cs.zip cs.tail).all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) then some .up
    else if (cs.zip cs.tail).all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) then
      some .down
    else none
  else none

/-- 前 `m` 个子块可以归并为一个趋势：各子块中枢列非空，且拼接后的中枢列依次同向分离。 -/
def joinsUpTo (cs : List (List (Center P))) (m : Nat) : Bool :=
  (cs.take m).all (fun c => !c.isEmpty) && (chainDir? (cs.take m).flatten).isSome

/-- 贪心组长：从 `m = 2` 起逐个检查，首次不能归并即停；返回组内子块数（至少 1）。 -/
def groupLen (cs : List (List (Center P))) : Nat :=
  1 + (((List.range (cs.length - 1)).map (· + 2)).takeWhile (joinsUpTo cs)).length

end Defs

/-- 「极大」的两种处理（参数轴，冻结前不上锁）。 -/
inductive MaxPolicy where
  /-- 组后紧接的子块存在且不能续链才出块；行走末端的组留在尾部。 -/
  | witnessed
  /-- 子块行走到头时组也出块，但不确认。 -/
  | openEnd
  deriving DecidableEq

/-- `past` 的两种用法（参数轴，冻结前不上锁；复核建议冻结时只留 `ownRow`）。 -/
inductive PastPolicy where
  /-- 外层既往块首照传给子规则，组内再逐步压入子块块首。子规则读 `past` 时违反其 `past` 约定。 -/
  | relay
  /-- 忽略外层 `past`，读子规则从 0 起的整行行走；块首须在该行上。子规则看到的是自己的规范历史。 -/
  | ownRow
  deriving DecidableEq

/-- 走势类型层的两轴参数。 -/
structure TrendTypeParams where
  maximal : MaxPolicy
  past : PastPolicy
  deriving DecidableEq

/-- 修订默认：见证式极大、整行 `past`（起草稿默认为接力式，见 `TrendTypeParams.relayed`）。 -/
def TrendTypeParams.default : TrendTypeParams := ⟨.witnessed, .ownRow⟩

/-- 起草稿默认（见证式、接力式），只作对照。 -/
def TrendTypeParams.relayed : TrendTypeParams := ⟨.witnessed, .relay⟩

section Rule

variable {P : Type u} [LinearOrder P]

/-- 在从 `start` 起的行走 `w` 中找块首 `i`：返回 `i` 之后的剩余行走，以及 `i` 之前各子步是否都已确认。 -/
def afterStart (i : Nat) : Nat → List (Nat × Bool) → Option (List (Nat × Bool) × Bool)
  | start, w =>
    if start = i then some (w, true) else
      match w with
      | [] => none
      | (j, b) :: rest => (afterStart i j rest).map fun rc => (rc.1, b && rc.2)

/-- 从块首 `i` 起的子块行走，以及块首之前须先确认的子步是否都已确认（`relay` 恒真）。
`ownRow` 下块首不在子规则整行上时无值。 -/
def subRun (p : TrendTypeParams) (sub : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) : Option (List (Nat × Bool) × Bool) :=
  match p.past with
  | .relay => some (subWalk sub k xs past i, true)
  | .ownRow => afterStart i 0 (subWalk sub k xs [] 0)

/-- 行走 `w`（从 `i` 起）各子块的中枢列。 -/
def subCenterLists (xs : List (Seg P)) (i : Nat) (w : List (Nat × Bool)) : List (List (Center P)) :=
  ((i :: w.map Prod.fst).zip w).map fun q => blockCenters xs q.1 q.2.1

/-- 组读数：组尾、是否有见证子块、组内与见证子块是否都已确认。 -/
def ttGroup? (p : TrendTypeParams) (sub : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) : Option (Nat × Bool × Bool) :=
  match subRun p sub k xs past i with
  | none => none
  | some (w, pre) =>
    let m := groupLen (subCenterLists xs i w)
    match w[m - 1]? with
    | none => none
    | some (j, _) => some (j, decide (m < w.length), pre && (w.take (m + 1)).all Prod.snd)

/-- 组内各子块的中枢列（时间序）。 -/
def ttSubCenters (p : TrendTypeParams) (sub : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) : List (List (Center P)) :=
  match subRun p sub k xs past i with
  | none => []
  | some (w, _) =>
    let cs := subCenterLists xs i w
    cs.take (groupLen cs)

/-- 组的中枢列：各子块中枢列按时间序拼接。 -/
def ttCenters (p : TrendTypeParams) (sub : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) : List (Center P) :=
  (ttSubCenters p sub k xs past i).flatten

/-- 与 `classifyTrend` 同式的中枢列分类：零个无值，一个为盘整，两个以上看是否依次同向分离。 -/
def kindOfCenters (cs : List (Center P)) : Option TrendKind :=
  match cs with
  | [] => none
  | [_] => some .consolidation
  | _ :: _ :: _ => (chainDir? cs).map fun d => match d with
    | .up => TrendKind.uptrend
    | .down => TrendKind.downtrend

/-- 从块首 `i` 起那一组走势类型的形态读数。 -/
def ttKind? (p : TrendTypeParams) (sub : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) : Option TrendKind :=
  kindOfCenters (ttCenters p sub k xs past i)

end Rule

/-- 走势类型层规则实例（参数化）：块 = 子规则块串成的走势类型（见证式下为极大；`openEnd` 下末组未必极大）。
评分恒为 `0`，每个块首至多一个候选块尾。归并只在依次同向、区间分离时发生（017:46、020:58 的条件），
不是相邻中枢的无条件归并。
[017:38] 为了深入研究这复杂问题，必须先引入缠中说禅走势中枢的概念：某级别走势类型中，被至少三个连续次级别走势类型所重叠的部分，称为缠中说禅走势中枢。
[017:46] 缠中说禅趋势：在任何级别的任何走势中，某完成的走势类型至少包含两个以上依次同向的缠中说禅走势中枢，就称为该级别的缠中说禅趋势。
乙（构件可为趋势）的正文依据为 017:38 与 018:20、018:22 联读；018:20、018:22 尚未进入 tier1 与补录准入表，
入表后补逐字引文；017:234 为答疑二级旁证，不引。
已知与教义的张力（冻结前须裁定，判例见 Wit）：九段升级块可被并入本级趋势（043:44，`upgrade_in_trend_carry`）；
组界扩张可致规范行上「下跌接下跌」（017:60，`bridge3_grammar_fails_canonical`）；途径二双枢块单独成组时形态无值。 -/
def trendTypeRuleWith (p : TrendTypeParams) (sub : BlockRule.{u}) : BlockRule.{u} where
  rank k xs past i j :=
    match ttGroup? p sub k xs past i with
    | some (e, w, _) => if e = j ∧ (w = true ∨ p.maximal = .openEnd) then some 0 else none
    | none => none
  confirmed k xs past i j :=
    match ttGroup? p sub k xs past i with
    | some (e, w, c) => decide (e = j) && w && c
    | none => false

/-- 修订默认实例：见证式极大、整行 `past`。 -/
def trendTypeRule (sub : BlockRule.{u}) : BlockRule.{u} :=
  trendTypeRuleWith TrendTypeParams.default sub

section Exec

variable {P : Type u} [LinearOrder P]

/-- 可求值的逐层规范切点（原始坐标）：每层取规则从 0 起的占优行走，粗化后上升。只供求值检查，不升格；
与 `IsLocalCanonical` 塔的一致性见 `canonCuts_eq_localCanonical`（sorry）。升格时改用 FM-61 的 `execTower`。 -/
def canonCutsGo (r : BlockRule.{u}) (dir : CoarseDirPolicy) (k : Nat) (s : Stage P) :
    Nat → List (List Nat)
  | 0 => []
  | fuel + 1 =>
    match subWalk r k s.items [] 0 with
    | [] => []
    | w =>
      let raw := (0 :: w.map Prod.fst).map (fun idx => s.raw[idx]?.getD 0)
      match s.ascend dir raw with
      | some (_, up) => raw :: canonCutsGo r dir (k + 1) up fuel
      | none => []

/-- 整座塔的可求值切点表。 -/
def canonCuts (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) : List (List Nat) :=
  canonCutsGo r dir 0 (Stage.bottom base) (base.items.length + 1)

end Exec

/-- 空规则（处处无块），只用来把规则丙的死参数实例化。 -/
def nullRule : BlockRule.{u} where
  rank _ _ _ _ _ := none
  confirmed _ _ _ _ _ := false

/-- 规则丙：第 0 层三段成核即块（`sameLevelRule 0 _` 在第 0 层不调用子规则，故子规则取空规则）。 -/
def bingRule : BlockRule.{u} := sameLevelRule 0 nullRule

/-- 规则丙′：第 0、1 层都三段成核即块（CEX F5，用于把「构成高一级中枢」放进乙塔第 1 层）。 -/
def bingRule1 : BlockRule.{u} := sameLevelRule 1 bingRule


end Scratch.WF1M9Rev
