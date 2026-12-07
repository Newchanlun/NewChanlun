module

public import Chan.Proofs.PenInvariantsBudget
public import Chan.Proofs.PenInvariantsDual
public import Chan.Proofs.PenInvariantsUniqueness

/-!
# 笔解析器不变量与修补步数的具体内核见证（Refs #2560）

本模块收纳 #2560 配套的具体有限内核见证（仅针对所列具体样本，不替代一般性定理）：
1. 四个 `Chan.Defs.Base.penPivots.penRepair` 修补步数样本见证（`exSaw7`、`exSaw13`、`exClimb14`、
   `exClimb24`），用于具体展示实际步数与 `2n²+1` 燃料预算，不用于断言最坏步数的渐近阶。
2. 势能论证中前端等值替身扩展的秩变化见证：核实 `exClimb14` 与 `exClimb24` 在
   `Chan.Defs.Base.PenTiePolicy.preferLater` 下旧端点替身实际为升秩，而 `exClimb14` 改用
   `Chan.Defs.Base.PenTiePolicy.preferEarlier` 时旧端点由秩 6 降到秩 5、总势能由 17 升到 32，
   给出真实的端点降秩见证。
3. 饱和桥接单向性反例见证：核实 `Chan.Defs.Base.penChoicesSaturated` 为真并不蕴含
   `Chan.Defs.Base.penPivots.penRepair` 返回 `none`。
4. R-10 分型区间开关（`Chan.Defs.Base.PenRule.requireDisjointFractal`）的正例与负例分离见证，
   以及 `Chan.Proofs.PenInvariantsDual.dualLocalFractal` 将顶分型翻转为底分型的非平凡见证。
-/

@[expose] public section

namespace ChanTest.PenInvariantsWitnesses

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base
open Chan.Proofs.PenInvariantsBudget
open Chan.Proofs.PenInvariantsDual

/-- 由低价序列构造等宽为 3 的单根合并 K 线列，用于构造修补步数测试样本。 -/
def mkFixedWidth (seq : List Int) : List (MergedBar Int) :=
  seq.zipIdx.map fun (s, i) =>
    MergedBar.singleton ⟨s, s + 3, by omega⟩ i

/-- 由点价序列构造零宽单根合并 K 线列，用于构造开关与对偶测试样本。 -/
def mkPointBars (xs : List Nat) : List (MergedBar Nat) :=
  xs.zipIdx.map fun (p, i) =>
    MergedBar.singleton ⟨p, p, le_rfl⟩ i

/-- 由笔规则与合并 K 线列构造布尔边谓词。 -/
def penEdge (r : PenRule) (bars : List (MergedBar Int))
    (a b : LocalFractal Int) : Bool :=
  decide (ValidPenPair r bars a b)

/-- 解析器经在线折栈 `Chan.Defs.Base.penPivots.stepPivots` 得到的初始锚链。 -/
def anchorChain (r : PenRule) (bars : List (MergedBar Int)) : List (LocalFractal Int) :=
  let fs := scanLocalFractals bars
  let stack := fs.foldl (penPivots.stepPivots (penEdge r bars)) []
  (stack.head?.map fun c => (c.first.1 :: c.first.2).reverse).getD []

/-- 从解析器实际折栈锚链出发，记录 `Chan.Defs.Base.penPivots.penRepair` 到达不动点所需的
成功修补次数，返回 `(分型数 n, 燃料预算 2n²+1, 成功步数, 终链是否已达不动点)`。 -/
def repairStepsToFixpoint (r : PenRule) (bars : List (MergedBar Int))
    (tie : PenTiePolicy) : Nat × Nat × Option Nat × Bool :=
  let fs := scanLocalFractals bars
  let edge := penEdge r bars
  let init := anchorChain r bars
  let budget := 2 * fs.length ^ 2 + 1
  let rec go : Nat → List (LocalFractal Int) → Option Nat
    | 0, xs => if (penPivots.penRepair tie edge fs none xs).isNone then some 0 else none
    | fuel + 1, xs =>
      match penPivots.penRepair tie edge fs none xs with
      | none => some 0
      | some ys => (go fuel ys).map (· + 1)
  (fs.length, budget, go budget init,
    (penPivots.penRepair tie edge fs none (penPivots r bars tie)).isNone)

/-- 记录从折栈锚链到首次 `Chan.Defs.Base.penPivots.penRepair` 返回 `none` 的状态轨迹。 -/
def repairTrace (r : PenRule) (bars : List (MergedBar Int))
    (tie : PenTiePolicy) : Option (List (List (LocalFractal Int))) :=
  let fs := scanLocalFractals bars
  let edge := penEdge r bars
  let rec walk : Nat → List (List (LocalFractal Int)) → List (LocalFractal Int) →
      Option (List (List (LocalFractal Int)))
    | 0, _, _ => none
    | k + 1, history, now =>
      match penPivots.penRepair tie edge fs none now with
      | none => some ((now :: history).reverse)
      | some next => walk k (now :: history) next
  walk (2 * fs.length ^ 2 + 1) [] (anchorChain r bars)

/-- 读取第 `stepIdx` 步前端等值替身扩展前后的链中心、旧端点与替身的等值性、秩变化与总势能变化。 -/
def prependRankStep (r : PenRule) (bars : List (MergedBar Int))
    (tie : PenTiePolicy) (stepIdx : Nat) :
    Option (List Nat × List Nat × Bool × Nat × Nat × Nat × Nat) := do
  let fs := scanLocalFractals bars
  let path ← repairTrace r bars tie
  let before ← path[stepIdx]?
  let after ← path[stepIdx + 1]?
  let a ← before.head?
  let repl ← after[1]?
  return (before.map LocalFractal.center, after.map LocalFractal.center,
    penPivots.equalExtreme a repl,
    pivotRank tie fs a, pivotRank tie fs repl,
    chainPotential tie fs before, chainPotential tie fs after)

/-! ## 第一部分：四个修补步数样本见证 -/

/-- L=7 锯齿等值波样本（n=5，燃料预算 51）。 -/
def exSaw7 : List (MergedBar Int) := mkFixedWidth [0, 1, 0, 1, 0, 1, 0]

/-- 回答 #2560 第 1 项的具体步数样本见证（仅限样本 `exSaw7`，不作一般性下界）：
在 `Chan.Defs.Base.oldPenRule` 与 `Chan.Defs.Base.PenTiePolicy.preferLater` 下，
分型数 `n = 5`、预算 `51`，经 `2` 次修补到达 `Chan.Defs.Base.penPivots.penRepair` 不动点。 -/
theorem witness_saw7_steps :
    repairStepsToFixpoint oldPenRule exSaw7 .preferLater = (5, 51, some 2, true) := by
  decide

/-- L=13 锯齿等值波样本（n=11，燃料预算 243）。 -/
def exSaw13 : List (MergedBar Int) := mkFixedWidth [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]

/-- 回答 #2560 第 1 项的具体步数样本见证（仅限样本 `exSaw13`，不作一般性下界）：
在 `Chan.Defs.Base.disjointFractalPenRule` 配 `Chan.Defs.Base.newPenRule` 与
`Chan.Defs.Base.PenTiePolicy.preferLater` 下，分型数 `n = 11`、预算 `243`，经 `5` 次修补到达不动点。 -/
theorem witness_saw13_steps :
    repairStepsToFixpoint (disjointFractalPenRule newPenRule) exSaw13 .preferLater =
      (11, 243, some 5, true) := by
  decide

/-- L=14 爬山样本（n=11，燃料预算 243）。 -/
def exClimb14 : List (MergedBar Int) := mkFixedWidth [0, 1, 0, 1, 2, 0, 2, 0, 2, 1, 2, 1, 2, 1]

/-- 回答 #2560 第 1 项的具体步数样本见证（仅限样本 `exClimb14`，不作一般性下界）：
在 `Chan.Defs.Base.oldPenRule` 与 `Chan.Defs.Base.PenTiePolicy.preferLater` 下共 `6` 步到达不动点；
第 1 步链中心由 `[4]` 变为 `[2, 6]`，旧端点 4 的等值替身是 6，在取晚策略下秩由 `2` 升到 `3`
（升秩而非降秩，真实降秩见证见 `witness_climb14_preferEarlier_rank_drop`）。 -/
theorem witness_climb14_steps :
    repairStepsToFixpoint oldPenRule exClimb14 .preferLater = (11, 243, some 6, true) := by
  decide

/-- L=24 爬山样本（n=21，燃料预算 883）。 -/
def exClimb24 : List (MergedBar Int) :=
  mkFixedWidth [2, 3, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 0, 4, 1, 4, 2, 4, 2, 4, 2]

/-- 回答 #2560 第 1 项的具体步数样本见证（仅限样本 `exClimb24`，不作一般性下界）：
在 `Chan.Defs.Base.sixBarPenRule` 与 `Chan.Defs.Base.PenTiePolicy.preferLater` 下共 `14` 步到达不动点；
第 9 步链中心由 `[6, 13, 18]` 变为 `[3, 8, 13, 18]`，旧端点 6 的等值替身是 8，在取晚策略下秩由 `3`
升到 `4`（升秩而非降秩）。 -/
theorem witness_climb24_steps :
    repairStepsToFixpoint sixBarPenRule exClimb24 .preferLater = (21, 883, some 14, true) := by
  decide

/-! ## 第二部分：前端等值替身扩展的升秩核验与真实降秩见证 -/

/-- 回答 #2560 第 1 项势能注释的核验见证（仅限具体样本 `exClimb14`）：
在 `Chan.Defs.Base.oldPenRule` 与 `Chan.Defs.Base.PenTiePolicy.preferLater` 下，第 1 步前扩将链中心
`[4]` 变为 `[2, 6]`，旧端点 4 与替身 6 满足 `Chan.Defs.Base.penPivots.equalExtreme`，
`Chan.Proofs.PenInvariantsBudget.pivotRank` 由 `2` 升到 `3`，总势能由 `13` 升到 `28`。 -/
theorem witness_climb14_preferLater_rank_increase :
    prependRankStep oldPenRule exClimb14 .preferLater 0 =
      some ([4], [2, 6], true, 2, 3, 13, 28) := by
  rfl

/-- 回答 #2560 第 1 项势能注释的核验见证（仅限具体样本 `exClimb24`）：
在 `Chan.Defs.Base.sixBarPenRule` 与 `Chan.Defs.Base.PenTiePolicy.preferLater` 下，第 9 步前扩将
`[6, 13, 18]` 变为 `[3, 8, 13, 18]`，旧端点 6 的等值替身 8 在取晚策略下秩由 `3` 升到 `4`，
总势能由 `84` 升到 `110`。 -/
theorem witness_climb24_preferLater_rank_increase :
    prependRankStep sixBarPenRule exClimb24 .preferLater 8 =
      some ([6, 13, 18], [3, 8, 13, 18], true, 3, 4, 84, 110) := by
  rfl

/-- 回答 #2560 第 1 项势能论证的真实端点降秩见证（仅限具体样本 `exClimb14` 配取早策略）：
保持 `exClimb14` 与 `Chan.Defs.Base.oldPenRule` 不变，仅将破平策略改为
`Chan.Defs.Base.PenTiePolicy.preferEarlier`，第 1 步同样将链中心 `[4]` 前扩为 `[2, 6]`；
旧端点 4 与等值替身 6 满足 `Chan.Defs.Base.penPivots.equalExtreme`，其
`Chan.Proofs.PenInvariantsBudget.pivotRank` 确实由 `6` 降到 `5`，但新增端点带来至少 `n + 1` 的增量，
使 `Chan.Proofs.PenInvariantsBudget.chainPotential` 仍由 `17` 严格升到 `32`。 -/
theorem witness_climb14_preferEarlier_rank_drop :
    prependRankStep oldPenRule exClimb14 .preferEarlier 0 =
      some ([4], [2, 6], true, 6, 5, 17, 32) := by
  rfl

/-! ## 第三部分：饱和桥接单向性反例见证 -/

/-- 回答 #2560 第 1 项与第 2 项桥接方向的反向反例见证（仅限具体样本 `exSaw7`）：
`exSaw7` 在 `Chan.Defs.Base.oldPenRule` 下的折栈锚链已满足声明式饱和条件
`Chan.Defs.Base.penChoicesSaturated = true`，但在 `Chan.Defs.Base.PenTiePolicy.preferLater` 下
`Chan.Defs.Base.penPivots.penRepair` 仍返回 `some`（执行按先后破平的等值替换）。
这说明由不动点到 `Chan.Defs.Base.penChoicesSaturated` 为单向蕴含而非双向等价。 -/
theorem witness_choicesSaturated_not_fixpoint :
    let fs := scanLocalFractals exSaw7
    let init := anchorChain oldPenRule exSaw7
    penChoicesSaturated oldPenRule exSaw7 fs none init = true ∧
    (penPivots.penRepair .preferLater (penEdge oldPenRule exSaw7) fs none init).isSome = true := by
  decide

/-! ## 第四部分：R-10 开关可满足性与分离见证及对偶非平凡见证 -/

/-- R-10 分型区间开关为真与为假时均满足前提的正例点价合并列。 -/
def r10GoodBars : List (MergedBar Nat) :=
  mkPointBars [2, 0, 2, 4, 6, 8, 6, 4, 2, 0, 2, 4, 6, 8, 6]

/-- R-10 开关为假时满足前提、开关为真时被首边分型区间条件拦截的负例点价合并列。 -/
def r10BadBars : List (MergedBar Nat) :=
  mkPointBars [100, 0, 2, 4, 6, 8, 6, 4, 2, 0, 2, 4, 6, 8, 6]

/-- 计算点价样本在规则 `r` 下的分型中心、无包含、相邻成笔、主干 `ValidPenDecomp` 及两种破平输出是否等于全表。 -/
def r10CheckRow (bs : List (MergedBar Nat)) (r : PenRule) :
    List Nat × Bool × Bool × Bool × Bool × Bool :=
  let fs := scanLocalFractals bs
  (fs.map LocalFractal.center,
   decide (IsInclusionFree bs),
   decide (fs.IsChain (ValidPenPair r bs)),
   decide (ValidPenDecomp r bs fs),
   decide (penPivots r bs .preferEarlier = fs),
   decide (penPivots r bs .preferLater = fs))

/-- 回答 #2560 第 5 项（T-U1-2）与第 6 项（R-10）的可满足性与开关分离见证（仅限具体点价样本）：
在 `Chan.Defs.Base.newPenRule`（开关为假）与 `Chan.Defs.Base.disjointFractalPenRule` 配
`Chan.Defs.Base.newPenRule`（开关为真）下：正例 `r10GoodBars` 在两种开关下均无包含、相邻成笔、
全表满足 `Chan.Defs.Base.ValidPenDecomp` 且两种破平策略下的 `Chan.Defs.Base.penPivots` 均等于全表；
负例 `r10BadBars` 仍无包含且在开关为假时全部成立，但在开关为真时因首底窗最高价不严格低于随后顶窗最高价，
相邻成笔链、全表 `Chan.Defs.Base.ValidPenDecomp` 与两种破平输出等于全表均为假。 -/
theorem witness_r10_disjoint_switch_separation :
    let onRule := disjointFractalPenRule newPenRule
    newPenRule.requireDisjointFractal = false ∧
    onRule.requireDisjointFractal = true ∧
    r10CheckRow r10GoodBars newPenRule = ([1, 5, 9, 13], true, true, true, true, true) ∧
    r10CheckRow r10GoodBars onRule = ([1, 5, 9, 13], true, true, true, true, true) ∧
    r10CheckRow r10BadBars newPenRule = ([1, 5, 9, 13], true, true, true, true, true) ∧
    r10CheckRow r10BadBars onRule = ([1, 5, 9, 13], true, false, false, false, false) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 回答 #2560 第 3 项（INV-2）对偶映射非平凡见证（仅限具体点价样本 `[2, 9, 3]`）：
原序列经 `Chan.Defs.Base.scanLocalFractals` 扫描得到中心 1、极值 9 的顶分型，经
`Chan.Proofs.PenInvariantsDual.dualLocalFractal` 映射后确为中心 1、对偶还原价位为 9 的底分型。 -/
theorem witness_dual_top_to_bottom :
    (scanLocalFractals (mkPointBars [2, 9, 3])).map (fun x =>
      let y := dualLocalFractal x
      (x.kind == .top, y.kind == .bottom, x.center, y.center, x.extreme, OrderDual.ofDual y.extreme)) =
      [(true, true, 1, 1, 9, 9)] := by
  decide

end ChanTest.PenInvariantsWitnesses
