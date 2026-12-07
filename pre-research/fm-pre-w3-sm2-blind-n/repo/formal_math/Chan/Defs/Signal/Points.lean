module

public import Chan.Defs.Signal.Phase

@[expose] public section

namespace Chan.Defs.Signal

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
variable {P : Type _} [LinearOrder P]

/-- 由调用者比较同一分解、同一中枢前后的同向段。返回真表示末段力度衰减。
[053:28] 第一类买卖点，就是该级别的背驰点，这足以应付最大多数的情况，但有一种情况是不可以的，就是前面反复强调的小级别转大级别的情况。
[101:20] 第一类买卖点就是背驰点，第三类买卖点就是中枢破坏点，这都是很清楚的。 -/
abbrev StrengthJudge (P : Type _) [LinearOrder P] :=
  Decomposition P → Center P → Nat → Nat → Bool

/-- 买侧用升序，卖侧用反序，使同一判据可镜像使用。
[020:58] 缠中说禅走势中枢中心定理二：前后同级别的两个缠中说禅走势中枢，后GG<前DD，等价于下跌及其延续；后DD>前GG等价于上涨及其延续。后ZG<前ZD且后GG>=前DD，或后ZD>前ZG且后DD=<前GG，则等价于形成高级别的走势中枢。 -/
def ahead (side : Dir) (x y : P) : Bool :=
  match side with | .up => decide (y < x) | .down => decide (x < y)

/-- 指定方向的离开边界：向上看上沿，向下看下沿。
[020:54] 特别地，再定义ZG= min(g1、g2),ZD=max(d1、d2)，显然，[ZD，ZG]就是缠中说禅走势中枢的区间，由此有了如下定理： -/
def edge (side : Dir) (b : Bar P) : P := match side with | .up => b.hi | .down => b.lo

/-- 独立几何模板：起于界内，或从仍触界的前一段首次跳到界外；回试必须严格留在界外。 #2296 U-3 分别参数化跳空和实际终点口径。
模板用调用方给定的 `zone` 同时约束起点和突破边界。`thirdGeometry` 则区分前序波动凸包与核边界；
两者不互为失败后的替代判据。

[018:64] 某级别“缠中说禅走势中枢”的破坏，当且仅当一个次级别走势离开该“缠中说禅走势中枢”后，其后的次级别回抽走势不重新回到该“缠中说禅走势中枢”内。
[020:62] 注意，第三类买卖点比第一、二类要后知后觉，但如果抓得好，往往不用浪费盘整的时间，比较适合短线技术较好的资金，但一定要注意，并不是任何回调回抽都是第三类买卖点，必须是第一次。
[054:24] 当走势发展到d2时，一个1分钟级别的中枢就形成，区间是[d1,g1]。后面出现的线段，就要以该区间来决定是中枢震荡还是第三类买卖点。由于d1=g2，那么d2g2这段就属于[d1,g1]中枢的震荡。而到d3g3这段，显然已经不能触及[d1,g1]，所以g3就是第三类卖点。当然，如果前面d1>g2，那g2就是第三类卖点了。
-/
def BreakoutRetest (side : Dir) (zone : Bar P) (xs : List (Seg P)) (cut : Nat)
    (prices : Nat → Option (P × P)) (allowGapLeave useExitEndpoint : Bool) : Bool :=
  if cut < 2 then false else
    let i := cut-2
    match xs[i]?, xs[i+1]? with
    | some leave, some test =>
      let endpoints := if useExitEndpoint then prices i
        else some (edge side.flip leave.range, edge side leave.range)
      match endpoints with
      | none => false
      | some (entry, exit) =>
        let limit := edge side zone
        let startsInside := decide (zone.lo ≤ entry ∧ entry ≤ zone.hi)
        let firstGap := allowGapLeave && decide (0 < i) &&
          ahead side (edge side.flip leave.range) limit &&
          (xs[i-1]?.any fun prior => decide (overlaps zone prior.range))
        decide (leave.dir = side ∧ test.dir = side.flip) && (startsInside || firstGap) &&
          ahead side exit limit && ahead side (edge side.flip test.range) limit
    | _, _ => false

/-- #2320 裁定四：离开段的实际终点须严格越过核边界，创新极值由力度判定负责。 -/
def firstExit (z : Center P) (departure : Dir) (lastPrice : P) : Bool :=
  ahead departure lastPrice (edge departure z.core)

/-- 转折必须是已完成反向趋势的结束切点；最后中枢之后确有 c 段，并由同向比较段检验背驰。
在 `cut = origin` 处阶段恒为中阴；此处真正的准入约束是结束于该切点的 `Finished` 认证。
方向读取现状（#2555、#2570）：离开段沿用 #2320 裁定四读收笔方向
`Chan.Defs.Signal.Decomposition.closingDir?`（#2555 未重开此项既有裁定）；
连接段方向门逐段读取连接段起笔方向 `Chan.Defs.Alt.Seg.dir`；主干 `Chan.Defs.Dynamics.divJudge`
用整个连接窗比较力度，不依赖传入的连接段下标 `i`，仍依赖离开段下标 `j`
（规格见 `Chan.Defs.Dynamics.DivJudgeIndepOfIndex`）。
连接段的两个未定点原文未定，并列登记（参数化候选与主干组合充分相等见
`Chan.Proofs.DirectionReadersDefs.firstPointWith`、`Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq`、
`Chan.Proofs.DirectionReadersDefs.firstPointNoConnDir`、`Chan.Proofs.DirectionReadersDefs.firstPoint_noConnDir`、
`Chan.Proofs.DirectionReadersDefs.c9`，其中主干组合相等定理给的是充分条件、不主张唯一性），
留给 #2296 冻结时定：方向条件加在逐段、整段连接窗还是不设；读起笔方向、收笔方向还是净价格方向（及相应合取组合）。
[017:60] 因为某种类型的走势完成以后就会转化为其他类型的走势，对于下跌的走势来说，一旦完成，只能转化为上涨与盘整，因此，一旦能把握下跌走势转化的关节点买入，就在市场中占据了一个最有利的位置，而这个买点，就是前面反复强调的“第一类买点”；
[053:28] 第一类买卖点，就是该级别的背驰点，这足以应付最大多数的情况，但有一种情况是不可以的，就是前面反复强调的小级别转大级别的情况。 -/
def firstPoint (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) : Bool :=
  let trend := match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend
  decide (cut = d.origin ∧ phaseAt d cut = some .transition) &&
    d.ledger.completed.any fun b => decide (b.stop = cut ∧ classifyTrend b = some trend) &&
      match b.centers.reverse, d.closingDir? (cut-1), d.prices? (cut-1) with
      | z :: prev :: _, some closing, some (_,lastPrice) =>
        decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
          firstExit z side.flip lastPrice &&
          (List.range (z.start - prev.stop)).any fun n =>
            let i := prev.stop+n
            (d.steps[i]?).any fun connector =>
              decide (connector.dir = closing) && judge d z i (cut-1)
      | _, _, _ => false

/-- 下跌趋势完成处的一买。
[017:60] 因为某种类型的走势完成以后就会转化为其他类型的走势，对于下跌的走势来说，一旦完成，只能转化为上涨与盘整，因此，一旦能把握下跌走势转化的关节点买入，就在市场中占据了一个最有利的位置，而这个买点，就是前面反复强调的“第一类买点”；
[101:20] 第一类买卖点就是背驰点，第三类买卖点就是中枢破坏点，这都是很清楚的。 -/
def isFirstBuy (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) :=
  firstPoint d judge .up cut

/-- 上涨趋势完成处的一卖。
[017:70] “缠中说禅趋势转折定律”：任何级别的上涨转折都是由某级别的第一类卖点构成的；任何的下跌转折都是由某级别的第一类买点构成的。
[101:20] 第一类买卖点就是背驰点，第三类买卖点就是中枢破坏点，这都是很清楚的。 -/
def isFirstSell (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) :=
  firstPoint d judge .down cut

/-- 最强、次强、较弱；后两类由二类点是否严格优于一类点区分。
[101:28] 第二类买点刚好构成原来下跌的最后一个中枢开始的震荡走势的第三类买点，也就是第二、三类买点合一了，这是最强的走势，这情况，一般都对应V型反转的快速回升，是最有力度的。
[101:32] 第二类买点跌破第一类买点，也就是第二类买点比第一类买点低，这是完全可以的，这里一般都构成盘整背驰
[101:38] 这种情况下，第一、二、三买点，是依次向上，一个比一个高。 -/
inductive SecondStrength where
  | strongest | intermediate | weak
  deriving DecidableEq

/-- 最近同级枢的末覆盖段或紧随其后的跳空段通过 `thirdAt` 的时序门后可以离开。连续离开前的起价须在已见波动内。
与 `BreakoutRetest` 的固定区间模板不同，此处以先前波动校验起价，以中枢核校验离开和回试。

[020:62] 注意，第三类买卖点比第一、二类要后知后觉，但如果抓得好，往往不用浪费盘整的时间，比较适合短线技术较好的资金，但一定要注意，并不是任何回调回抽都是第三类买卖点，必须是第一次。
[054:24] 当走势发展到d2时，一个1分钟级别的中枢就形成，区间是[d1,g1]。后面出现的线段，就要以该区间来决定是中枢震荡还是第三类买卖点。由于d1=g2，那么d2g2这段就属于[d1,g1]中枢的震荡。而到d3g3这段，显然已经不能触及[d1,g1]，所以g3就是第三类卖点。当然，如果前面d1>g2，那g2就是第三类卖点了。
-/
def thirdGeometry (d : Decomposition P) (side : Dir) (cut : Nat) : Bool :=
  if cut < 2 then false else
    let i := cut-2
    match d.recent d.origin cut, d.prices? i with
    | some z, some (entry,_) =>
      z.thirdAt side d.steps i &&
        if i == z.stop then true
        else match d.steps.extract z.start i with
          | [] => false
          | a :: prior =>
            let hull := hullInterval a.range (prior.map Seg.range)
            decide (hull.lo ≤ entry ∧ entry ≤ hull.hi)
    | _, _ => false

/-- 版本四：一类点后的两段依次反弹、回试。强弱取实际终点；二三合一要求回试全段严格越过原中枢边界，单点相触不计。
一类点切点 `cut-2 = origin` 处的中阴门由 `firstPoint` 的 `Finished` 认证约束；
本函数另查二类点的切点 `cut` 是否仍在中阴。
现行 `Chan.Defs.Signal.secondStrength?` 及其买卖布尔投影只表达版本四在已有本级一类点之后的回试：给定分解和力度判定，锚点是二类切点前两段处的本级一类点；在仍属中阴、反弹与回试方向相合且所需价格与原末枢可读时，按回试与原末枢、锚点的价格关系分级。本级一类点为假时，该入口返回空。此空值不表示该级别没有二类买卖机会。第 53 课明确小转大可以没有本级一类点而仍有二类点。无本级一类点时采用何种锚、何时确认以及在何种级别和观察起点上分级，本次不作为唯一完整定义冻结。
[101:22] 其实，所谓第二类买点，就是第一类买点的次级别回抽结束后再次探底或回试的那个次级别走势的结束点。这个定义在前面说得很清楚。
[057:40] 如果那7当成是第一类买点，那么9就是第二类买点了，这符合次级别上，次级别下，不创新低或盘整背驰的定义，对比一下2点和9点，一卖一买，都是第二类的。
[101:28] 第二类买点刚好构成原来下跌的最后一个中枢开始的震荡走势的第三类买点，也就是第二、三类买点合一了，这是最强的走势，这情况，一般都对应V型反转的快速回升，是最有力度的。
[101:32] 第二类买点跌破第一类买点，也就是第二类买点比第一类买点低，这是完全可以的，这里一般都构成盘整背驰
[101:38] 这种情况下，第一、二、三买点，是依次向上，一个比一个高。 -/
def secondStrength? (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) : Option SecondStrength := do
  if cut < 3 || !(firstPoint d judge side (cut-2)) ||
      phaseAt d cut != some .transition then none else
    let rebound ← d.steps[cut-2]?
    let test ← d.steps[cut-1]?
    let (_,firstPrice) ← d.prices? (cut-3)
    let (_,secondPrice) ← d.prices? (cut-1)
    let z ← d.recent 0 (cut-2)
    if rebound.dir != side || test.dir != side.flip then none
    else if ahead side (edge side.flip test.range) (edge side z.core)
      then some .strongest
    else if ahead side secondPrice firstPrice then some .intermediate
    else some .weak

/-- 中阴阶段，一买后次级别上、次级别下的结束点。
本函数是 `Chan.Defs.Signal.secondStrength?` 在买侧（`Chan.Defs.Alt.Dir.up`）的布尔投影，覆盖域同 `Chan.Defs.Signal.secondStrength?` 文档串所述，为假不表示该级别没有二类买卖机会。
[101:22] 其实，所谓第二类买点，就是第一类买点的次级别回抽结束后再次探底或回试的那个次级别走势的结束点。这个定义在前面说得很清楚。 -/
def isSecondBuy (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) :=
  (secondStrength? d judge .up cut).isSome

/-- 二卖使用完全相同的次级别时序，价格比较反序。
本函数是 `Chan.Defs.Signal.secondStrength?` 在卖侧（`Chan.Defs.Alt.Dir.down`）的布尔投影，覆盖域同 `Chan.Defs.Signal.secondStrength?` 文档串所述，为假不表示该级别没有二类买卖机会。
[017:66] “缠中说禅买卖点定律一”：任何级别的第二类买卖点都由次级别相应走势的第一类买点构成。
[101:22] 其实，所谓第二类买点，就是第一类买点的次级别回抽结束后再次探底或回试的那个次级别走势的结束点。这个定义在前面说得很清楚。 -/
def isSecondSell (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) :=
  (secondStrength? d judge .down cut).isSome

/-- 在所选观察阶段，确立后的最近同级枢由震荡转入离开；离开前必须处于震荡。
[018:64] 某级别“缠中说禅走势中枢”的破坏，当且仅当一个次级别走势离开该“缠中说禅走势中枢”后，其后的次级别回抽走势不重新回到该“缠中说禅走势中枢”内。
[020:62] 注意，第三类买卖点比第一、二类要后知后觉，但如果抓得好，往往不用浪费盘整的时间，比较适合短线技术较好的资金，但一定要注意，并不是任何回调回抽都是第三类买卖点，必须是第一次。
[054:24] 当走势发展到d2时，一个1分钟级别的中枢就形成，区间是[d1,g1]。后面出现的线段，就要以该区间来决定是中枢震荡还是第三类买卖点。由于d1=g2，那么d2g2这段就属于[d1,g1]中枢的震荡。而到d3g3这段，显然已经不能触及[d1,g1]，所以g3就是第三类卖点。当然，如果前面d1>g2，那g2就是第三类卖点了。 -/
def thirdPoint (d : Decomposition P) (side : Dir) (cut : Nat) : Bool :=
  thirdGeometry d side cut && decide (phaseAt d cut = some .departure) &&
    decide (phaseAt d (cut-2) = some .oscillation)

/-- 次级别离开与第一次回试。相触按第 54 课仍归震荡。
第 20 课本条字面与 #2295 分叉 4 相反，主线按下列第 54 课第 24 行的严格不等号。
[020:60] 一个次级别走势类型向上离开缠中说禅走势中枢，然后以一个次级别走势类型回试，其低点不跌破ZG，则构成第三类买点
[054:24] 当走势发展到d2时，一个1分钟级别的中枢就形成，区间是[d1,g1]。后面出现的线段，就要以该区间来决定是中枢震荡还是第三类买卖点。由于d1=g2，那么d2g2这段就属于[d1,g1]中枢的震荡。而到d3g3这段，显然已经不能触及[d1,g1]，所以g3就是第三类卖点。当然，如果前面d1>g2，那g2就是第三类卖点了。 -/
def isThirdBuy (d : Decomposition P) (cut : Nat) :=
  decide (0 < d.depth) && thirdPoint d .up cut

/-- 次级别向下破核后，首个向上回试严格留在核下方。
[018:64] 某级别“缠中说禅走势中枢”的破坏，当且仅当一个次级别走势离开该“缠中说禅走势中枢”后，其后的次级别回抽走势不重新回到该“缠中说禅走势中枢”内。
[054:24] 当走势发展到d2时，一个1分钟级别的中枢就形成，区间是[d1,g1]。后面出现的线段，就要以该区间来决定是中枢震荡还是第三类买卖点。由于d1=g2，那么d2g2这段就属于[d1,g1]中枢的震荡。而到d3g3这段，显然已经不能触及[d1,g1]，所以g3就是第三类卖点。当然，如果前面d1>g2，那g2就是第三类卖点了。 -/
def isThirdSell (d : Decomposition P) (cut : Nat) :=
  decide (0 < d.depth) && thirdPoint d .down cut

/-- 基底不可再分，以相邻两个基底段判类三买。
[017:40] 按照量子力学，物质之分是有极限的，同样，级别之次也不可能无限，在实际之中，对最后不能分解的级别，其缠中说禅走势中枢就不能用“至少三个连续次级别走势类型所重叠”定义，而定义为至少三个该级别单位K线重叠部分。
[054:24] 当走势发展到d2时，一个1分钟级别的中枢就形成，区间是[d1,g1]。后面出现的线段，就要以该区间来决定是中枢震荡还是第三类买卖点。由于d1=g2，那么d2g2这段就属于[d1,g1]中枢的震荡。而到d3g3这段，显然已经不能触及[d1,g1]，所以g3就是第三类卖点。当然，如果前面d1>g2，那g2就是第三类卖点了。 -/
def isPseudoThirdBuy (d : Decomposition P) (cut : Nat) :=
  decide (d.depth = 0) && thirdPoint d .up cut

/-- 基底段作离开与回试，反向判类三卖。
[017:40] 按照量子力学，物质之分是有极限的，同样，级别之次也不可能无限，在实际之中，对最后不能分解的级别，其缠中说禅走势中枢就不能用“至少三个连续次级别走势类型所重叠”定义，而定义为至少三个该级别单位K线重叠部分。
[054:24] 当走势发展到d2时，一个1分钟级别的中枢就形成，区间是[d1,g1]。后面出现的线段，就要以该区间来决定是中枢震荡还是第三类买卖点。由于d1=g2，那么d2g2这段就属于[d1,g1]中枢的震荡。而到d3g3这段，显然已经不能触及[d1,g1]，所以g3就是第三类卖点。当然，如果前面d1>g2，那g2就是第三类卖点了。 -/
def isPseudoThirdSell (d : Decomposition P) (cut : Nat) :=
  decide (d.depth = 0) && thirdPoint d .down cut

/-- 在线版：在触边段结束时即可判断；以最近中枢的阶段与实际终点为准。
方向读取现状与耦合（#2555、#2570）：本函数读取触边段起笔方向 `Chan.Defs.Alt.Seg.dir`
（对应参数化定义与主干组合充分相等见 `Chan.Proofs.DirectionReadersDefs.oscillationPointWith` 与
`Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq`，不主张唯一性）。
在正深度经 `Chan.Defs.Signal.Decomposition.ofTowerStage?` 由采用 `Chan.Defs.Level.CoarseDirPolicy.firstSegment` 的
`Chan.Defs.Level.LevelTower` 成功提取的分解上，若 `0 < cut < d.steps.length`、触边段 `cut - 1` 对应底层块长为偶数（由
`Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd` 等价于起笔与收笔不同），且该侧现行在线震荡点为真，
则该侧即时后继段的起笔方向门为假，从而这一次同侧现行确认版 `Chan.Defs.Signal.isConfirmedOscillationBuy` 或
`Chan.Defs.Signal.isConfirmedOscillationSell` 为假（见
`Chan.Proofs.DirectionReadersCoupling.tower_even_next_open_eq` 与
`Chan.Proofs.DirectionReadersCoupling.oscillation_open_blocks_confirmation_on_even`）。
在上述正深度成功提取的分解上，若 `0 < cut < d.steps.length`，且改读收笔后的同侧在线震荡点
（`Chan.Proofs.DirectionReadersDefs.oscillationPoint_close`）为真，则该侧的后继起笔方向门自动为真；
此结论不要求偶数块（见 `Chan.Proofs.DirectionReadersCoupling.oscillation_close_guarantees_confirmation`）。
以下三个未定点原文未定，并列登记（见 `Chan.Proofs.DirectionReadersDefs.oscillationPointWith`、
`Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith`、`Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith`），
留给 #2296 冻结时定：在线版触边段读哪个方向量；确认版后继段读哪个方向量；
是否接受在线成立而确认版在偶数触边块上不可用。

[101:42] 注意，只有在这回升的中阴状态下才有第一、二类买点，中阴状态结束后，所有的中枢震荡只存在第三类买卖点以及中枢震荡的买卖点，就不存在第一、二类买卖点了。
-/
def oscillationPoint (d : Decomposition P) (side : Dir) (cut : Nat) : Bool :=
  decide (0 < cut ∧ phaseAt d cut = some .oscillation) &&
    match d.recent d.origin cut, d.steps[cut-1]?, d.prices? (cut-1) with
    | some z, some a, some (_, p) =>
      decide (a.dir = side.flip ∧ z.extendsWith a) && !ahead side p (edge side.flip z.core)
    | _, _, _ => false

/-- 围绕当前核下边界的在线买点。

[101:42] 注意，只有在这回升的中阴状态下才有第一、二类买点，中阴状态结束后，所有的中枢震荡只存在第三类买卖点以及中枢震荡的买卖点，就不存在第一、二类买卖点了。
-/
def isOscillationBuy (d : Decomposition P) (cut : Nat) := oscillationPoint d .up cut

/-- 围绕当前核上边界的在线卖点。

[101:42] 注意，只有在这回升的中阴状态下才有第一、二类买点，中阴状态结束后，所有的中枢震荡只存在第三类买卖点以及中枢震荡的买卖点，就不存在第一、二类买卖点了。
-/
def isOscillationSell (d : Decomposition P) (cut : Nat) := oscillationPoint d .down cut

/-- 后继反转段已完成的确认版；不要求前后端点相接。
本函数检查在线版 `Chan.Defs.Signal.isOscillationBuy` 与后继段 `cut` 的起笔方向 `Chan.Defs.Alt.Seg.dir` 为
`Chan.Defs.Alt.Dir.up`（对应参数化定义与主干组合充分相等见
`Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith` 与
`Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith_main_eq`，不主张唯一性）。
在正深度经 `Chan.Defs.Signal.Decomposition.ofTowerStage?` 由采用 `Chan.Defs.Level.CoarseDirPolicy.firstSegment` 的
`Chan.Defs.Level.LevelTower` 成功提取的分解上，若 `0 < cut < d.steps.length`、触边段 `cut - 1` 对应底层块长为偶数，
且在线震荡买点为真，则买侧后继起笔方向门为假，从而这一次本确认版为假（见
`Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd`、
`Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq`、
`Chan.Proofs.DirectionReadersCoupling.tower_even_next_open_eq` 与
`Chan.Proofs.DirectionReadersCoupling.oscillation_open_blocks_confirmation_on_even`）。
以下三个未定点原文未定，并列登记，留给 #2296 冻结时定：在线版触边段读哪个方向量；
确认版后继段读哪个方向量；是否接受在线成立而确认版在偶数触边块上不可用。 -/
def isConfirmedOscillationBuy (d : Decomposition P) (cut : Nat) : Bool :=
  isOscillationBuy d cut && (d.steps[cut]?).any (fun s => s.dir == .up)

/-- 后继向下段完成后确认震荡卖点。
本函数检查在线版 `Chan.Defs.Signal.isOscillationSell` 与后继段 `cut` 的起笔方向 `Chan.Defs.Alt.Seg.dir` 为
`Chan.Defs.Alt.Dir.down`（对应参数化定义与主干组合充分相等见
`Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith` 与
`Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith_main_eq`，不主张唯一性）。
在正深度经 `Chan.Defs.Signal.Decomposition.ofTowerStage?` 由采用 `Chan.Defs.Level.CoarseDirPolicy.firstSegment` 的
`Chan.Defs.Level.LevelTower` 成功提取的分解上，若 `0 < cut < d.steps.length`、触边段 `cut - 1` 对应底层块长为偶数，
且在线震荡卖点为真，则卖侧后继起笔方向门为假，从而这一次本确认版为假（见
`Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd`、
`Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq`、
`Chan.Proofs.DirectionReadersCoupling.tower_even_next_open_eq` 与
`Chan.Proofs.DirectionReadersCoupling.oscillation_open_blocks_confirmation_on_even`）。
以下三个未定点原文未定，并列登记，留给 #2296 冻结时定：在线版触边段读哪个方向量；
确认版后继段读哪个方向量；是否接受在线成立而确认版在偶数触边块上不可用。 -/
def isConfirmedOscillationSell (d : Decomposition P) (cut : Nat) : Bool :=
  isOscillationSell d cut && (d.steps[cut]?).any (fun s => s.dir == .down)

end Chan.Defs.Signal
