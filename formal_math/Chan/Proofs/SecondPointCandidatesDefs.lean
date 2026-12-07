module

public import Chan.Defs.Signal.Points
public import Chan.Defs.Dynamics.Divergence

/-!
# #2597 二类买卖点候选入口参数化定义与基础性质（Refs #2604）

本模块收纳票 #2597 研究稿 `Defs.lean` 中被一般性定理陈述直接依赖的候选入口参数化定义，
以及四条基础入口定理（研究稿 3 条与独审 `Audit2597.allWith_needPrior` 1 条）。

## 口径说明（以 #2597 结论为准）

1. 本模块不修改 `Chan/Defs/` 下任何受锁声明。下述参数化定义与具名配置均为 #2597
   未落地的候选读法，仅用于研究对照与一般性定理陈述，不构成主干现行定义。
2. 主干现行声明为 `Chan.Defs.Signal.secondStrength?`（及买卖布尔投影
   `Chan.Defs.Signal.isSecondBuy`、`Chan.Defs.Signal.isSecondSell`），覆盖已有本级一类点
   之后的回试（`c0_eq_main` 证宇宙 0 上 `cfgC0` 与之逐点相等；`main_none_of_not_firstPoint`
   证本级一类点为假时主干返回 `none`）。
3. 四个可分别设置的参数维度（锚点、回试、阶段、先导枢）彼此并非逻辑独立（例如形态回拉锚本身要求前枢），
   且 `secondStrengthWith`（研究稿称 C7）仅承载研究稿自身配置，不覆盖独审补出的三类仅用于见证的候选入口
   （放于 `ChanTest.Fm2597AuditCandidatesWitnesses`）；可配置不等于任一配置获正文认证。
4. 仅供见证使用的无中阴门配置（`cfgC4b`、`cfgC5b`）置于 `ChanTest.Fm2597SmallToBigWitnesses`，
   独审补出的三个入口（`fromLeave`、`fromEvent`、`firstAtEnd`）置于
   `ChanTest.Fm2597AuditCandidatesWitnesses`。
5. 四项按用途淘汰均针对特定用途，不否定所涉主干谓词：把现行入口 `cfgC0` 当作全称定义；
   把以事后小转大谓词为锚的 `cfgC1a`、`cfgC1b` 当作在线入口；把去掉中阴门的变体当作同一观察级别、
   同一阶段的严格二类标签；把 `cfgC4a` 当作单一全称定义。
   其余并列登记的候选（研究稿 `cfgC2a`、`cfgC2aPos`、`cfgC2b`、`cfgC3`、`cfgC5a`、`cfgC6`
   及独审三个补入口）并列留档，完整性未定。
-/

@[expose] public section

namespace Chan.Proofs.SecondPointCandidatesDefs

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry

universe u

/-- #2597 未落地候选读法回调接口：由调用方比较同一分解上转折前段 `prevIdx` 与回试段 `testIdx`
在目标方向 `side`（买侧比较下跌段，卖侧比较上涨段）上是否满足回试盘整背驰条件。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
abbrev RetestConsolJudge (P : Type u) [LinearOrder P] :=
  Decomposition P → Dir → Nat → Nat → Bool

/-- #2597 未落地候选读法上下文：较小级别一类点锚的显式输入（不要求 `dSub.depth` 恰好比主层低一级）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
structure SubFirstCtx (P : Type u) [LinearOrder P] where
  dSub : Decomposition P
  subJudge : StrengthJudge P
  subCut : Nat

/-- #2597 未落地候选读法上下文：固定在 `ℚ` 上以复用主干 `DivAnalysis` 与 `ForceSpec` 的动力学输入。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
structure DynamicsCtx where
  rule : BlockRule.{0}
  analyse : DivAnalysis rule
  small : Nat
  subSince : Nat
  bigSince : Nat
  h : List ℚ
  tail : List ℚ
  subSpec : ForceSpec
  bigSpec : ForceSpec
  mode : ForceCompareMode

/-- #2597 未落地候选读法枚举：纯序核锚点策略（不依赖 `ℚ` 动力学分析器）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
inductive CoreAnchorPolicy where
  /-- 对应主干现行入口 `Chan.Defs.Signal.secondStrength?` 的锚：要求本级 `firstPoint d judge side (cut - 2) = true`。 -/
  | sameLevelFirst
  /-- 对应并列候选 C2a / C2aPos：要求较小级别 `dSub` 上存在与 `cut - 3` 原始右端索引对齐的 `firstPoint`。 -/
  | subLevelFirst
  /-- 对应并列候选 C3：要求本级完成反向趋势块终止于 `cut - 2` 并通过 `firstExit`，去掉本级 `judge` 与连接段遍历。 -/
  | completedTurnNoDiv
  /-- 对应纯形态专项候选 C4a（及相关变体）：要求存在前枢 `z`、锚前段末价出核且反弹末价回到或越过该侧核边。 -/
  | morphPullbackCenter
  /-- 对应并列候选 C5a / C6（及相关变体）：仅要求 `3 ≤ cut` 且锚前段 `cut - 3` 收笔方向为 `side.flip`。 -/
  | localTurnExtreme
  deriving DecidableEq

/-- #2597 未落地候选读法枚举：完整锚点策略（在纯序核基础上补充 `DivOnline` 与两个事后小转大谓词）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
inductive FullAnchorPolicy where
  | core (p : CoreAnchorPolicy)
  /-- 对应并列候选 C2b：要求较小级别 `small < d.depth` 在截至锚前段右端的前缀上 `DivOnline = true`。 -/
  | subLevelDivOnline
  /-- 对应 C1a（按在线用途淘汰）：事后锚，使用主干 `Chan.Defs.Dynamics.SmallDivTriggersBigTurn`。 -/
  | smallDivTurnExPost
  /-- 对应 C1b（按在线用途淘汰）：事后锚，使用主干 `Chan.Defs.Dynamics.TurnWithoutSameLevelDiv`。 -/
  | turnNoSameDivExPost
  deriving DecidableEq

/-- #2597 未落地候选读法枚举：回试段准入策略（比较锚前段与回试段实际末价，非完整段包络极值）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
inductive RetestPolicy where
  /-- 纯位置版：不附加不破锚端末价或盘整背驰门槛。 -/
  | positionOnly
  /-- 不创新极值版：回试段实际末价不得严格突破锚前段实际末价（平价放行）。 -/
  | noNewExtreme
  /-- 不创新极值或盘整背驰回调为真（平价放行）。 -/
  | noNewExtremeOrConsolDiv
  deriving DecidableEq

/-- #2597 未落地候选读法枚举：阶段门槛策略。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
inductive PhasePolicy where
  /-- 要求 `phaseAt d cut = some .transition`。 -/
  | requireTransition
  /-- 不设中阴阶段门槛（用作同一观察级别、同一阶段严格二类标签时按用途淘汰）。 -/
  | anyPhase
  deriving DecidableEq

/-- #2597 未落地候选读法枚举：先导中枢策略（允许无前枢不等于允许少于三段）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
inductive CenterPolicy where
  /-- 同主干现行 `Chan.Defs.Signal.secondStrength?`：要求 `d.recent 0 (cut - 2) = some z`。 -/
  | requirePriorCenter
  /-- 有前枢按三档分级；无前枢时跳过 `.strongest`，按末价关系分 `.intermediate` 或 `.weak`。 -/
  | optionalPriorCenter
  deriving DecidableEq

/-- #2597 未落地候选读法组合配置（完整族，四个可分别设置的参数维度）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
structure SecondConfig where
  anchor : FullAnchorPolicy
  retest : RetestPolicy
  phase : PhasePolicy
  center : CenterPolicy
  deriving DecidableEq

/-- #2597 未落地候选读法组合配置（纯序核）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
structure CoreSecondConfig where
  anchor : CoreAnchorPolicy
  retest : RetestPolicy
  phase : PhasePolicy
  center : CenterPolicy
  deriving DecidableEq

section CoreDefs

variable {P : Type u} [LinearOrder P]

/-- #2597 未落地候选 C3 锚：保留 `Chan.Defs.Signal.firstPoint` 的完成反向趋势块、阶段与 `firstExit` 检查，
去掉本级力度回调 `judge` 与连接段遍历（不检验无背驰，本级有背驰时亦可通过）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def completedTurnNoDiv (d : Decomposition P) (side : Dir) (cut : Nat) : Bool :=
  let trend := match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend
  decide (cut = d.origin ∧ phaseAt d cut = some .transition) &&
    d.ledger.completed.any fun b => decide (b.stop = cut ∧ classifyTrend b = some trend) &&
      match b.centers.reverse, d.closingDir? (cut - 1), d.prices? (cut - 1) with
      | z :: prev :: _, some closing, some (_, lastPrice) =>
        decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
          firstExit z side.flip lastPrice
      | _, _, _ => false

/-- #2597 未落地候选 C2a / C2aPos 锚：要求较小级别（`ctx.dSub.depth < d.depth`，不要求恰好低一级）
上存在 `firstPoint`，且其末段原始右端索引与本级锚前段 `cut - 3` 的原始右端索引相等（未比较端价或同塔来源）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def subFirstAnchor (d : Decomposition P) (ctx : SubFirstCtx P) (side : Dir) (cut : Nat) : Bool :=
  if cut < 3 then false else
    decide (ctx.dSub.depth < d.depth ∧ 0 < ctx.subCut) &&
      firstPoint ctx.dSub ctx.subJudge side ctx.subCut &&
      decide (ctx.dSub.steps[ctx.subCut - 1]?.map (fun s => s.source.last) =
              d.steps[cut - 3]?.map (fun s => s.source.last))

/-- #2597 未落地候选 C4 锚：检查存在最近前枢 `z`、锚前段实际末价严格出核，
且反弹段实际末价回到或越过该侧核边（未检索此前全部离开以验证首次，是否等同于第 72 课操作法未定）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def morphPullbackAnchor (d : Decomposition P) (side : Dir) (cut : Nat) : Bool :=
  if cut < 3 then false else
    match d.recent 0 (cut - 2), d.prices? (cut - 3), d.prices? (cut - 2) with
    | some z, some (_, firstPrice), some (_, reboundExit) =>
      firstExit z side.flip firstPrice &&
        !ahead side.flip reboundExit (edge side.flip z.core)
    | _, _, _ => false

/-- #2597 未落地候选 C5 / C6 局部锚：仅检查 `3 ≤ cut` 与锚前段 `cut - 3` 的收笔方向为 `side.flip`，
不检查 `d.origin = cut - 2`，也不检验几何极值。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def localTurnAnchor (d : Decomposition P) (side : Dir) (cut : Nat) : Bool :=
  if cut < 3 then false else
    d.closingDir? (cut - 3) == some side.flip

/-- #2597 未落地候选纯序核锚点分派。主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def evalCoreAnchor (ap : CoreAnchorPolicy) (d : Decomposition P) (judge : StrengthJudge P)
    (subCtx? : Option (SubFirstCtx P)) (side : Dir) (cut : Nat) : Bool :=
  match ap with
  | .sameLevelFirst => firstPoint d judge side (cut - 2)
  | .subLevelFirst =>
    match subCtx? with
    | some ctx => subFirstAnchor d ctx side cut
    | none => false
  | .completedTurnNoDiv => completedTurnNoDiv d side (cut - 2)
  | .morphPullbackCenter => morphPullbackAnchor d side cut
  | .localTurnExtreme => localTurnAnchor d side cut

/-- #2597 未落地候选回试门求值（比较 `firstPrice` 与 `secondPrice` 两个实际末价）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def evalRetest (rp : RetestPolicy) (d : Decomposition P) (consol : RetestConsolJudge P)
    (side : Dir) (cut : Nat) (firstPrice secondPrice : P) : Bool :=
  match rp with
  | .positionOnly => true
  | .noNewExtreme => !ahead side.flip secondPrice firstPrice
  | .noNewExtremeOrConsolDiv =>
    !ahead side.flip secondPrice firstPrice || consol d side (cut - 3) (cut - 1)

/-- #2597 未落地候选阶段门求值。主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def evalPhase (pp : PhasePolicy) (d : Decomposition P) (cut : Nat) : Bool :=
  match pp with
  | .requireTransition => phaseAt d cut == some .transition
  | .anyPhase => true

/-- #2597 未落地候选强弱分级辅助（纯序多态；平价且未达最强时按本实现归 `.weak`，正文未指定平价或无前枢档位）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def classifySecondStrength (cp : CenterPolicy) (d : Decomposition P) (side : Dir)
    (cut : Nat) (test : Seg P) (firstPrice secondPrice : P) : Option SecondStrength :=
  match d.recent 0 (cut - 2) with
  | some z =>
    if ahead side (edge side.flip test.range) (edge side z.core) then some .strongest
    else if ahead side secondPrice firstPrice then some .intermediate
    else some .weak
  | none =>
    match cp with
    | .requirePriorCenter => none
    | .optionalPriorCenter =>
      if ahead side secondPrice firstPrice then some .intermediate
      else some .weak

/-- #2597 未落地候选纯序多态参数化入口核（反弹与回试段均读取起笔方向 `Seg.dir`）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`（宇宙 0 上与 `cfgC0` 逐点相等，见 `c0_eq_main`）。 -/
def secondStrengthCore (cfg : CoreSecondConfig) (d : Decomposition P) (judge : StrengthJudge P)
    (consol : RetestConsolJudge P) (subCtx? : Option (SubFirstCtx P))
    (side : Dir) (cut : Nat) : Option SecondStrength :=
  if cut < 3 || !evalCoreAnchor cfg.anchor d judge subCtx? side cut ||
      !evalPhase cfg.phase d cut then none
  else
    match d.steps[cut - 2]?, d.steps[cut - 1]?, d.prices? (cut - 3), d.prices? (cut - 1) with
    | some rebound, some test, some (_, firstPrice), some (_, secondPrice) =>
      if rebound.dir != side || test.dir != side.flip then none
      else if !evalRetest cfg.retest d consol side cut firstPrice secondPrice then none
      else classifySecondStrength cfg.center d side cut test firstPrice secondPrice
    | _, _, _, _ => none

/-- #2597 未落地候选纯序多态布尔投影。主干分档入口为 Chan.Defs.Signal.secondStrength?，其买卖布尔投影分别为 isSecondBuy、isSecondSell。 -/
def secondPointCore (cfg : CoreSecondConfig) (d : Decomposition P) (judge : StrengthJudge P)
    (consol : RetestConsolJudge P) (subCtx? : Option (SubFirstCtx P))
    (side : Dir) (cut : Nat) : Bool :=
  (secondStrengthCore cfg d judge consol subCtx? side cut).isSome

end CoreDefs

section FullDefs

/-- #2597 未落地候选动力学锚点求值（在 `ℚ` 上接入 `DivOnline`、`SmallDivTriggersBigTurn` 与
`TurnWithoutSameLevelDiv`）。主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def evalFullAnchor (ap : FullAnchorPolicy) (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side : Dir) (cut : Nat) : Bool :=
  match ap with
  | .core cp => evalCoreAnchor cp d judge subCtx? side cut
  | .subLevelDivOnline =>
    if cut < 3 then false else
      match dynCtx?, d.steps[cut - 3]? with
      | some ctx, some prev =>
        let turn := prev.source.last
        decide (ctx.small < d.depth) &&
          DivOnline ctx.rule ctx.analyse ctx.small ctx.subSince
            (ctx.h.take (turn + 1)) side.flip ctx.subSpec ctx.mode
      | _, _ => false
  | .smallDivTurnExPost =>
    if cut < 3 then false else
      match dynCtx?, d.steps[cut - 3]? with
      | some ctx, some prev =>
        let turn := prev.source.last
        let hTurn := ctx.h.take (turn + 1)
        let tailFromTurn := ctx.h.drop (turn + 1) ++ ctx.tail
        SmallDivTriggersBigTurn ctx.rule ctx.analyse ctx.small d.depth ctx.subSince
          turn hTurn tailFromTurn side.flip ctx.subSpec ctx.mode
      | _, _ => false
  | .turnNoSameDivExPost =>
    if cut < 3 then false else
      match dynCtx?, d.steps[cut - 3]? with
      | some ctx, some prev =>
        let turn := prev.source.last
        let hTurn := ctx.h.take (turn + 1)
        let tailFromTurn := ctx.h.drop (turn + 1) ++ ctx.tail
        TurnWithoutSameLevelDiv ctx.rule ctx.analyse d.depth ctx.bigSince
          hTurn tailFromTurn side.flip ctx.bigSpec ctx.mode
      | _, _ => false

/-- #2597 未落地候选完整参数化入口族（研究稿记为 C7；仅作研究配置承载接口，不是独立判据，
且不表达独审补出的三类新锚族）。主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def secondStrengthWith (cfg : SecondConfig) (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (consol : RetestConsolJudge ℚ) (subCtx? : Option (SubFirstCtx ℚ))
    (dynCtx? : Option DynamicsCtx) (side : Dir) (cut : Nat) : Option SecondStrength :=
  if cut < 3 || !evalFullAnchor cfg.anchor d judge subCtx? dynCtx? side cut ||
      !evalPhase cfg.phase d cut then none
  else
    match d.steps[cut - 2]?, d.steps[cut - 1]?, d.prices? (cut - 3), d.prices? (cut - 1) with
    | some rebound, some test, some (_, firstPrice), some (_, secondPrice) =>
      if rebound.dir != side || test.dir != side.flip then none
      else if !evalRetest cfg.retest d consol side cut firstPrice secondPrice then none
      else classifySecondStrength cfg.center d side cut test firstPrice secondPrice
    | _, _, _, _ => none

/-- #2597 未落地候选完整参数化布尔投影。主干分档入口为 Chan.Defs.Signal.secondStrength?，其买卖布尔投影分别为 isSecondBuy、isSecondSell。 -/
def secondPointWith (cfg : SecondConfig) (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (consol : RetestConsolJudge ℚ) (subCtx? : Option (SubFirstCtx ℚ))
    (dynCtx? : Option DynamicsCtx) (side : Dir) (cut : Nat) : Bool :=
  (secondStrengthWith cfg d judge consol subCtx? dynCtx? side cut).isSome

/-- #2597 未落地候选组合入口辅助：先查主干现行 `Chan.Defs.Signal.secondStrength?`，
为 `none` 时才求值 `secondStrengthWith altCfg`（用于形式分析分域兼容性，见 `combinedOnFirst` 与 `combinedPartition`）。 -/
def secondStrengthCombined (altCfg : SecondConfig) (d : Decomposition ℚ) (judge : StrengthJudge ℚ)
    (consol : RetestConsolJudge ℚ) (subCtx? : Option (SubFirstCtx ℚ))
    (dynCtx? : Option DynamicsCtx) (side : Dir) (cut : Nat) : Option SecondStrength :=
  match secondStrength? d judge side cut with
  | some s => some s
  | none => secondStrengthWith altCfg d judge consol subCtx? dynCtx? side cut

end FullDefs

/-! ### 一般性定理依赖的具名候选配置 -/

/-- #2597 配置 C0：这是 #2597 对现行子入口的研究配置，与 Chan.Defs.Signal.secondStrength? 等值；淘汰的是它覆盖全部二类点的读法。 -/
def cfgC0 : CoreSecondConfig :=
  ⟨.sameLevelFirst, .positionOnly, .requireTransition, .requirePriorCenter⟩

/-- #2597 配置 C1a：以事后谓词 `Chan.Defs.Dynamics.SmallDivTriggersBigTurn` 为锚、带回试门与中阴门、
先导枢可选（主干事后谓词照旧保留）。这是 #2597 未落地的研究配置，主干现行二类入口为 Chan.Defs.Signal.secondStrength?；淘汰仅针对在线用途。 -/
def cfgC1a : SecondConfig :=
  ⟨.smallDivTurnExPost, .noNewExtremeOrConsolDiv, .requireTransition, .optionalPriorCenter⟩

/-- #2597 配置 C1b：以事后谓词 `Chan.Defs.Dynamics.TurnWithoutSameLevelDiv` 为锚、带回试门与中阴门、
先导枢可选（主干事后谓词照旧保留）。这是 #2597 未落地的研究配置，主干现行二类入口为 Chan.Defs.Signal.secondStrength?；淘汰仅针对在线用途。 -/
def cfgC1b : SecondConfig :=
  ⟨.turnNoSameDivExPost, .noNewExtremeOrConsolDiv, .requireTransition, .optionalPriorCenter⟩

/-- #2597 并列候选 C2a：以较小级别一类点与锚前段右端对齐为锚、带回试门与中阴门、先导枢可选（未落地，完整性未定）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def cfgC2a : CoreSecondConfig :=
  ⟨.subLevelFirst, .noNewExtremeOrConsolDiv, .requireTransition, .optionalPriorCenter⟩

/-- #2597 并列候选 C2aPos：以较小级别一类点与锚前段右端对齐为锚、纯位置版、带中阴门、先导枢可选（未落地，完整性未定）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def cfgC2aPos : CoreSecondConfig :=
  ⟨.subLevelFirst, .positionOnly, .requireTransition, .optionalPriorCenter⟩

/-- #2597 并列候选 C2b：以转折前缀上的较小级别 `DivOnline` 为锚、带回试门与中阴门、先导枢可选（未落地，完整性未定）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def cfgC2b : SecondConfig :=
  ⟨.subLevelDivOnline, .noNewExtremeOrConsolDiv, .requireTransition, .optionalPriorCenter⟩

/-- #2597 并列候选 C3：以本级完成反向趋势块（去本级力度门与连接段遍历）为锚、带回试门、中阴门与需前枢（未落地，完整性未定）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def cfgC3 : CoreSecondConfig :=
  ⟨.completedTurnNoDiv, .noNewExtremeOrConsolDiv, .requireTransition, .requirePriorCenter⟩

/-- #2597 纯形态专项候选 C4a：回拉末枢、不创新极值、带中阴门与需前枢（按单一全称定义用途淘汰，保留为纯形态专项候选，未落地）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def cfgC4a : CoreSecondConfig :=
  ⟨.morphPullbackCenter, .noNewExtreme, .requireTransition, .requirePriorCenter⟩

/-- #2597 并列候选 C5a：局部锚、带回试门与中阴门、先导枢可选（未落地，完整性未定）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def cfgC5a : CoreSecondConfig :=
  ⟨.localTurnExtreme, .noNewExtremeOrConsolDiv, .requireTransition, .optionalPriorCenter⟩

/-- #2597 并列候选 C6：局部锚、纯位置版、带中阴门、先导枢可选（未落地，完整性未定）。
主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def cfgC6 : CoreSecondConfig :=
  ⟨.localTurnExtreme, .positionOnly, .requireTransition, .optionalPriorCenter⟩

/-- 将纯序核配置提升到完整配置。 -/
def CoreSecondConfig.toFull (c : CoreSecondConfig) : SecondConfig :=
  ⟨.core c.anchor, c.retest, c.phase, c.center⟩

/-- #2597 未落地候选辅助判定器：用主干 `MakesNewExtreme` 与 `forceWeaker` 比较给定两段窗的力度，
仅截取截至回试段原始右端的价格前缀。主干现行声明为 `Chan.Defs.Signal.secondStrength?`。 -/
def realConsolRetestJudge (recipe : ForceRecipe) (mode : ForceCompareMode) (h : List ℚ) :
    RetestConsolJudge ℚ :=
  fun d side prevIdx testIdx =>
    match d.steps[prevIdx]?, d.steps[testIdx]? with
    | some prevSeg, some testSeg =>
      if hord : prevSeg.source.last ≤ testSeg.source.first then
        let w : ForceWindow := ⟨prevSeg.source, testSeg.source, none, hord⟩
        let past := h.take (testSeg.source.last + 1)
        MakesNewExtreme past side.flip w.earlier w.later &&
          forceWeaker mode (recipe.atWindow w) past side.flip
      else false
    | _, _ => false

/-- 来源研究稿 `Research2597/Defs.lean`（`secondStrengthWith_core_eq`）。
在 `ℚ` 上对任意纯序配置 `c` 与任意动力学上下文 `dynCtx?`，`secondStrengthWith c.toFull` 与 `secondStrengthCore c` 逐点相等。 -/
theorem secondStrengthWith_core_eq (c : CoreSecondConfig) (d : Decomposition ℚ)
    (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side : Dir) (cut : Nat) :
    secondStrengthWith c.toFull d judge consol subCtx? dynCtx? side cut =
    secondStrengthCore c d judge consol subCtx? side cut := by
  simp only [secondStrengthWith, secondStrengthCore, CoreSecondConfig.toFull, evalFullAnchor]
  by_cases hcond : (decide (cut < 3) || !evalCoreAnchor c.anchor d judge subCtx? side cut || !evalPhase c.phase d cut) = true
  · simp [hcond]
  · simp only [hcond]
    cases d.steps[cut - 2]? <;> cases d.steps[cut - 1]? <;>
      cases d.prices? (cut - 3) <;> cases d.prices? (cut - 1) <;> rfl

/-- 来源研究稿 `Research2597/Defs.lean`（`c0_eq_main`）。
在任意 `P : Type`（宇宙 0）上的线性序价格上，`secondStrengthCore cfgC0` 与主干现行
`Chan.Defs.Signal.secondStrength?` 无条件逐点相等（含空值）。 -/
theorem c0_eq_main {P : Type} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P)
    (consol : RetestConsolJudge P) (subCtx? : Option (SubFirstCtx P))
    (side : Dir) (cut : Nat) :
    secondStrengthCore cfgC0 d judge consol subCtx? side cut =
    secondStrength? d judge side cut := by
  unfold secondStrengthCore secondStrength? cfgC0 evalCoreAnchor evalPhase evalRetest
    classifySecondStrength
  by_cases hcut : cut < 3
  · simp [hcut]
  · by_cases hfp : firstPoint d judge side (cut - 2) = true
    · by_cases hph : phaseAt d cut = some .transition
      · simp only [hcut, hfp, hph, Bool.not_true, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte, bne_self_eq_false]
        cases h1 : d.steps[cut - 2]? with
        | none => simp
        | some rebound =>
          cases h2 : d.steps[cut - 1]? with
          | none => simp
          | some test =>
            cases h3 : d.prices? (cut - 3) with
            | none => simp
            | some p1 =>
              rcases p1 with ⟨e1, firstPrice⟩
              cases h4 : d.prices? (cut - 1) with
              | none => simp
              | some p2 =>
                rcases p2 with ⟨e2, secondPrice⟩
                cases hz : d.recent 0 (cut - 2) with
                | none =>
                  by_cases hdir1 : rebound.dir = side <;>
                    by_cases hdir2 : test.dir = side.flip <;> simp [hdir1, hdir2]
                | some z =>
                  by_cases hdir1 : rebound.dir = side <;>
                    by_cases hdir2 : test.dir = side.flip <;> simp [hdir1, hdir2]
      · simp [hcut, hfp, hph]
    · simp [hcut, hfp]

/-- 来源研究稿 `Research2597/Defs.lean`（`main_none_of_not_firstPoint`）。
在任意 `P : Type`（宇宙 0）上的线性序价格上，若二类切点前两段处的本级同侧一类点为假
（`firstPoint d judge side (cut - 2) = false`），则主干 `Chan.Defs.Signal.secondStrength?` 必返回 `none`。
本定理仅给出充分条件，不主张其逆命题。 -/
theorem main_none_of_not_firstPoint {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (h : firstPoint d judge side (cut - 2) = false) :
    secondStrength? d judge side cut = none := by
  simp [secondStrength?, h]

/-- 来源独审补证 `Audit2597.lean`（`allWith_needPrior`）。
当切点 `k < 3` 时，研究稿参数族 `secondStrengthWith` 对所有配置均返回 `none`。
表明即使选择 `optionalPriorCenter`，研究稿参数族仍无法处理只给两段的输入。 -/
theorem allWith_needPrior (cfg : SecondConfig) (d : Decomposition ℚ)
    (j : StrengthJudge ℚ) (c : RetestConsolJudge ℚ) (s : Option (SubFirstCtx ℚ))
    (x : Option DynamicsCtx) (side : Dir) (k : Nat) (hk : k < 3) :
    secondStrengthWith cfg d j c s x side k = none := by
  simp [secondStrengthWith, hk]

end Chan.Proofs.SecondPointCandidatesDefs
