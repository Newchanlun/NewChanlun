# 票 #2493 预研测量报告：现行取法（甲）与准入门取法（乙）的代价测量

本报告承接仓库 `Newchanlun/NewChanlun` 票 `#2493`（「FM-上层单元的形状：现行取法的代价与两种替代的测量」）的第 1、2、4 项（A 项甲的代价、B 项乙的代价、C 项与九段及前导段的关系读数），不包含第 3 项（丙）。全部形式化工作以主干 `main` 固定提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 的 `formal_math/`（56 个基线文件零改动）为底，使用 Lean 4.36.0 在 `-D autoImplicit=false -D relaxedAutoImplicit=false -D linter.unusedVariables=true -D warningAsError=true` 下零警告清编，全部 7 个新增模块的 1,187 条定理与引理（含私有与自动生成项）传递公理并集仅含标准三公理（`propext`、`Classical.choice`、`Quot.sound`），无 `sorry` 与 `native_decide`。

---

## 一、结论汇总表

### 1.1 形式化性质总览（甲、门一、门二）

| 考察维度 | 甲（现行取法，`.firstSegment` 无门） | 乙之门一（奇长且不逆向）处理一（Filter） | 乙之门一（奇长且不逆向）处理二（Veto） | 乙之门二（门一加凸包两端等于真实端点）处理一（Filter） | 乙之门二（门一加凸包两端等于真实端点）处理二（Veto） |
|---|---|---|---|---|---|
| 规则级唯一占优 `DeterministicRule` | 三条规则均成立（主干已证） | 盲滤 `carryScore` 不成立（11 段反例）；重算过滤 `carryNineFilterGate`、`noCapFilterGate`、`sameLevel0FilterGate` 均成立 | 三条规则通用成立（`vetoGateRule_det`） | 盲滤 `carryScore` 不成立（11 段反例）；重算过滤 `carryNineFilterGate`、`noCapFilterGate`、`sameLevel0FilterGate` 均成立 | 三条规则通用成立（`vetoGateRule_det`） |
| 合法块至少三段 `MinThree` | 三条规则均成立（主干已证） | 三条规则均成立 | 三条规则通用成立（`vetoGateRule_minThree`） | 三条规则均成立 | 三条规则通用成立（`vetoGateRule_minThree`） |
| 主干五项接口律 `InterfaceLaws` | 三条规则均成立（主干已证） | 三条规则均成立（含 `LawStable`） | 三条规则通用成立（`vetoGateRule_interfaceLaws`） | 三条规则均成立（含 `LawStable`） | 三条规则通用成立（`vetoGateRule_interfaceLaws`） |
| 主干规范塔存在唯一 `LocalCanonicalUnique` | 三条规则均成立（主干已证） | 三条规则均成立 | 三条规则通用成立（`vetoGateRule_localCanonicalUnique`） | 三条规则均成立 | 三条规则通用成立（`vetoGateRule_localCanonicalUnique`） |
| 第 1 层形状（底层为 `Zigzag`） | 可失交替、失共端、失 `SeamMonotone`、出现逆向块 | 恒满足 `Alternating ∧ SeamMonotone`（可失 `Joined`） | 恒满足 `Alternating ∧ SeamMonotone`（可失 `Joined`） | 恒满足 `Alternating ∧ Joined ∧ SeamMonotone`（底层无平段则每层无平段） | 恒满足 `Alternating ∧ Joined ∧ SeamMonotone`（底层无平段则每层无平段） |
| 递归到第 2 层及更高层 | 全面失守 | 任意层恒 `Alternating`，但第 2 层不保 `SeamMonotone`（35 段严格折线真实规范塔反例） | 任意层恒 `Alternating`，但第 2 层不保 `SeamMonotone`（35 段严格折线真实规范塔反例） | 逐层归纳恒保 `Alternating ∧ Joined ∧ SeamMonotone`（任意层不退化） | 逐层归纳恒保 `Alternating ∧ Joined ∧ SeamMonotone`（任意层不退化） |
| 与甲的一致域定理 | 自身基准 | 双向充要：切点相同当且仅当原塔每层每块过门一 | 双向充要：切点相同当且仅当原塔每层每块过门一 | 双向充要：切点相同当且仅当原塔每层每块过门二 | 双向充要：切点相同当且仅当原塔每层每块过门二 |
| 无上限三处行为与七种候选修法分歧 | 上层失共端与失交替后全面分歧（`#2477`） | 第 1 层已失 `Joined`，第 2 层失 `SeamMonotone`，无法消除分歧 | 第 1 层已失 `Joined`，第 2 层失 `SeamMonotone`，无法消除分歧 | 逐层恒满足 `Alternating ∧ Joined`，任意层三处行为消失且七种候选离在线全恒同 | 逐层恒满足 `Alternating ∧ Joined`，任意层三处行为消失且七种候选离在线全恒同 |

### 1.2 核心量化代价对比总表

说明：表中百分比均附精确口径；全枚举为严格交替共端折线全空间，长折线为固定种子随机严格交替共端折线（具体生成方式与种子见第三节 3.3）。

| 样本集（分母） | 规则 | 指标 | 甲（无门基线） | 门一 Filter | 门一 Veto | 门二 Filter | 门二 Veto |
|---|---|---|---|---|---|---|---|
| 全枚举 `0..5` 13 段（109,297,012） | 默认九段 | L0 含逆向块占比 | 9.7464%（10,652,518） | 0% | 0% | 0% | 0% |
| 全枚举 `0..5` 13 段（109,297,012） | 默认九段 | L0 切出至少一块占比 | 100.0000% | 94.2594% | 85.4309% | 17.8160% | 14.1593% |
| 全枚举 `0..5` 13 段（109,297,012） | 默认九段 | L0 被块覆盖段数占比 | 70.6327% | 66.9654% | 59.8094% | 12.2740% | 9.4531% |
| 全枚举 `0..5` 13 段（109,297,012） | 默认九段 | 与甲切点完全相同占比 | 100.0000% | 84.7341% | 84.7341% | 12.8626% | 12.8626% |
| 全枚举 `0..5` 13 段（109,297,012） | 默认九段 | 九段升级块保留率（分母 83,942,758 块） | 100.0000% | 95.8275% | 95.8275% | 15.6755% | 15.6755% |
| 全枚举 `0..5` 13 段（109,297,012） | 无上限 | L0 含逆向块占比 / L0 至少一块占比 | 19.5998% / 35.4223% | 0% / 12.1006% | 0% / 12.1006% | 0% / 4.5317% | 0% / 4.5317% |
| 全枚举 `0..5` 13 段（109,297,012） | 同级别 0 | L0 至少一块占比 / L1 成核占比 | 95.2248% / 91.0354% | 95.2248% / 91.0354% | 95.2248% / 91.0354% | 41.6664% / 12.7870% | 41.6664% / 12.7870% |
| 随机 `0..15` 60 段（100,000） | 默认九段 | L0 含逆向块 / L1 `zZone` 改变占比 | 78.4790% / 70.2230% | 0% / 0% | 0% / 0% | 0% / 0% | 0% / 0% |
| 随机 `0..15` 60 段（100,000） | 默认九段 | L0 至少一块 / 被块覆盖段数占比 | 100.0000% / 94.5283% | 82.2260% / 67.7976% | 58.3760% / 22.6036% | 14.2750% / 2.3814% | 8.9600% / 0.9891% |
| 随机 `0..15` 60 段（100,000） | 默认九段 | L1 成核占比 / 塔深达 2 占比 | 100.0000% / 7.4070% | 75.5600% / 9.9390% | 27.6800% / 0.4430% | 2.0660% / 0.0000% | 0.3600% / 0.0000% |
| 随机 `0..15` 60 段（100,000） | 默认九段 | 与甲相同塔占比 / 九段升级保留（分母 245,767 块） | 100% / 100% | 5.4160% / 70.9509% | 5.4160% / 34.6621% | 0.0000% / 1.5441% | 0.0000% / 1.2927% |
| 随机 `0..15` 60 段（100,000） | 无上限 | L0 至少一块 / 覆盖占比 / L1 成核 | 89.4900% / 41.0200% / 45.9720% | 35.2510% / 12.0590% / 10.3270% | 35.2510% / 12.0590% / 10.3270% | 6.6850% / 1.1314% / 0.1540% | 6.6850% / 1.1314% / 0.1540% |
| 随机 `0..15` 60 段（100,000） | 同级别 0 | L0 至少一块 / 覆盖占比 / L1 成核 | 80.8730% / 39.5037% / 67.4520% | 80.8730% / 39.5037% / 67.4520% | 80.8730% / 39.5037% / 67.4520% | 30.6750% / 2.8068% / 5.8830% | 30.6750% / 2.8068% / 5.8830% |
| 随机 `0..20` 80 段（50,000） | 默认九段 | L0 含逆向块 / 整塔含逆向块 / L1 `zZone` 改变 | 88.9060% / 92.1920% / 85.6440% | 0% / 0% / 0% | 0% / 0% / 0% | 0% / 0% / 0% | 0% / 0% / 0% |
| 随机 `0..20` 80 段（50,000） | 默认九段 | L0 覆盖占比 / L1 成核 / 塔深达 2 占比 | 96.0770% / 100.0000% / 89.9420% | 62.9545% / 73.7600% / 49.4760% | 16.1402% / 25.8420% / 2.1480% | 1.5408% / 1.7140% / 0.0000% | 0.6599% / 0.3480% / 0.0000% |

**核心判断**：
1. **甲（现行取法）的代价**：代价在长序列上不是偶发边角，而是结构性、大面积失真。在 60 段（`0..15`）上，默认九段 78.48% 的输入在 L0 含逆向块，直接使 70.22% 的输入在第 1 层教义中枢外缘 `Center.zZone` 发生变化（80 段 `0..20` 上升至 85.64%）；更严重的是，逆向块的 `.firstSegment` 标签与主干 `DirectedEndpoints.directed` 类型契约根本冲突，导致任何绑定真实价格历史的 `DivFrame` 都无法构造，从而将下游全部基于 `DivFrame` 的背驰与走势终结分类（`TrendDiv`、`ConsolDiv`、`trendEndClassify`）结构性阻断。
2. **乙之门二（凸包两端等于真实端点）的代价**：性质最干净（全套接口律成立、任意层恒保 `Alternating ∧ Joined ∧ SeamMonotone`、无上限三处行为与七种候选全层零分歧），但**产出接近崩塌**：在 60 段 `0..15` 上，默认九段 L0 覆盖段数占比从 94.53% 骤降至 2.38%（Filter）与 0.99%（Veto），L1 成核占比从 100% 跌至 2.07% 与 0.36%，九段升级块仅保留 1.54% 与 1.29%，与甲相同塔占比归零（0.0000%），塔深达 2 占比归零；无上限规则 L0 覆盖段数仅剩 1.13%，L1 成核仅剩 0.15%。
3. **乙之门一（奇长且不逆向）的代价**：产出保留远好于门二（处理一 Filter 在 60 段 `0..15` 保留 67.80% 覆盖与 75.56% L1 成核，处理二 Veto 降至 22.60% 覆盖与 27.68% L1 成核），但**不能解决根本形状问题**：第 1 层失去 `Joined`，递归到第 2 层连 `SeamMonotone` 也会被破坏（35 段严格折线真实规范塔反例已证），无法满足 `#2477` 交替共端恒同定理前提。

---

## 二、A 项（甲的代价：逆向块方向标签）

### 2.1 主干读取上层段方向 `Seg.dir` 的全部声明清点

对固定提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 的 `formal_math/Chan/Defs/` 全目录扫描（排除仅用于底层笔段构造的 `Base/Pen.lean`、`Base/Segment.lean` 与序嵌入/镜像映射 `Alt/Basic.lean`），按「读取方向并受影响」与「不读方向并恒不变」两类完整清点如下。

#### A. 读取上层 `Seg.dir` 的全部主干声明（共 17 处直接读取点及其下游）

| 编号 | 主干声明 | 文件与行号 | 用 `Seg.dir` 做什么 | 受逆向块影响方式 |
|---|---|---|---|---|
| 1 | `DirectedEndpoints.directed` | `Chan/Defs/Signal/Phase.lean:26` | 要求 `s.dir = .up` 时 `entry ≤ exit`，`.down` 时 `exit ≤ entry` | 结构性冲突：逆向块绑定真实首尾价时无合法实例（已证全称定理） |
| 2 | `Center.zSegs` | `Chan/Defs/Center/Center.lean:68` | 过滤 `z.cover` 中与 `z.a.dir` 同向的段作为教义 `Z_i` | 逆向块多计入或漏计入 `zSegs` |
| 3 | `Center.zZone`（经 `zSegs`） | `Chan/Defs/Center/Center.lean:74` | 对 `zSegs` 凸包求教义中枢波动区间 `[DD, GG]` | `zZone.hull` 上下沿膨胀或收缩 |
| 4 | `relPos`、`expandsWith`、`hasExpansionAfter`、`classifyTrend`、`DivGeometry.trendSide` | `Order/IntervalAlg.lean`、`Level/CarryNine.lean:70,76`、`Level/TrendType.lean`、`Dynamics/Divergence.lean` | 读取 `z.zZone` 判定两中枢分离/扩展及趋势方向 | 趋势被误判为扩展（或反之），`classifyTrend` 由 `some .uptrend` 翻为 `none` |
| 5 | `Center.thirdBuyEvent`、`Center.thirdSellEvent` | `Chan/Defs/Center/Center.lean:112,119` | 要求回试段 `back.dir = .down`（买）或 `.up`（卖） | 逆向回试块凭空伪造或抹杀第三类事件 |
| 6 | `thirdShapeAt`、`firstShapeIndex?`、`thirdAt`、`thirdBuyAt`、`thirdSellAt`、`departureIndex?`、`destroyed` | `Chan/Defs/Center/Center.lean:123-164` | 包装 `thirdBuyEvent/thirdSellEvent` 判定中枢离开与破坏 | 中枢破坏标志与离开位置翻转 |
| 7 | `firstBreakOrExpand?`、`firstOnlineBreakOrExpand?`、`completesUncapped`、`noCapRule`、`earlyTimingPullback`、`carryNineRule` | `Chan/Defs/Level/CarryNine.lean:96,99,109,115`、`Level/NoCap.lean:17,25` | 读 `back.dir.flip` 定离开侧、跳空与否及 `thirdAt`，并经 `expandsWith` 判定途径二升级 | 上层块尾切点改变，无上限与九段在第 1 层切出不同块 |
| 8 | `CoarseDirPolicy.dirOf`、`BlockRule.coarsen` | `Chan/Defs/Level/Rule.lean:31,46` | 粗化块继承首段方向 | 将逆向块错误方向继续向第 2 层及以上传播 |
| 9 | `TrendFormingProspect` | `Chan/Defs/Level/TrendType.lean:72` | 检核外后续段 `x.dir = d` 判定趋势形成前景 | 逆向后续段使趋势前景真假翻转 |
| 10 | `BreakoutRetest`、`thirdGeometry`、`thirdPoint`、`isThirdBuy`、`isThirdSell` | `Chan/Defs/Signal/Points.lean:51,164-184` | 检 `leave.dir = side ∧ test.dir = side.flip` | 第三类买卖点信号真假翻转 |
| 11 | `firstPoint`、`isFirstBuy`、`isFirstSell` | `Chan/Defs/Signal/Points.lean:75,90-98` | 经 `classifyTrend` 读 `zZone`，且直接检 `connector.dir = closing` | 第一类买卖点信号真假翻转 |
| 12 | `secondStrength?`、`isSecondBuy`、`isSecondSell` | `Chan/Defs/Signal/Points.lean:137,153-160` | 依赖 `firstPoint` 且直接检 `rebound.dir != side \|\| test.dir != side.flip` | 第二类买卖点强度与真假翻转 |
| 13 | `oscillationPoint`、`isOscillationBuy`、`isOscillationSell` | `Chan/Defs/Signal/Points.lean:197,203-209` | 检 `a.dir = side.flip` 判中枢震荡买/卖点 | 同一逆向段由震荡买翻成震荡卖（或反之） |
| 14 | `isConfirmedOscillationBuy`、`isConfirmedOscillationSell` | `Chan/Defs/Signal/Points.lean:214,218` | 检后继段 `s.dir == .up / .down` | 确认型震荡买卖点真假翻转 |
| 15 | `ForceWindow.ofDecomp?` | `Chan/Defs/Dynamics/Potential.lean:27` | 检比较双段 `a.dir != b.dir` 过滤异向段 | 合法同向背驰比较窗被拒返回 `none`（或误放行） |
| 16 | `ImpulseLeg.followedBy` | `Chan/Defs/Dynamics/StructImpulse.lean:26` | 检相邻冲量腿 `a.seg.dir ≠ b.seg.dir`（且 `ImpulseLeg` 依赖 `DirectedEndpoints`） | 冲量腿衔接判定翻转且无法绑定真实端点 |
| 17 | `DivGeometry.leaveAt`、`DivGeometry.consolWindowPair`、`consolWindows`、`ConsolDiv`、`ConsolDivEntry`、`ConsolDivRepeat`、`TrendDiv`、`DivConfirmed`、`trendEndClassify`、`DivJudgeMirrorLaw` | `Chan/Defs/Dynamics/Divergence.lean:144,168,173,230,271,353,387` | 直接检 `s.dir == side` / `a.dir == side` / `s.dir == side.flip`，并依赖 `DivFrame`（要求 `DirectedEndpoints`） | 双重受创：直接逻辑翻转且真实价格历史下 `DivFrame` 不可构造，致 `trendEndClassify` 与 `ConsolDiv` 恒返回 `false` |

注：`LevelTower.closingDir?`（`Chan/Defs/Level/Tower.lean:69,76`）在深度 0 读 `base.items[i].dir`，在深度 `≥ 1` 读底层切点左邻末段方向 `base.items[stop - 1].dir`，不读取上层粗化段的 `Seg.dir`。

#### B. 经形式化证明不读 `Seg.dir` 的全部核心声明（10 条不变性定理，见 `PartAConsumers.lean`）

在仅重标段方向、保持 `Seg.range`（以及 `source`/`closingDir?`）不变（`SameRanges xs ys`）时，以下主干声明恒不变，全部已证为全称定理：
1. `Center.seedBounds` 与 `Center.CanSeedCenter`（`seedBounds_eq_of_sameRange`、`canSeedCenter_eq_of_sameRanges`）；
2. `extRun`（`extRun_eq_of_sameRanges`）；
3. `Center.window?` 的存在性、起止边界、`core` 与全覆盖包络 `zone`（`window_core_zone_eq_of_sameRanges`、`window_isSome_eq_of_sameRanges`）；
4. `firstSeedFrom`（`firstSeedFrom_eq_of_sameRanges`）；
5. `Center.extendsWith`、`Center.leavesUp`、`Center.leavesDown`（`extends_leaves_eq_of_sameRange`）；
6. `nineAt`（`nineAt_eq_of_sameRanges`）；
7. `blockExtWithin`（`blockExtWithin_eq_of_sameRanges`）；
8. `phaseAt` 在固定中枢起止核与段区间下（`phaseAt_eq_of_sameRanges`）；
9. `divJudge` 在固定来源跨度与底层收笔方向 `d.closingDir?` 下（`divJudge_eq_of_sameSources_closing`）；
10. `DivGeometry` 原始价格采样函数（`samples`、`bounds?`、`MakesNewExtreme`、`progresses`、`evalForce`、`forceWeaker`）直接读价格表 `List ℚ` 与 `Span`，签名不含 `Seg`。

### 2.2 真实规范塔内核见证（`PartAConsumers.lean`）

以下全部见证均在严格交替共端折线（`StrictSegs`）上通过主干 `ValidDecomp = true ∧ IsLocalCanonical = true` 的 Lean 内核证明（`decide +kernel`），对照方式为将第 1 层逆向块按真实首尾净方向 `relabelStageNet` 改标并逐项比对。

1. **结构性准入冲突定理（`reversed_block_directedEndpoints_conflict`）**：
   对任意线序价格载体与任意逆向块，在现行 `.firstSegment` 标签下不存在任何绑定真实首尾价 `(p0, pn)` 的 `DirectedEndpoints`；改为真实净方向 `relabelSegNet` 后则恒存在。
2. **见证 A1（`zSegs` 与 `zZone`，默认九段 11 段 + 无上限 14 段）**：
   - 默认九段（`wit_A1_C9_zSegs_zZone`）：11 段折线 `[5,6,1,9,8,11,2,6,3,4,0,1]`，规范切点 `[0,3,6,10]`，块 `[6,10)` 实由 2 降至 0 却因首段 2 升至 6 标为 `.up`。现行第 1 层中枢 `zSegs` 长度 2、`zZone.hull = [0, 9]`；净方向下 `zSegs` 长度 1、`zZone.hull = [1, 9]`。
   - 无上限（`wit_A1_NC_zSegs_zZone`）：14 段折线 `[5,8,7,8,3,6,1,4,1,2,0,3,1,8,6]`，规范切点 `[0,4,8,13]`，块 `[0,4)` 与 `[4,8)` 均逆向。现行 `zSegs` 长度 3、`zZone.hull = [0, 8]`；净方向 `zSegs` 长度 2、`zZone.hull = [1, 8]`。
3. **见证 A2（`relPos`、`expandsWith`、`classifyTrend`，默认九段 27 段双中枢深度 2 规范塔）**：
   - 定理 `wit_A2_C9_expands_classifyTrend`：27 段折线 `psA2_C9`，规范切点 L0 `[0,3,6,10,13,17,20,23,26]`、L1 `[0,10]`。逆向块 `[6,10)` 将前枢 `z1` 的 `zZone.hull` 由 `[0, 24]` 拉爆到 `[0, 48]`，与后枢 `z2`（核 `[30, 40]`）发生外缘交叠，把净方向下的**标准上涨趋势**（`relPos = .separatedUp`、`expandsWith = false`、`classifyTrend = some .uptrend`）直接改判为**中枢扩展非趋势**（`relPos = .expansionUp`、`expandsWith = true`、`classifyTrend = none`）。
4. **见证 A3（离开方向、第三类买卖点、在线扫描与上层切块，默认九段 23 段 + 无上限 26 段）**：
   - 默认九段（`wit_A3_C9_thirdBreak_and_online`）：23 段折线 `psA3_C9`，规范切点 L0 `[0,9,12,15,18,22]`、L1 `[0,18]`。第 1 层第 4 段 `[18,22)` 实由 8 涨至 10 却因首段 8 降至 7 被标为 `.down`，被误判为中枢 `[0,4)` 的向上第三类买点回试段：现行下 `thirdAt .up = true`、`departureIndex? .up = some 3`、`destroyed = true`、`firstBreakOrExpand? = some (4, false)`、`firstOnlineBreakOrExpand? = some (4, false)`、`rNoCap.rank 1 ... = some 0`、`BreakoutRetest .up = true`，净方向下全部翻为 `false` 或 `none`。
   - 无上限（`wit_A3_NC_thirdBreak_and_online`）：26 段折线 `psA3_NC`，规范切点 L0 `[0,5,9,16,21,25]`、L1 `[0,21]`。第 1 层逆向块 `[21,25)` 使 `departureIndex? .down`、`destroyed`、`firstOnlineBreakOrExpand?` 在现行下为 `some 3 / true / some (4, false)`，净方向下全为 `none / false / none`。
5. **见证 A4（全部买卖点谓词与背驰/动力学几何消费者，默认九段 36 段双中枢规范塔）**：
   - `wit_A4_thirdPoint_and_oscillation`：在 `towerA3_C9` 上验证 `thirdGeometry` 与 `isThirdBuy` 由 `true` 翻 `false`；在 `towerA1_C9` 上验证 `isOscillationBuy` 由 `false` 翻 `true`、`isOscillationSell` 由 `true` 翻 `false`。
   - `wit_A4_firstSell_secondSell_and_dynamics`：36 段双中枢规范塔 `towerA4_Full`（含逆向块 `[6,10)` 与 `[13,17)`），同时验证：
     - `isFirstSell`：现行 `false`，净方向 `true`；
     - `secondStrength?` 与 `isSecondSell`：现行 `none / false`，净方向 `some .intermediate / true`；
     - `DivGeometry.trendSide .up`：现行 `false`，净方向 `true`；
     - `ForceWindow.ofDecomp?`：现行 `none`，净方向 `some`；
     - `DivGeometry.leaveAt`：现行 `true`，净方向 `false`。
6. **见证 A5（`TrendFormingProspect`，默认九段 29 段规范塔）**：
   - `wit_A5_trendFormingProspect`：29 段折线 `psA5_TFP`，逆向块 `[18,25)` 使 `TrendFormingProspect ys [z] .up 6` 在现行下为 `true`，净方向下为 `false`。
7. **见证 A6 与 A7（`DivFrame` 结构性阻断、`trendEndClassify`、`consolWindowPair`、`ConsolDiv`）**：
   - `wit_A6_no_real_divFrame_curr` 与 `wit_A6_trendEndClassify_net_true_curr_impossible`：34 段严格折线 `psA6FullNat`（前缀 27 点 + 延拓 8 点），净方向下可构造严格绑定真实价格历史的前缀与延拓 `DivFrame` 并得 `trendEndClassify ... .reverseThird = true`；现行 `.firstSegment` 下因第 2 段 `[6,10)` 逆向，对**任意块规则 `rule`** 均无法构造绑定该段列到真实价格历史的 `DivFrame`，导致任何分析器上 `trendEndClassify` 恒为 `false`。
   - `wit_A7_no_real_divFrame_curr` 与 `wit_A7_consolWindowPair_and_consolDiv`：在 `towerA4_Full` 前 30 点 `hA4Consol` 上，净方向下可构造合法 `DivFrame` 且 `consolWindowPair` 同时产出入枢窗与再离窗（`consolWindows.length = 2`）；现行 `.firstSegment` 下因第 4 段 `[13,17)` 逆向导致 `DivFrame` 不可构造，使 `ConsolDiv`、`ConsolDivEntry`、`ConsolDivRepeat` 恒为 `false`。

### 2.3 逆向块与消费者改变的枚举及长折线计数

下表全部读数来自 `logs/enum_full.log`（引擎与 Lean 主干规则经 `CrossCheck.lean` 750 组纯内核对拍零分歧）。注：同级别 0（`SameLevel0`）只切 3 段奇长块，在交替共端折线上 L0 逆向块占比恒为 **0.0000%**（已在全部 19 个批次逾 1.75 亿条序列上实测为 0）。

#### 表 2.3.1 全枚举（价位 `0..5` 6 至 13 段；价位 `0..4` 9 至 14 段）

| 批次（价位与段数） | 分母（严格折线总数） | 默认九段 L0 逆向块数（占比） | 默认九段 L1 `zSegs` 变（占总数 / 占逆向） | 默认九段 L1 `zZone` 变（占总数 / 占逆向） | 无上限 L0 逆向块数（占比） | 同级别 0 逆向块 |
|---|---:|---:|---:|---:|---:|---:|
| `0..5` 6 段 | 16,544 | 686 (4.1465%) | 0 (0% / 0%) | 0 (0% / 0%) | 684 (4.1344%) | 0 (0%) |
| `0..5` 7 段 | 58,112 | 5,158 (8.8760%) | 0 (0% / 0%) | 0 (0% / 0%) | 7,158 (12.3176%) | 0 (0%) |
| `0..5` 8 段 | 204,182 | 10,954 (5.3648%) | 0 (0% / 0%) | 0 (0% / 0%) | 16,714 (8.1858%) | 0 (0%) |
| `0..5` 9 段 | 717,342 | 69,462 (9.6832%) | 0 (0% / 0%) | 0 (0% / 0%) | 109,182 (15.2204%) | 0 (0%) |
| `0..5` 10 段 | 2,520,286 | 235,598 (9.3481%) | 0 (0% / 0%) | 0 (0% / 0%) | 292,612 (11.6103%) | 0 (0%) |
| `0..5` 11 段 | 8,854,588 | 842,388 (9.5136%) | 452 (0.0051% / 0.0537%) | 140 (0.0016% / 0.0166%) | 1,558,018 (17.5956%) | 0 (0%) |
| `0..5` 12 段 | 31,109,184 | 2,914,078 (9.3673%) | 540 (0.0017% / 0.0185%) | 140 (0.0005% / 0.0048%) | 4,497,936 (14.4585%) | 0 (0%) |
| `0..5` 13 段 | 109,297,012 | 10,652,518 (9.7464%) | 6,188 (0.0057% / 0.0581%) | 1,750 (0.0016% / 0.0164%) | 21,422,026 (19.5998%) | 0 (0%) |
| `0..4` 9 段 | 97,240 | 7,254 (7.4599%) | 0 (0% / 0%) | 0 (0% / 0%) | 11,764 (12.0979%) | 0 (0%) |
| `0..4` 10 段 | 279,994 | 19,128 (6.8316%) | 0 (0% / 0%) | 0 (0% / 0%) | 25,322 (9.0438%) | 0 (0%) |
| `0..4` 11 段 | 806,208 | 56,212 (6.9724%) | 0 (0% / 0%) | 0 (0% / 0%) | 113,888 (14.1264%) | 0 (0%) |
| `0..4` 12 段 | 2,321,386 | 157,380 (6.7796%) | 0 (0% / 0%) | 0 (0% / 0%) | 265,038 (11.4172%) | 0 (0%) |
| `0..4` 13 段 | 6,684,162 | 471,364 (7.0520%) | 0 (0% / 0%) | 0 (0% / 0%) | 1,060,994 (15.8733%) | 0 (0%) |
| `0..4` 14 段 | 19,246,280 | 1,949,514 (10.1293%) | 210 (0.0011% / 0.0108%) | 42 (0.0002% / 0.0022%) | 2,590,064 (13.4575%) | 0 (0%) |

注：13 段以下因序列过短，默认九段第 1 层能切出 3 块以上并成核的序列不足 0.1%（`0..5` 13 段为 `83,116 / 109,297,012 = 0.0760%`），无上限第 1 层尚未产生中枢，因此下游几何消费变化在长折线上才能观察到真实规模。

#### 表 2.3.2 随机长折线（40/60/80 段）上的逆向块与消费者改变读数

| 样本集（分母 / 种子） | 规则 | L0 逆向块（占比） | 整塔含逆向块（占比） | L1 `zSegs` 变（占总 / 占逆向） | L1 `zZone` 变（占总 / 占逆向） | `expandsWith` 变 | `classifyTrend` 变 | `thirdAt` 变 | `firstOnline` 变 | `TrendFormingProspect` 变 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `0..5` 40 段（100k / `2026120501`） | 默认九段 | 38,936 (38.9360%) | 38,937 (38.9370%) | 38,902 (38.9020% / 99.91%) | 13,517 (13.5170% / 34.72%) | 0 | 0 | 0 | 0 | 0 |
| `0..5` 40 段（100k / `2026120501`） | 无上限 | 40,775 (40.7750%) | 40,775 (40.7750%) | 16,761 (16.7610% / 41.11%) | 3,290 (3.2900% / 8.07%) | 0 | 0 | 0 | 0 | 0 |
| `0..15` 40 段（100k / `2026120502`） | 默认九段 | 65,561 (65.5610%) | 65,620 (65.6200%) | 65,396 (65.3960% / 99.75%) | 50,424 (50.4240% / 76.91%) | 0 | 0 | 54 (0.0540%) | 43 (0.0430%) | 1 (0.0010%) |
| `0..15` 40 段（100k / `2026120502`） | 无上限 | 57,351 (57.3510%) | 57,356 (57.3560%) | 30,780 (30.7800% / 53.67%) | 21,339 (21.3390% / 37.21%) | 1 (0.0010%) | 1 (0.0010%) | 76 (0.0760%) | 63 (0.0630%) | 0 |
| `0..5` 60 段（100k / `2026120503`） | 默认九段 | 51,210 (51.2100%) | 51,292 (51.2920%) | 51,210 (51.2100% / 100.00%) | 24,307 (24.3070% / 47.47%) | 0 | 0 | 2 (0.0020%) | 2 (0.0020%) | 0 |
| `0..5` 60 段（100k / `2026120503`） | 无上限 | 44,591 (44.5910%) | 44,591 (44.5910%) | 26,425 (26.4250% / 59.26%) | 5,877 (5.8770% / 13.18%) | 0 | 0 | 0 | 0 | 0 |
| `0..15` 60 段（100k / `2026120504`） | 默认九段 | 78,479 (78.4790%) | 78,976 (78.9760%) | 78,473 (78.4730% / 99.99%) | 70,223 (70.2230% / 89.48%) | 43 (0.0430%) | 43 (0.0430%) | 137 (0.1370%) | 75 (0.0750%) | 2 (0.0020%) |
| `0..15` 60 段（100k / `2026120504`） | 无上限 | 60,561 (60.5610%) | 60,565 (60.5650%) | 36,062 (36.0620% / 59.55%) | 27,030 (27.0300% / 44.63%) | 17 (0.0170%) | 17 (0.0170%) | 143 (0.1430%) | 83 (0.0830%) | 0 |
| `0..20` 80 段（50k / `2026120505`） | 默认九段 | 44,453 (88.9060%) | 46,096 (92.1920%) | 44,453 (88.9060% / 100.00%) | 42,822 (85.6440% / 96.33%) | 119 (0.2380%) | 91 (0.1820%) | 229 (0.4580%) | 90 (0.1800%) | 3 (0.0060%) |
| `0..20` 80 段（50k / `2026120505`） | 无上限 | 31,219 (62.4380%) | 31,220 (62.4400%) | 18,337 (36.6740% / 58.74%) | 14,727 (29.4540% / 47.17%) | 42 (0.0840%) | 34 (0.0680%) | 168 (0.3360%) | 89 (0.1780%) | 0 |

观察结论：只要序列足够长以产生第 1 层中枢，**几乎 100% 含 L0 逆向块的序列都会改变 `zSegs`，并在价位宽度达到 16 至 21 档时使 77% 至 96% 的含逆向块序列改变 `zZone`（占全体输入的 50.42% 至 85.64%）**；同时，因逆向块直接破坏 `DirectedEndpoints.directed`，这 78% 至 92% 的长折线全部无法进入主干 `DivFrame` 体系。

---

## 三、B 项（乙的代价：准入门）

准入门定义（`PartBGates.lean`）：
- **门一（`gate1`）**：块区间合法（`i < j ≤ xs.length`）、块长为奇数（`(j - i) % 2 = 1`）且不逆向（首段向上则 `first.zigStart ≤ last.zigEnd`，向下则 `last.zigEnd ≤ first.zigStart`）。定理 `gate1_iff_odd_not_reversed` 证明其与奇数长且 `isReversedBlock = false` 精确等价。
- **门二（`gate2`）**：通过门一，且 `.firstSegment` 粗化块 `u` 的有向凸包两端严格等于块首末真实端点（`u.zigStart = first.zigStart ∧ u.zigEnd = last.zigEnd`）。
- 门定律 `GateLaws`：定理 `gate1_laws` 与 `gate2_laws` 证明两门均满足保序嵌入不变、镜像对偶不变、前缀局部性。

### 3.1 规则级确定性、三段下界、五项接口律与规范塔存在唯一

| 规则与门处理（共 12 个变体） | 确定性 `DeterministicRule` | 三段下界 `MinThree` | 五项接口律 `InterfaceLaws` | 主干规范塔存在唯一 `LocalCanonicalUnique` | 证明模块与核心定理 |
|---|---|---|---|---|---|
| 默认九段 + 门一/门二 处理二（`carryNineVeto`） | 成立 | 成立 | 成立 | 成立 | `PartBGates`: `carryNineVeto_allLaws`、`vetoGateRule_localCanonicalUnique` |
| 无上限 + 门一/门二 处理二（`noCapVeto`） | 成立 | 成立 | 成立 | 成立 | `PartBGates`: `noCapVeto_allLaws`、`vetoGateRule_localCanonicalUnique` |
| 同级别 0 + 门一/门二 处理二（`sameLevel0Veto`） | 成立 | 成立 | 成立 | 成立 | `PartBGates`: `sameLevel0Veto_allLaws`、`vetoGateRule_localCanonicalUnique` |
| 同级别 0 + 门一/门二 处理一（`sameLevel0FilterGate`） | 成立（与处理二逐点恒等） | 成立 | 成立 | 成立 | `PartBGates`: `sameLevel0Filter_eq_veto`、`sameLevel0Filter_allLaws` |
| 默认九段 + 门一/门二 盲滤（`naiveFilterRule`） | **不成立（反例）** | 成立 | 破坏 `LawStable` 依赖之唯一性 | 不保存在 | `PartBGates`: `naiveFilter_carryNine_gate1_not_det`、`naiveFilter_carryNine_gate2_not_det` |
| 默认九段 + 门一/门二 重算处理一（`carryNineFilterGate`） | 成立 | 成立 | 成立（含 `LawStable`） | 成立 | `PartBGates`: `carryNineFilterGate_det/minThree/interfaceLaws/localCanonicalUnique` |
| 无上限 + 门一/门二 扫描处理一（`noCapFilterGate`） | 成立 | 成立 | 成立（含 `LawStable`） | 成立 | `PartBGates`: `noCapFilterGate_det/minThree/interfaceLaws/localCanonicalUnique` |

**关于默认九段处理一的关键辨析**：
若仅在 `carryScore` 外层套门（`naiveFilterRule`），当原唯一 2 分候选（最早升级块）不过门被滤掉时，后继升级块仍保留原先的 1 分，导致多个 1 分候选并列最大，破坏 `DeterministicRule`。已证 11 段反例：
- 门一反例 `psNaiveG1 = [1,6,1,4,0,7,5,6,2,5,3,7]`：起点 0 原 2 分候选 `[0,8)` 为偶长被滤去，余下 `[0,9)` 与 `[0,11)` 同得 1 分，`winners.length = 2`。
- 门二反例 `psNaiveG2 = [11,5,7,6,10,4,5,4,10,4,5,2]`：起点 0 原 2 分候选 `[0,8)` 不过门二被滤去，余下 `[0,9)` 与 `[0,11)` 同得 1 分，`winners.length = 2`。

正确的处理一做法是先过滤 `carryClass`（`carryClassGate`），再在过门候选集合内部按原规则重算 `carryScoreGate` 与 `confirmed`（`carryNineFilterGate`），此时确定性、三段下界、五项接口律与规范塔存在唯一全部恢复成立。

### 3.2 上一层与递归到更高层的形状结论

1. **门一（`PartBUpperShape.lean`）**：
   - 定理 `tower_gate1_all_stages_alternating`：对任意每层每块过门一的合法塔，**每一层（第 0、1、2、... 直至塔顶）**恒满足 `Alternating`。
   - 定理 `tower_gate1_level1_alt_seamMonotone`：底层为 `Zigzag P` 时，若存在第 1 层，第 1 层恒满足 `Alternating ∧ SeamMonotone`（但可失去 `Joined`）。
   - **第 2 层反例定理 `gate1_level2_breaks_seamMonotone`**：递归到第 2 层时，门一**不能保持 `SeamMonotone`**。
     - 35 段严格交替共端折线：`psGate1L2 = [0,10,2,12,11,12,4,10,6,20,16,28,13,15,14,36,22,28,22,35,30,34,31,35,32,42,39,40,31,35,33,48,45,47,43,44]`。
     - 在默认九段加门一的处理二（`carryNineVeto .default gate1`）与处理一（`carryNineFilterGate .default gate1`）上均产生同一座深度 2 局部规范塔，切点 `L0 = [0,3,6,9,12,15,22,25,28,31,34]`、`L1 = [0,9,22,31]`。
     - **失效机理**：第 1 层虽满足 `Alternating ∧ SeamMonotone`，但失去 `Joined`。在第 1 层切块 `[3,6)`（原始 `[9,22)`）时，首段 `stage[1][3] = dn[13,28]` 的 `zigStart` 是凸包上沿 28（实际入口价仅 20），末段 `stage[1][5] = dn[22,36]` 的 `zigEnd` 是凸包下沿 22（实际出口价高达 31）；本层 `gate1` 检查 `22 ≤ 28` 误以为未逆向而放行，实际底层由 20 净涨至 31，从而在第 2 层生成 `[up[0,20], down[13,36], up[31,48]]`。第 0 段上沿 `20 < 31`（第 2 段下沿）且中段向下，违反 `SeamMonotone`。
2. **门二（`PartBUpperShape.lean`）**：
   - 定理 `tower_gate2_all_stages_alt_joined`：底层为 `Zigzag P` 且每层每块通过门二时，通过逐层归纳，塔中**每一层（第 0、1、2、... 直至塔顶）**恒满足 `Alternating ∧ Joined ∧ SeamMonotone`。
   - 定理 `tower_all_stages_strictSegs`：若底层无平段（`StrictSegs`），则每一层均无平段。

### 3.3 产出测量（全枚举与 40/60/80 段随机长折线）

**随机长折线生成方式与固定种子**（见 `enum_2493.cpp.txt`）：
- 给定价位集合 `0 .. M`（含两端，共 `M + 1` 档整数价）与目标段数 `L`，按线程号 `tid ∈ (0, 1, 2, 3)` 以 `std::mt19937_64(seed + tid * 0x9e3779b97f4a7c15ULL)` 生成样本；
- 起点价 `p[0]` 在 `[0, M]` 上均匀随机；初始方向在 `p[0] = 0` 时必向上、`p[0] = M` 时必向下、其余等概率选向上或向下；
- 第 `k` 步按当前方向在严格可行区间 `[p[k]+1, M]`（向上）或 `[0, p[k]-1]`（向下）内均匀随机抽取 `p[k+1]`，随后翻转方向；保证每条样本均为严格交替共端折线（`StrictSegs ∧ Alternating ∧ Joined`）。
- 五批固定种子：`0..5` 40 段 N=100,000（`2026120501`）、`0..15` 40 段 N=100,000（`2026120502`）、`0..5` 60 段 N=100,000（`2026120503`）、`0..15` 60 段 N=100,000（`2026120504`）、`0..20` 80 段 N=50,000（`2026120505`）。

#### 表 3.3.1 全枚举产出读数（`0..5` 9 至 13 段与 `0..4` 14 段，完整 14 批见 `logs/enum_full.log`）

| 批次（分母） | 规则 | 变体 | L0 至少一块占比 | L0 覆盖段数占比 | L1 成核占比 | 塔深分布 `[d=0, d=1, d=2]` | 与甲相同塔占比 |
|---|---|---|---:|---:|---:|---|---:|
| `0..5` 9 段（717,342） | 默认九段 | 甲 / 门一 F / 门一 V / 门二 F / 门二 V | 96.36% / 87.28% / 82.87% / 14.74% / 12.84% | 92.10% / 84.43% / 80.14% / 13.12% / 11.59% | 0% 全部 | d=1 占比同 L0>=1，d=2 全 0 | 100% / 86.51% / 86.51% / 16.33% / 16.33% |
| `0..5` 11 段（8,854,588） | 默认九段 | 甲 / 门一 F / 门一 V / 门二 F / 门二 V | 100% / 93.60% / 85.48% / 17.34% / 13.86% | 80.83% / 75.99% / 68.70% / 13.38% / 10.53% | 0.0379% / 0.0318% / 0.0318% / 0.0177% / 0.0177% | d=2 全 0 | 100% / 85.15% / 85.15% / 13.45% / 13.45% |
| `0..5` 13 段（109,297,012） | 默认九段 | 甲（Base） | 100.0000% | 70.6327% | 0.0760% (83,116) | `[0, 109297012, 0]` | 100.0000% |
| `0..5` 13 段（109,297,012） | 默认九段 | 门一 Filter | 94.2594% | 66.9654% | 0.1544% (168,756) | `[6274282, 103022730, 0]` | 84.7341% |
| `0..5` 13 段（109,297,012） | 默认九段 | 门一 Veto | 85.4309% | 59.8094% | 0.0694% (75,892) | `[15923566, 93373446, 0]` | 84.7341% |
| `0..5` 13 段（109,297,012） | 默认九段 | 门二 Filter | 17.8160% | 12.2740% | 0.0655% (71,576) | `[89824648, 19472364, 0]` | 12.8626% |
| `0..5` 13 段（109,297,012） | 默认九段 | 门二 Veto | 14.1593% | 9.4531% | 0.0334% (36,508) | `[93821282, 15475730, 0]` | 12.8626% |
| `0..5` 13 段（109,297,012） | 无上限 | 甲 / 门一 F=V / 门二 F=V | 35.4223% / 12.1006% / 4.5317% | 22.5839% / 7.7868% / 2.7468% | 0% 全部 | d=2 全 0 | 100% / 76.6535% / 68.8645% |
| `0..5` 13 段（109,297,012） | 同级别 0 | 甲=门一 / 门二 F=V | 95.2248% / 41.6664% | 85.1283% / 19.7186% | 91.0354% / 12.7870% | d=2 全 0 | 100% / 12.8915% |
| `0..4` 14 段（19,246,280） | 默认九段 | 甲 / 门一 F / 门一 V / 门二 F / 门二 V | 100% / 95.59% / 89.08% / 21.44% / 18.11% | 66.38% / 62.36% / 57.42% / 13.90% / 11.40% | 0.0826% / 0.2838% / 0.0623% / 0.1552% / 0.0307% | d=2 全 0 | 100% / 84.23% / 84.23% / 16.71% / 16.71% |
| `0..4` 14 段（19,246,280） | 无上限 | 甲 / 门一 F=V / 门二 F=V | 29.1613% / 13.2066% / 6.1403% | 18.5827% / 8.9032% / 4.0164% | 0% 全部 | d=2 全 0 | 100% / 84.0453% / 76.9036% |
| `0..4` 14 段（19,246,280） | 同级别 0 | 甲=门一 / 门二 F=V | 96.5852% / 46.1926% | 80.8241% / 21.5817% | 93.5385% / 16.5774% | d=2 全 0 | 100% / 13.7917% |

#### 表 3.3.2 随机长折线产出读数（40/60/80 段）

| 批次（分母 / 种子） | 规则 | 变体 | L0 至少一块占比 | L0 覆盖段数占比 | L1 成核占比 | 塔深分布 `[d=0, d=1, d=2]` | 与甲相同塔占比 |
|---|---|---|---:|---:|---:|---|---:|
| `0..5` 40 段（100k） | 默认九段 | 甲 | 100.0000% | 91.0968% | 100.0000% | `[0, 99991, 9]` | 100.0000% |
| `0..5` 40 段（100k） | 默认九段 | 门一 F / 门一 V | 90.9760% / 75.2280% | 78.8864% / 48.7502% | 85.2580% / 47.8990% | `[9024,90974,2]` / `[24772,75228,0]` | 35.5360% / 35.5360% |
| `0..5` 40 段（100k） | 默认九段 | 门二 F / 门二 V | 23.4100% / 16.0690% | 8.6885% / 4.2762% | 5.9250% / 1.4500% | `[76590,23410,0]` / `[83931,16069,0]` | 0.2130% / 0.2130% |
| `0..5` 40 段（100k） | 无上限 | 甲 / 门一 F=V / 门二 F=V | 83.23% / 36.73% / 15.34% | 51.99% / 22.26% / 6.76% | 30.82% / 11.58% / 1.82% | d=2 全 0 | 100% / 50.96% / 25.97% |
| `0..5` 40 段（100k） | 同级别 0 | 甲=门一 / 门二 F=V | 91.8410% / 47.9180% | 70.0059% / 8.5589% | 84.3610% / 15.7660% | d=2 全 0 | 100% / 11.3780% |
| `0..15` 40 段（100k） | 默认九段 | 甲 | 100.0000% | 91.9261% | 100.0000% | `[0, 99466, 534]` | 100.0000% |
| `0..15` 40 段（100k） | 默认九段 | 门一 F / 门一 V | 82.3070% / 58.2660% | 69.7340% / 30.0032% | 75.5210% / 27.6820% | `[17693,82013,294]` / `[41734,58222,44]` | 14.6140% / 14.6140% |
| `0..15` 40 段（100k） | 默认九段 | 门二 F / 门二 V | 14.3390% / 8.8800% | 3.6111% / 1.4841% | 2.1630% / 0.4010% | `[85661,14338,1]` / `[91120,8880,0]` | 0.0030% / 0.0030% |
| `0..15` 40 段（100k） | 无上限 | 甲 / 门一 F=V / 门二 F=V | 88.59% / 35.17% / 6.89% | 48.56% / 15.74% / 1.69% | 41.27% / 9.44% / 0.19% | 甲 d=2 为 158，门一/二为 0 | 100% / 36.34% / 14.13% |
| `0..15` 40 段（100k） | 同级别 0 | 甲=门一 / 门二 F=V | 80.6360% / 30.3170% | 48.7708% / 4.1350% | 67.2480% / 5.7230% | d=2 全 0 | 100% / 22.4260% |
| `0..5` 60 段（100k） | 默认九段 | 甲 / 门一 F / 门一 V | 100% / 91.14% / 75.50% | 93.23% / 77.52% / 40.87% | 100% / 85.32% / 48.41% | d=2: 766 / 1951 / 142 | 100% / 21.02% / 21.02% |
| `0..5` 60 段（100k） | 默认九段 | 门二 F / 门二 V | 23.4930% / 16.1600% | 6.0316% / 2.8901% | 5.9930% / 1.4950% | d=2: 13 / 0 | 0.0170% / 0.0170% |
| `0..15` 60 段（100k） | 默认九段 | 甲 | 100.0000% | 94.5283% | 100.0000% | `[0, 92593, 7407]` | 100.0000% |
| `0..15` 60 段（100k） | 默认九段 | 门一 F / 门一 V | 82.2260% / 58.3760% | 67.7976% / 22.6036% | 75.5600% / 27.6800% | `[17774,72287,9939]` / `[41624,57933,443]` | 5.4160% / 5.4160% |
| `0..15` 60 段（100k） | 默认九段 | 门二 F / 门二 V | 14.2750% / 8.9600% | 2.3814% / 0.9891% | 2.0660% / 0.3600% | `[85725,14275,0]` / `[91040,8960,0]` | 0.0000% / 0.0000% |
| `0..15` 60 段（100k） | 无上限 | 甲 / 门一 F=V / 门二 F=V | 89.49% / 35.25% / 6.69% | 41.02% / 12.06% / 1.13% | 45.97% / 10.33% / 0.15% | 甲 d=2 为 311，门一/二为 0 | 100% / 33.21% / 13.01% |
| `0..15` 60 段（100k） | 同级别 0 | 甲=门一 / 门二 F=V | 80.8730% / 30.6750% | 39.5037% / 2.8068% | 67.4520% / 5.8830% | d=2 全 0 | 100% / 22.2010% |
| `0..20` 80 段（50k） | 默认九段 | 甲 | 100.0000% | 96.0770% | 100.0000% | `[0, 5029, 44971]` | 100.0000% |
| `0..20` 80 段（50k） | 默认九段 | 门一 F / 门一 V | 80.4480% / 55.8100% | 62.9545% / 16.1402% | 73.7600% / 25.8420% | `[9776,15486,24738]` / `[22095,26831,1074]` | 1.5820% / 1.5820% |
| `0..20` 80 段（50k） | 默认九段 | 门二 F / 门二 V | 13.1620% / 8.3360% | 1.5408% / 0.6599% | 1.7140% / 0.3480% | `[43419,6581,0]` / `[45832,4168,0]` | 0.0000% / 0.0000% |
| `0..20` 80 段（50k） | 无上限 | 甲 / 门一 F=V / 门二 F=V | 89.25% / 34.26% / 5.79% | 31.82% / 8.48% / 0.68% | 44.98% / 9.51% / 0.12% | 甲 d=2 为 342，门一 1，门二 0 | 100% / 31.85% / 12.95% |
| `0..20` 80 段（50k） | 同级别 0 | 甲=门一 / 门二 F=V | 78.5660% / 28.2360% | 29.3415% / 1.8812% | 64.4700% / 5.0240% | d=2 全 0 | 100% / 24.3100% |

注：在 `0..5` 60 段和 `0..15` 60 段的默认九段上，出现「门一 Filter 的 `d=2` 数量高于甲」（如 60 段 `0..15` 为 9,939 对 7,407）的现象，其成因是处理一在 L0 滤去长偶块后改取较短奇块，反而产生更多第 1 层段列，使其提前达到第 1 层成块长度；而在 80 段 `0..20` 上甲达到 44,971（89.94%），门一 Filter 为 24,738（49.48%），门一 Veto 仅 1,074（2.15%），门二均为 0。

### 3.4 一致域双向充要定理与全量零偏差核验

在 `PartBGates.lean` 中，我们证明了通用双向充要定理 `sameCuts_iff_allBlocksPassGate`，并证明全部 4 类加门构造（`vetoGateRule_aligned`、`sameLevel0FilterGate_aligned`、`carryNineFilterGate_aligned`、`noCapFilterGate_aligned`，覆盖全部 12 个加门规则）均满足 `GateAligned` 契约：
> 对任意线序载体与有限交替段列，加门规则与不加门规则给出的规范塔切点表完全相同（`tGated.val.cuts = tOrig.val.cuts`），当且仅当不加门规范塔每一层每一块均通过该门（`AllBlocksPassGate g tOrig.val`）。

附带推论：对同一规则同一门，处理一（Filter）与处理二（Veto）与甲相同塔的集合完全重合（均精确等于 `AllBlocksPassGate g tOrig`）。在全部 19 批逾 1.75 亿条序列 × 3 规则 × 4 加门变体上，实测 `sameAsBase == baseAllPassGate` 全部 `[EQ_OK]` 零偏差，且每批 Filter 与 Veto 的 `sameT` 计数逐位相等。

量化代价：随序列增长，一致域以指数速率坍塌。对默认九段规则，门一一致域在 `0..5` 13 段尚有 84.73%，到 60 段 `0..15` 仅余 5.42%，80 段 `0..20` 仅余 1.58%；门二一致域在 `0..5` 13 段仅 12.86%，到 40 段 `0..15` 仅余 0.0030%（3 / 100,000），在 60 段 `0..15` 与 80 段 `0..20` 均彻底归零（0 / 100,000 与 0 / 50,000）。

### 3.5 门二下无上限三处行为与七种候选修法的全层无分歧（引用 `#2477`）

我们将 `#2477` 预研的 `NoCapUpperTheorems.lean` 与 `NoCapUpperCandidates.lean` 直接引入固定基线 `405fb246...`（零警告通过，仅调整跨文件 `import` 路径），并在 `PartBUpperShape.lean` 中将其与门二逐层归纳定理 `tower_gate2_all_stages_alt_joined` 串联，证成总装定理 `gate2_tower_all_stages_noCap_unified` 及两个推论（`noCapVeto_gate2_all_stages_unified`、`noCapFilter_gate2_all_stages_unified`）：

1. **前提逐层满足**：对任意交替共端折线 `z : Zigzag P` 与任意每层每块过门二的合法塔（覆盖门二全部 6 个加门规则），`tower_gate2_all_stages_alt_joined` 证明塔中**每一层**（第 0 层、第 1 层、第 2 层直至塔顶）均恒满足 `Alternating st.items ∧ Joined st.items`。
2. **三处行为彻底消失**：在每一层上，`dep_eq_on_zigzag_offline`、`dep_eq_on_zigzag_online` 与 `zigzag_hit_props` 自动生效，离线与在线离开位置均恒等于默认规则途径二 `pullbackDep?`，每次扫描命中必走 `.viaThird`、必满足 `k + 1 = z.stop`、扩展标志为真必同侧，不存在跳枢、不存在独立扩展抢占、不存在反向扩展。
3. **七种候选修法离线、在线全无分歧**：对全部候选策略参数组合 `(sp : ExpStartPolicy, cp : ClosurePolicy, sameSide : Bool)`（涵盖 `#2477` 全部七种候选修法），`cand_eq_scanHitB_on_zigzag` 与 `cand_online_eq_on_zigzag` 在门二规范塔的每一层均成立，离线与在线结果均与现行基线 `scanHitB?`、`onlineScanHitB?` 逐点恒等。
4. **附带观察（无上限 Filter 与 Veto 在门二下逐项相等的机理）**：因为门二任意层满足 `Alternating ∧ Joined`，由 `zigzag_hit_props` 知无上限扫描器对给定起核点只可能产出唯一的连续离开切点 `cutEnd = z.stop`；若该切点不过门，扫描器后续步骤无法产出其他合法切点，故处理一与处理二在门二全层及门一第 0 层行为完全一致（实测 19 批全量数据上 `NoCap` 的 `G2_Filter` 与 `G2_Veto` 每一项指标 100% 逐位相等）。

---

## 四、C 项（与九段、前导段的关系，只做读数）

以下全部三项读数均取自 B 项同一批输入（完整日志 `logs/enum_full.log`）。

### 4.1 九段延伸里三组各自成核占比

口径说明：对任一满足 `Center.window? xs s (s + 9) = some _` 的九段延伸窗口，将其拆为三组连续三段：第 1 组 `[s, s+3)`（因 `window?` 存在故恒 100% 成核）、第 2 组 `[s+3, s+6)`、第 3 组 `[s+6, s+9)`，统计各组 `CanSeedCenter` 为真及三组同时成核（`all3`）的占比。主表以「默认九段 L0 实际封顶窗口（`C9 L0 CapWindows`）」为分母，并附原始序列所有 9 延伸窗口（`AllRaw9ExtWins`）作对照。

| 批次 | C9 L0 封顶窗数（分母） | 第 1 组成核 | 第 2 组成核 | 第 3 组成核（数 / 占比） | 三组同时成核 | 对照：原始全部 9 延伸窗（分母）及第 3 组占比 |
|---|---:|---:|---:|---:|---:|---|
| `0..5` 9 段 | 497,822 | 100.0000% | 100.0000% | 485,814 (97.5879%) | 97.5879% | 497,822 / 97.5879% |
| `0..5` 10 段 | 1,907,870 | 100.0000% | 100.0000% | 1,885,814 (98.8439%) | 98.8439% | 3,722,400 / 98.1049% |
| `0..5` 11 段 | 6,669,238 | 100.0000% | 100.0000% | 6,572,398 (98.5480%) | 98.5480% | 19,744,224 / 98.2569% |
| `0..5` 12 段 | 23,917,326 | 100.0000% | 100.0000% | 23,597,150 (98.6613%) | 98.6613% | 93,283,276 / 98.3272% |
| `0..5` 13 段 | 83,942,758 | 100.0000% | 100.0000% | 82,803,846 (98.6432%) | 98.6432% | 411,092,850 / 98.3751% |
| `0..4` 14 段 | 15,860,944 | 100.0000% | 100.0000% | 15,698,624 (98.9766%) | 98.9766% | 94,235,516 / 98.7698% |
| 随机 `0..5` 40 段（100k） | 256,402 | 100.0000% | 100.0000% | 250,825 (97.8249%) | 97.8249% | 1,915,333 / 97.7220% |
| 随机 `0..15` 40 段（100k） | 157,765 | 100.0000% | 100.0000% | 151,880 (96.2698%) | 96.2698% | 1,087,785 / 96.0093% |
| 随机 `0..5` 60 段（100k） | 394,344 | 100.0000% | 100.0000% | 385,584 (97.7786%) | 97.7786% | 3,115,643 / 97.7354% |
| 随机 `0..15` 60 段（100k） | 245,767 | 100.0000% | 100.0000% | 236,657 (96.2932%) | 96.2932% | 1,770,129 / 96.0433% |
| 随机 `0..20` 80 段（50k） | 153,985 | 100.0000% | 100.0000% | 147,917 (96.0594%) | 96.0594% | 1,109,158 / 95.7575% |

读数注记：第 2 组在全部 19 批所有九段延伸窗口中恒为 **100.0000%**（因为九段延伸定义要求后继 6 段皆与前 3 段公共核重叠，从而第 2 组三段与该公共核必有共同交，保证成核）；第 3 组同理与公共核相交，唯在严格交替共端折线上仍存在约 1.0% 至 3.9% 的窗口使第 3 组三段虽然各自与前核相交但三段两两公共交为空（实测 `C9 L0 CapWindows` 下第 3 组成核占比 96.06% 至 98.98%）。此外，在全部批次中 `C9 L0 CapWindows == C9 L0 NineAtWins`（100% 封顶窗满足 `nineAt`）。

### 4.2 加门后九段升级块的保留数与保留占比

口径说明：以默认九段无门（Base）在 L0 实际切出的九段升级块总数（`Base blocks`）及含至少一个九段升级块的序列数（`Base seqs`）为分母，报告四种加门变体各自保留的九段升级块数与保留占比。

| 批次 | 基线九段升级块数（分母） | 门一 Filter 保留块数（占比） | 门一 Veto 保留块数（占比） | 门二 Filter 保留块数（占比） | 门二 Veto 保留块数（占比） |
|---|---:|---:|---:|---:|---:|
| `0..5` 9 段 | 497,822 | 497,822 (100.0000%) | 497,822 (100.0000%) | 68,756 (13.8114%) | 68,756 (13.8114%) |
| `0..5` 10 段 | 1,907,870 | 1,835,716 (96.2181%) | 1,835,716 (96.2181%) | 329,148 (17.2521%) | 329,148 (17.2521%) |
| `0..5` 11 段 | 6,669,238 | 6,381,862 (95.6910%) | 6,381,862 (95.6910%) | 1,014,820 (15.2164%) | 1,014,820 (15.2164%) |
| `0..5` 12 段 | 23,917,326 | 22,941,132 (95.9185%) | 22,941,132 (95.9185%) | 3,775,422 (15.7853%) | 3,775,422 (15.7853%) |
| `0..5` 13 段 | 83,942,758 | 80,440,248 (95.8275%) | 80,440,248 (95.8275%) | 13,158,446 (15.6755%) | 13,158,446 (15.6755%) |
| `0..4` 14 段 | 15,860,944 | 15,397,710 (97.0794%) | 15,397,582 (97.0786%) | 3,182,134 (20.0627%) | 3,169,464 (19.9828%) |
| 随机 `0..5` 40 段（100k） | 256,402（98,043 序列） | 223,670 (87.2341%) | 170,792 (66.6110%) | 19,524 (7.6146%) | 15,728 (6.1341%) |
| 随机 `0..15` 40 段（100k） | 157,765（86,446 序列） | 118,525 (75.1276%) | 74,663 (47.3255%) | 3,799 (2.4080%) | 3,138 (1.9890%) |
| 随机 `0..5` 60 段（100k） | 394,344（99,789 序列） | 330,945 (83.9229%) | 215,004 (54.5219%) | 20,440 (5.1833%) | 15,925 (4.0384%) |
| 随机 `0..15` 60 段（100k） | 245,767（95,506 序列） | 174,374 (70.9509%) | 85,188 (34.6621%) | 3,795 (1.5441%) | 3,177 (1.2927%) |
| 随机 `0..20` 80 段（50k） | 153,985（48,871 序列） | 99,051 (64.3251%) | 37,832 (24.5686%) | 1,447 (0.9397%) | 1,236 (0.8027%) |

读数注记：九段升级块长固定为 9（奇数），门一仅拦去逆向九段块及受前驱块截断影响的后续块；门二要求九段振荡的凸包最高最低恰好落在首尾端点，导致长折线上 92% 至 99% 的九段升级块被门二消灭（80 段 `0..20` 仅余 0.94% 与 0.80%）。

### 4.3 首三段不成核（存在前导段）的输入占比

口径说明：统计 `CanSeedCenter xs 0 = false` 的输入占比（`Lead`），以及其中后续位置存在成核（`laterSeed`）的占比。

| 批次 | 分母（折线总数） | 首三段不成核数（占比） | 后续存在成核数（占比） |
|---|---:|---:|---:|
| `0..5` 6 段 | 16,544 | 774 (4.6784%) | 774 (4.6784%) |
| `0..5` 7 段 | 58,112 | 2,796 (4.8114%) | 2,796 (4.8114%) |
| `0..5` 8 段 | 204,182 | 9,726 (4.7634%) | 9,726 (4.7634%) |
| `0..5` 9 段 | 717,342 | 34,284 (4.7793%) | 34,284 (4.7793%) |
| `0..5` 10 段 | 2,520,286 | 120,312 (4.7737%) | 120,312 (4.7737%) |
| `0..5` 11 段 | 8,854,588 | 422,862 (4.7756%) | 422,862 (4.7756%) |
| `0..5` 12 段 | 31,109,184 | 1,485,456 (4.7750%) | 1,485,456 (4.7750%) |
| `0..5` 13 段 | 109,297,012 | 5,219,148 (4.7752%) | 5,219,148 (4.7752%) |
| `0..4` 9 至 14 段（以 14 段计） | 19,246,280 | 657,224 (3.4148%) | 657,224 (3.4148%) |
| 随机 `0..5` 40 段（100k） | 100,000 | 8,159 (8.1590%) | 8,159 (8.1590%) |
| 随机 `0..15` 40 段（100k） | 100,000 | 19,364 (19.3640%) | 19,364 (19.3640%) |
| 随机 `0..5` 60 段（100k） | 100,000 | 8,034 (8.0340%) | 8,034 (8.0340%) |
| 随机 `0..15` 60 段（100k） | 100,000 | 19,127 (19.1270%) | 19,127 (19.1270%) |
| 随机 `0..20` 80 段（50k） | 50,000 | 10,717 (21.4340%) | 10,717 (21.4340%) |

读数注记：首三段不成核（即形成前导段）的概率随价位档数增大而单调上升（`0..4` 约 3.41%、`0..5` 全枚举约 4.78%、`0..5` 均匀转移随机游走约 8.1%、`0..15` 约 19.2%、`0..20` 达 21.43%）；且在 6 段及以上所有严格交替共端折线上，首三段不成核后 100% 在后续位置出现成核（这也解释了同级别 0 在 `0..15`/`0..20` 随机长折线上为何有 19% 至 21% 的输入整条空塔，因同级别 0 不搜索前导段）。

---

## 五、每条定理陈述原文

以下逐字抄录本次新增 5 个原创模块中的全部 **94 条公开定理**，以及 B 项第 5 条直接引用并在固定基线上重编核验的 **5 条 `#2477` 交替共端恒同定理**，均未经任何缩写或改写。

### BaseDefs.lean

```lean
theorem alternating_of_isChain {xs : List (Seg P)}
    (h : xs.IsChain (fun a b => a.dir ≠ b.dir)) : Alternating xs
```

```lean
theorem alternating_of_altSeq (s : AltSeq P) : Alternating s.items
```

```lean
theorem joined_of_zigzag (z : Zigzag P) : Joined z.val.items
```

```lean
theorem alternating_dir_at {xs : List (Seg P)} (halt : Alternating xs)
    {k : Nat} (hk : k < xs.length) (h0 : 0 < xs.length) :
    xs[k].dir = if k % 2 = 0 then xs[0].dir else xs[0].dir.flip
```

```lean
theorem hullInterval_le_lo (a : Bar P) (bs : List (Bar P)) :
    (hullInterval a bs).lo ≤ a.lo ∧ a.hi ≤ (hullInterval a bs).hi
```

```lean
theorem mem_hullInterval {x0 x : Bar P} {bs : List (Bar P)} (hx : x ∈ x0 :: bs) :
    (hullInterval x0 bs).lo ≤ x.lo ∧ x.hi ≤ (hullInterval x0 bs).hi
```

```lean
theorem hullInterval_contains_all {a : Bar P} {bs : List (Bar P)} {lo hi : P}
    (ha : lo ≤ a.lo ∧ a.hi ≤ hi) (hbs : ∀ b ∈ bs, lo ≤ b.lo ∧ b.hi ≤ hi) :
    lo ≤ (hullInterval a bs).lo ∧ (hullInterval a bs).hi ≤ hi
```

```lean
theorem extract_getElem_eq {α : Type _} (xs : List α) (i j n : Nat)
    (hn : n < (xs.extract i j).length) (hin : i + n < xs.length) :
    (xs.extract i j)[n]'hn = xs[i + n]'hin
```

```lean
theorem coarsen_spec {xs : List (Seg P)} {i j : Nat} {u : Seg P}
    (hc : BlockRule.coarsen xs i j .firstSegment = some u) :
    i < j ∧ j ≤ xs.length ∧
    ∃ (hi : i < xs.length) (hj1 : j - 1 < xs.length),
      u.dir = (xs[i]'hi).dir ∧
      (∀ t (ht : t < xs.length), i ≤ t → t < j →
        u.range.lo ≤ (xs[t]'ht).range.lo ∧ (xs[t]'ht).range.hi ≤ u.range.hi) ∧
      u.range.lo ≤ (xs[i]'hi).range.lo ∧ (xs[i]'hi).range.hi ≤ u.range.hi ∧
      u.range.lo ≤ (xs[j - 1]'hj1).range.lo ∧ (xs[j - 1]'hj1).range.hi ≤ u.range.hi
```

```lean
theorem seamMonotone_of_joined {ys : List (Seg P)} (hj : Joined ys) : SeamMonotone ys
```

```lean
theorem not_seamMonotone_of_mid_down_jump {ys : List (Seg P)} {i : Nat} {s0 s1 s2 : Seg P}
    (h0 : ys[i]? = some s0) (h1 : ys[i + 1]? = some s1) (h2 : ys[i + 2]? = some s2)
    (hd : s1.dir = .down) (hgap : s0.range.hi < s2.range.lo) :
    ¬ SeamMonotone ys
```

```lean
theorem netDirOf_eq_flip_iff (d : Dir) (p0 pn : P) :
    netDirOf d p0 pn = d.flip ↔ (match d with | .up => pn < p0 | .down => p0 < pn)
```

```lean
theorem relabelStageNet_preserves_range_source (base : List (Seg P)) (cuts : List Nat)
    (ys : List (Seg P)) (hlen : (cuts.zip cuts.tail).length = ys.length) :
    (relabelStageNet base cuts ys).map (fun s => (s.range, s.source)) =
      ys.map (fun s => (s.range, s.source))
```

### PartAConsumers.lean

```lean
theorem sameRanges_length {xs ys : List (Seg P)} (h : SameRanges xs ys) :
    xs.length = ys.length
```

```lean
theorem sameRanges_getElem? {xs ys : List (Seg P)} (h : SameRanges xs ys) (i : Nat) :
    (xs[i]?).map Seg.range = (ys[i]?).map Seg.range
```

```lean
theorem sameRanges_drop {xs ys : List (Seg P)} (h : SameRanges xs ys) (k : Nat) :
    SameRanges (xs.drop k) (ys.drop k)
```

```lean
theorem sameRanges_extract {xs ys : List (Seg P)} (h : SameRanges xs ys) (i j : Nat) :
    SameRanges (xs.extract i j) (ys.extract i j)
```

```lean
theorem sameRanges_of_relabelStageNet (base : List (Seg P)) (cuts : List Nat) (ys : List (Seg P))
    (hlen : (cuts.zip cuts.tail).length = ys.length) :
    SameRanges (relabelStageNet base cuts ys) ys
```

```lean
theorem seedBounds_eq_of_sameRange {a b c a' b' c' : Seg P}
    (ha : a.range = a'.range) (hb : b.range = b'.range) (hc : c.range = c'.range) :
    Center.seedBounds a b c = Center.seedBounds a' b' c'
```

```lean
theorem canSeedCenter_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (i : Nat) :
    Center.CanSeedCenter xs i = Center.CanSeedCenter ys i
```

```lean
theorem extRun_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (start : Nat) :
    extRun xs start = extRun ys start
```

```lean
theorem window_core_zone_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (i j : Nat) :
    (Center.window? xs i j).map (fun z => (z.start, z.stop, z.core, z.zone)) =
    (Center.window? ys i j).map (fun z => (z.start, z.stop, z.core, z.zone))
```

```lean
theorem window_isSome_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (i j : Nat) :
    (Center.window? xs i j).isSome = (Center.window? ys i j).isSome
```

```lean
theorem firstSeedFrom_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (start : Nat) :
    firstSeedFrom xs start = firstSeedFrom ys start
```

```lean
theorem extends_leaves_eq_of_sameRange {z1 z2 : Center P} {s1 s2 : Seg P}
    (hc : z1.core = z2.core) (hr : s1.range = s2.range) :
    (z1.extendsWith s1 ↔ z2.extendsWith s2) ∧
    (z1.leavesUp s1 ↔ z2.leavesUp s2) ∧
    (z1.leavesDown s1 ↔ z2.leavesDown s2)
```

```lean
theorem nineAt_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (i : Nat) :
    nineAt xs i = nineAt ys i
```

```lean
theorem blockExtWithin_eq_of_sameRanges {xs ys : List (Seg P)} (h : SameRanges xs ys) (bound : Nat) :
    blockExtWithin bound xs = blockExtWithin bound ys
```

```lean
theorem phaseAt_eq_of_sameRanges {d1 d2 : Decomposition P}
    (hr : SameRanges d1.steps d2.steps)
    (horig : d1.origin = d2.origin)
    (hrec : ∀ cut, (d1.recent d1.origin cut).map (fun z => (z.stop, z.core)) =
                   (d2.recent d2.origin cut).map (fun z => (z.stop, z.core)))
    (cut : Nat) :
    phaseAt d1 cut = phaseAt d2 cut
```

```lean
theorem divJudge_eq_of_sameSources_closing (recipe : ForceRecipe) (mode : ForceCompareMode)
    (h : List ℚ) (d1 d2 : Decomposition ℚ) (z1 z2 : Center ℚ) (i j : Nat)
    (hsrc : d1.steps.map Seg.source = d2.steps.map Seg.source)
    (hclose : d1.closingDir? j = d2.closingDir? j)
    (hcs : d1.ledger.centers.map (fun p => (p.start, p.stop)) =
           d2.ledger.centers.map (fun p => (p.start, p.stop)))
    (hzs : z1.start = z2.start) (hzp : z1.stop = z2.stop)
    (hzc : z1.core = z2.core)
    (hzcov : z1.cover.map Seg.source = z2.cover.map Seg.source) :
    divJudge recipe mode h d1 z1 i j = divJudge recipe mode h d2 z2 i j
```

```lean
theorem reversed_block_directedEndpoints_conflict {xs : List (Seg P)} {i j : Nat} {u : Seg P}
    (hc : BlockRule.coarsen xs i j .firstSegment = some u)
    (hrev : isReversedBlock xs i j = true) :
    ∃ (d : Dir) (p0 pn : P),
      blockRealEndpoints? xs i j = some (d, p0, pn) ∧
      (∀ ep : DirectedEndpoints u, ¬ (ep.entry = p0 ∧ ep.exit = pn)) ∧
      (∃ ep : DirectedEndpoints (relabelSegNet xs i j u), ep.entry = p0 ∧ ep.exit = pn)
```

```lean
theorem wit_A1_C9_zSegs_zZone :
    StrictSegs zigA1_C9.val.items ∧
    ValidDecomp towerA1_C9 = true ∧
    IsLocalCanonical towerA1_C9 = true ∧
    isReversedBlock zigA1_C9.val.items 6 10 = true ∧
    zA1_C9Curr.zSegs.length = 2 ∧
    zA1_C9Net.zSegs.length = 1 ∧
    zA1_C9Curr.zZone.hull.lo = 0 ∧ zA1_C9Curr.zZone.hull.hi = 9 ∧
    zA1_C9Net.zZone.hull.lo = 1 ∧ zA1_C9Net.zZone.hull.hi = 9 ∧
    zA1_C9Curr.zZone.hull ≠ zA1_C9Net.zZone.hull
```

```lean
theorem wit_A1_NC_zSegs_zZone :
    StrictSegs zigA1_NC.val.items ∧
    ValidDecomp towerA1_NC = true ∧
    IsLocalCanonical towerA1_NC = true ∧
    isReversedBlock zigA1_NC.val.items 0 4 = true ∧
    isReversedBlock zigA1_NC.val.items 4 8 = true ∧
    zA1_NCCurr.zSegs.length = 3 ∧
    zA1_NCNet.zSegs.length = 2 ∧
    zA1_NCCurr.zZone.hull.lo = 0 ∧ zA1_NCCurr.zZone.hull.hi = 8 ∧
    zA1_NCNet.zZone.hull.lo = 1 ∧ zA1_NCNet.zZone.hull.hi = 8 ∧
    zA1_NCCurr.zZone.hull ≠ zA1_NCNet.zZone.hull
```

```lean
theorem wit_A2_C9_expands_classifyTrend :
    StrictSegs zigA2_C9.val.items ∧
    ValidDecomp towerA2_C9 = true ∧
    IsLocalCanonical towerA2_C9 = true ∧
    isReversedBlock zigA2_C9.val.items 6 10 = true ∧
    z1A2Curr.zZone.hull.lo = 0 ∧ z1A2Curr.zZone.hull.hi = 48 ∧
    z1A2Net.zZone.hull.lo = 0 ∧ z1A2Net.zZone.hull.hi = 24 ∧
    relPos z1A2Curr.zZone z2A2Curr.zZone = .expansionUp ∧
    relPos z1A2Net.zZone z2A2Net.zZone = .separatedUp ∧
    expandsWith z1A2Curr z2A2Curr = true ∧
    expandsWith z1A2Net z2A2Net = false ∧
    classifyTrend finA2Curr = none ∧
    classifyTrend finA2Net = some .uptrend
```

```lean
theorem wit_A3_C9_thirdBreak_and_online :
    StrictSegs zigA3_C9.val.items ∧
    ValidDecomp towerA3_C9 = true ∧
    IsLocalCanonical towerA3_C9 = true ∧
    isReversedBlock zigA3_C9.val.items 18 22 = true ∧
    zA3Curr.thirdAt .up ysA3 3 = true ∧
    zA3Net.thirdAt .up ysA3Net 3 = false ∧
    zA3Curr.departureIndex? .up ysA3 = some 3 ∧
    zA3Net.departureIndex? .up ysA3Net = none ∧
    zA3Curr.destroyed ysA3 = true ∧
    zA3Net.destroyed ysA3Net = false ∧
    firstBreakOrExpand? ysA3 0 false = some (4, false) ∧
    firstBreakOrExpand? ysA3Net 0 false = none ∧
    firstOnlineBreakOrExpand? ysA3 0 false = some (4, false) ∧
    firstOnlineBreakOrExpand? ysA3Net 0 false = none ∧
    rNoCap.rank 1 ysA3 [] 0 4 = some 0 ∧
    rNoCap.rank 1 ysA3Net [] 0 4 = none ∧
    BreakoutRetest .up zA3Curr.core ysA3 5 (fun _ => some (2, 8)) false true = true ∧
    BreakoutRetest .up zA3Net.core ysA3Net 5 (fun _ => some (2, 8)) false true = false
```

```lean
theorem wit_A3_NC_thirdBreak_and_online :
    StrictSegs zigA3_NC.val.items ∧
    ValidDecomp towerA3_NC = true ∧
    IsLocalCanonical towerA3_NC = true ∧
    isReversedBlock zigA3_NC.val.items 21 25 = true ∧
    zA3_NCCurr.departureIndex? .down ysA3_NC = some 3 ∧
    zA3_NCNet.departureIndex? .down ysA3_NCNet = none ∧
    zA3_NCCurr.destroyed ysA3_NC = true ∧
    zA3_NCNet.destroyed ysA3_NCNet = false ∧
    firstOnlineBreakOrExpand? ysA3_NC 0 false = some (4, false) ∧
    firstOnlineBreakOrExpand? ysA3_NCNet 0 false = none
```

```lean
theorem wit_A4_thirdPoint_and_oscillation :
    thirdGeometry dA3Curr .up 5 = true ∧
    thirdGeometry dA3Net .up 5 = false ∧
    isThirdBuy dA3Curr 5 = true ∧
    isThirdBuy dA3Net 5 = false ∧
    isOscillationBuy dA1Curr 3 = false ∧
    isOscillationBuy dA1Net 3 = true ∧
    isOscillationSell dA1Curr 3 = true ∧
    isOscillationSell dA1Net 3 = false
```

```lean
theorem wit_A4_firstSell_secondSell_and_dynamics :
    StrictSegs zigA4_Full.val.items ∧
    ValidDecomp towerA4_Full = true ∧
    IsLocalCanonical towerA4_Full = true ∧
    isReversedBlock zigA4_Full.val.items 6 10 = true ∧
    isReversedBlock zigA4_Full.val.items 13 17 = true ∧
    isFirstSell dA4Curr constTrueJudge 9 = false ∧
    isFirstSell dA4Net constTrueJudge 9 = true ∧
    secondStrength? dA4Curr constTrueJudge .down 11 = none ∧
    secondStrength? dA4Net constTrueJudge .down 11 = some .intermediate ∧
    isSecondSell dA4Curr constTrueJudge 11 = false ∧
    isSecondSell dA4Net constTrueJudge 11 = true ∧
    DivGeometry.trendSide .up [z1A4Q, z2A4Q] = false ∧
    DivGeometry.trendSide .up [z1A4NQ, z2A4NQ] = true ∧
    (ForceWindow.ofDecomp? dA4QCurr 3 4 none).isNone = true ∧
    (ForceWindow.ofDecomp? dA4QNet 3 4 none).isSome = true ∧
    DivGeometry.leaveAt dA4QCurr z1A4Q .up 2 = true ∧
    DivGeometry.leaveAt dA4QNet z1A4NQ .up 2 = false
```

```lean
theorem wit_A5_trendFormingProspect :
    StrictSegs zigA5_TFP.val.items ∧
    ValidDecomp towerA5_TFP = true ∧
    IsLocalCanonical towerA5_TFP = true ∧
    isReversedBlock zigA5_TFP.val.items 18 25 = true ∧
    TrendFormingProspect ysA5_TFP [zA5Curr] .up 6 = true ∧
    TrendFormingProspect ysA5_TFPNet [zA5Net] .up 6 = false
```

```lean
theorem wit_A6_no_real_divFrame_curr (rule : BlockRule.{0})
    (f : DivFrame rule 1 (hA6Pre ++ hA6Tail))
    (hsteps : f.stage.steps = ysA6CurrQ) : False
```

```lean
theorem wit_A6_trendEndClassify_net_true_curr_impossible :
    StrictSegs zigA6Full.val.items ∧
    ValidDecomp towerA6Full = true ∧
    IsLocalCanonical towerA6Full = true ∧
    trendEndClassify anyBlockRule analyseA6Net 1 0 hA6Pre hA6Tail .up dummySpecA6 .strict .reverseThird = true ∧
    (∀ (rule : BlockRule.{0}) (an : DivAnalysis rule),
      (∀ f, an 1 (hA6Pre ++ hA6Tail) = some f → f.stage.steps = ysA6CurrQ) →
      trendEndClassify rule an 1 0 hA6Pre hA6Tail .up dummySpecA6 .strict .reverseThird = false)
```

```lean
theorem wit_A7_no_real_divFrame_curr (rule : BlockRule.{0})
    (f : DivFrame rule 1 hA4Consol)
    (hsteps : f.stage.steps = ysA4ConsolCurrQ) : False
```

```lean
theorem wit_A7_consolWindowPair_and_consolDiv :
    (DivGeometry.consolWindowPair frameA4ConsolNet 4 .up).1.isSome = true ∧
    (DivGeometry.consolWindowPair frameA4ConsolNet 4 .up).2.isSome = true ∧
    (DivGeometry.consolWindows frameA4ConsolNet 4 .up).length = 2 ∧
    (∀ (rule : BlockRule.{0}) (an : DivAnalysis rule) (spec : ForceSpec) (mode : ForceCompareMode),
      (∀ f, an 1 hA4Consol = some f → f.stage.steps = ysA4ConsolCurrQ) →
      ConsolDiv rule an 1 4 hA4Consol .up spec mode = false ∧
      ConsolDivEntry rule an 1 4 hA4Consol .up spec mode = false ∧
      ConsolDivRepeat rule an 1 4 hA4Consol .up spec mode = false)
```

### PartBGates.lean

```lean
theorem gate1_of_gate2 {A : Type u} [LinearOrder A] {xs : List (Seg A)} {i j : Nat}
    (h : gate2.pass xs i j = true) : gate1.pass xs i j = true
```

```lean
theorem gate1_iff_odd_not_reversed {A : Type u} [LinearOrder A] {xs : List (Seg A)} {i j : Nat}
    (hij : i < j) (hj : j ≤ xs.length) :
    gate1.pass xs i j = true ↔ (j - i) % 2 = 1 ∧ isReversedBlock xs i j = false
```

```lean
theorem gate1_laws : GateLaws gate1.{u}
```

```lean
theorem gate2_laws : GateLaws gate2.{u}
```

```lean
theorem vetoGateRule_det {r : BlockRule.{u}} (hd : DeterministicRule r) (g : BlockGate.{u}) :
    DeterministicRule (vetoGateRule r g)
```

```lean
theorem vetoGateRule_minThree {r : BlockRule.{u}} (hm : MinThree r) (g : BlockGate.{u}) :
    MinThree (vetoGateRule r g)
```

```lean
theorem vetoGateRule_contracts {r : BlockRule.{u}} (hc : LawContracts r) (g : BlockGate.{u}) :
    LawContracts (vetoGateRule r g)
```

```lean
theorem vetoGateRule_seeded {r : BlockRule.{u}} (hs : LawSeeded r) (g : BlockGate.{u}) :
    LawSeeded (vetoGateRule r g)
```

```lean
theorem vetoGateRule_orderInvariant {r : BlockRule.{u}} {g : BlockGate.{u}}
    (ho : LawOrderInvariant r) (hg : GateLaws g) :
    LawOrderInvariant (vetoGateRule r g)
```

```lean
theorem vetoGateRule_mirrorInvariant {r : BlockRule.{u}} {g : BlockGate.{u}}
    (hm : LawMirrorInvariant r) (hg : GateLaws g) :
    LawMirrorInvariant (vetoGateRule r g)
```

```lean
theorem vetoGateRule_stable {r : BlockRule.{u}} {g : BlockGate.{u}}
    (hc : LawContracts r) (hst : LawStable r) (hg : GateLaws g) :
    LawStable (vetoGateRule r g)
```

```lean
theorem vetoGateRule_interfaceLaws {r : BlockRule.{u}} {g : BlockGate.{u}}
    (hc : LawContracts r) (hs : LawSeeded r) (ho : LawOrderInvariant r)
    (hm : LawMirrorInvariant r) (hst : LawStable r) (hg : GateLaws g) :
    InterfaceLaws (vetoGateRule r g)
```

```lean
theorem vetoGateRule_localCanonicalUnique {r : BlockRule.{u}} (hd : DeterministicRule r)
    (hm : MinThree r) (g : BlockGate.{u})
    {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (vetoGateRule r g) dir base
```

```lean
theorem carryNineVeto_allLaws (p : CarryNineParams) {g : BlockGate.{u}} (hg : GateLaws g) :
    DeterministicRule (carryNineVeto p g) ∧ MinThree (carryNineVeto p g) ∧
    InterfaceLaws (carryNineVeto p g)
```

```lean
theorem noCapVeto_allLaws {g : BlockGate.{0}} (hg : GateLaws g) :
    DeterministicRule (noCapVeto g) ∧ MinThree (noCapVeto g) ∧ InterfaceLaws (noCapVeto g)
```

```lean
theorem sameLevel0Veto_allLaws (sub : BlockRule.{u}) {g : BlockGate.{u}} (hg : GateLaws g) :
    DeterministicRule (sameLevel0Veto sub g) ∧ MinThree (sameLevel0Veto sub g) ∧
    InterfaceLaws (sameLevel0Veto sub g)
```

```lean
theorem sameLevel0Filter_eq_veto (sub : BlockRule.{u}) (g : BlockGate.{u})
    {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    (sameLevel0FilterGate g).rank k xs past i j =
      (sameLevel0Veto sub g).rank k xs past i j ∧
    (sameLevel0FilterGate g).confirmed k xs past i j =
      (sameLevel0Veto sub g).confirmed k xs past i j
```

```lean
theorem sameLevel0Filter_allLaws (sub : BlockRule.{u}) {g : BlockGate.{u}} (hg : GateLaws g) :
    DeterministicRule (sameLevel0FilterGate g) ∧
    MinThree (sameLevel0FilterGate g) ∧
    InterfaceLaws (sameLevel0FilterGate g)
```

```lean
theorem naiveFilter_carryNine_gate1_not_det :
    ¬ DeterministicRule (naiveFilterRule (carryNineRule .default) gate1.{0})
```

```lean
theorem naiveFilter_carryNine_gate2_not_det :
    ¬ DeterministicRule (naiveFilterRule (carryNineRule .default) gate2.{0})
```

```lean
theorem carryNineFilterGate_det (p : CarryNineParams) (g : BlockGate.{u}) :
    DeterministicRule (carryNineFilterGate p g)
```

```lean
theorem carryNineFilterGate_minThree (p : CarryNineParams) (g : BlockGate.{u}) :
    MinThree (carryNineFilterGate p g)
```

```lean
theorem carryNineFilterGate_interfaceLaws (p : CarryNineParams) {g : BlockGate.{u}} (hg : GateLaws g) :
    InterfaceLaws (carryNineFilterGate p g)
```

```lean
theorem carryNineFilterGate_localCanonicalUnique (p : CarryNineParams) (g : BlockGate.{u})
    {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (carryNineFilterGate p g) dir base
```

```lean
theorem noCapFilterGate_det (g : BlockGate.{0}) : DeterministicRule (noCapFilterGate g)
```

```lean
theorem noCapFilterGate_minThree (g : BlockGate.{0}) : MinThree (noCapFilterGate g)
```

```lean
theorem noCapFilterGate_interfaceLaws {g : BlockGate.{0}} (hg : GateLaws g) :
    InterfaceLaws (noCapFilterGate g)
```

```lean
theorem noCapFilterGate_localCanonicalUnique (g : BlockGate.{0})
    {P : Type} [LinearOrder P] {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (noCapFilterGate g) dir base
```

```lean
theorem sameCuts_iff_allBlocksPassGate {P : Type u} [LinearOrder P]
    {r rg : BlockRule.{u}} {g : BlockGate.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (hal : GateAligned r rg g)
    (tOrig : LocalCanonicalDecomp r dir base)
    (tGated : LocalCanonicalDecomp rg dir base) :
    tGated.val.cuts = tOrig.val.cuts ↔ AllBlocksPassGate g tOrig.val
```

```lean
theorem vetoGateRule_aligned (r : BlockRule.{u}) (g : BlockGate.{u}) :
    GateAligned r (vetoGateRule r g) g
```

```lean
theorem sameLevel0FilterGate_aligned (sub : BlockRule.{u}) (g : BlockGate.{u}) :
    GateAligned (sameLevelRule 0 sub) (sameLevel0FilterGate g) g
```

```lean
theorem carryNineFilterGate_aligned (p : CarryNineParams) (g : BlockGate.{u}) :
    GateAligned (carryNineRule p) (carryNineFilterGate p g) g
```

```lean
theorem noCapFilterGate_aligned {g : BlockGate.{0}} (hg : GateLaws g) :
    GateAligned noCapRule (noCapFilterGate g) g
```

### PartBUpperShape.lean

```lean
theorem step_gate1_alternating {xs ys : List (Seg P)} {cuts : List Nat}
    (halt : Alternating xs)
    (hmap : (cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen xs p.1 p.2 .firstSegment) = some ys)
    (hg1 : ∀ p ∈ cuts.zip cuts.tail, gate1.pass xs p.1 p.2 = true) :
    Alternating ys
```

```lean
theorem step_gate1_seamMonotone {xs ys : List (Seg P)} {cuts : List Nat}
    (hjoin : Joined xs)
    (hmap : (cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen xs p.1 p.2 .firstSegment) = some ys)
    (hg1 : ∀ p ∈ cuts.zip cuts.tail, gate1.pass xs p.1 p.2 = true) :
    SeamMonotone ys
```

```lean
theorem step_gate2_alt_joined {xs ys : List (Seg P)} {cuts : List Nat}
    (halt : Alternating xs) (hjoin : Joined xs)
    (hmap : (cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen xs p.1 p.2 .firstSegment) = some ys)
    (hg2 : ∀ p ∈ cuts.zip cuts.tail, gate2.pass xs p.1 p.2 = true) :
    Alternating ys ∧ Joined ys
```

```lean
theorem step_strictSegs {xs ys : List (Seg P)} {cuts : List Nat}
    (hstr : StrictSegs xs)
    (hmap : (cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen xs p.1 p.2 .firstSegment) = some ys) :
    StrictSegs ys
```

```lean
theorem allBlocksPassGate_of_valid {r : BlockRule.{u}} {g : BlockGate.{u}}
    {dir : CoarseDirPolicy} {base : AltSeq P}
    (hsound : ∀ (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat),
      (r.rank k xs past i j).isSome = true → g.pass xs i j = true)
    {t : LevelTower r dir base} (hvd : ValidDecomp t = true) :
    AllBlocksPassGate g t
```

```lean
theorem tower_gate1_all_stages_alternating {r : BlockRule.{u}} {base : AltSeq P}
    {t : LevelTower r .firstSegment base}
    (hall : AllBlocksPassGate gate1.{u} t) :
    ∀ stages, allStagesOf t = some stages → ∀ st ∈ stages, Alternating st.items
```

```lean
theorem tower_gate1_level1_alt_seamMonotone {r : BlockRule.{u}} {z : Zigzag P}
    {t : LevelTower r .firstSegment z.val}
    (hall : AllBlocksPassGate gate1.{u} t) :
    ∀ ys, level1Of t = some ys → Alternating ys ∧ SeamMonotone ys
```

```lean
theorem tower_gate2_all_stages_alt_joined {r : BlockRule.{u}} {z : Zigzag P}
    {t : LevelTower r .firstSegment z.val}
    (hall : AllBlocksPassGate gate2.{u} t) :
    ∀ stages, allStagesOf t = some stages →
      ∀ st ∈ stages, Alternating st.items ∧ Joined st.items ∧ SeamMonotone st.items
```

```lean
theorem tower_all_stages_strictSegs {r : BlockRule.{u}} {base : AltSeq P}
    {t : LevelTower r .firstSegment base}
    (hstr : StrictSegs base.items) :
    ∀ stages, allStagesOf t = some stages → ∀ st ∈ stages, StrictSegs st.items
```

```lean
theorem gate1_level2_breaks_seamMonotone :
    StrictSegs zigGate1L2.val.items ∧
    ValidDecomp towerGate1L2_Veto = true ∧
    IsLocalCanonical towerGate1L2_Veto = true ∧
    ValidDecomp towerGate1L2_Filter = true ∧
    IsLocalCanonical towerGate1L2_Filter = true ∧
    Alternating ysGate1L2_L1 ∧
    SeamMonotone ysGate1L2_L1 ∧
    ¬ Joined ysGate1L2_L1 ∧
    Alternating ysGate1L2_L2 ∧
    ¬ SeamMonotone ysGate1L2_L2
```

```lean
theorem gate2_tower_all_stages_noCap_unified {P : Type} [LinearOrder P]
    {r : BlockRule.{0}} {z : Zigzag P} {t : LevelTower r .firstSegment z.val}
    (hall : AllBlocksPassGate gate2.{0} t) :
    ∀ stages, allStagesOf t = some stages → ∀ st ∈ stages,
      (∀ seed, noCapDepOffline? st.items seed = pullbackDep? st.items seed) ∧
      (∀ seed, noCapDepOnline? st.items seed = pullbackDep? st.items seed) ∧
      (∀ seed req hit, scanHitB? st.items seed req = some hit →
        hit.branch = .viaThird ∧ hit.k + 1 = hit.z.stop ∧
        (hit.hasExp = true → hasSameSideExpansionAfter st.items hit.z hit.side hit.k = true)) ∧
      (∀ (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) (seed : Nat) (req : Bool),
        scanHitCand? sp cp sameSide st.items seed req = scanHitB? st.items seed req ∧
        onlineScanHitCand? sp cp sameSide st.items seed req = onlineScanHitB? st.items seed req)
```

```lean
theorem noCapVeto_gate2_all_stages_unified {P : Type} [LinearOrder P]
    {z : Zigzag P} (t : LocalCanonicalDecomp (noCapVeto gate2.{0}) .firstSegment z.val) :
    ∀ stages, allStagesOf t.val = some stages → ∀ st ∈ stages,
      (∀ seed, noCapDepOffline? st.items seed = pullbackDep? st.items seed) ∧
      (∀ seed, noCapDepOnline? st.items seed = pullbackDep? st.items seed) ∧
      (∀ (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) (seed : Nat) (req : Bool),
        scanHitCand? sp cp sameSide st.items seed req = scanHitB? st.items seed req ∧
        onlineScanHitCand? sp cp sameSide st.items seed req = onlineScanHitB? st.items seed req)
```

```lean
theorem noCapFilter_gate2_all_stages_unified {P : Type} [LinearOrder P]
    {z : Zigzag P} (t : LocalCanonicalDecomp (noCapFilterGate gate2.{0}) .firstSegment z.val) :
    ∀ stages, allStagesOf t.val = some stages → ∀ st ∈ stages,
      (∀ seed, noCapDepOffline? st.items seed = pullbackDep? st.items seed) ∧
      (∀ seed, noCapDepOnline? st.items seed = pullbackDep? st.items seed) ∧
      (∀ (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) (seed : Nat) (req : Bool),
        scanHitCand? sp cp sameSide st.items seed req = scanHitB? st.items seed req ∧
        onlineScanHitCand? sp cp sameSide st.items seed req = onlineScanHitB? st.items seed req)
```

### CrossCheck.lean

```lean
theorem crosscheck_batch_1 :
    ([sample01, sample02, sample03, sample04, sample05, sample06, sample07, sample08, sample09, sample10].all checkSample) = true
```

```lean
theorem crosscheck_batch_2 :
    ([sample11, sample12, sample13, sample14, sample15, sample16, sample17, sample18, sample19, sample20].all checkSample) = true
```

```lean
theorem crosscheck_batch_3 :
    ([sample21, sample22, sample23, sample24, sample25, sample26, sample27, sample28, sample29, sample30].all checkSample) = true
```

```lean
theorem crosscheck_batch_4 :
    ([sample31, sample32, sample33, sample34, sample35, sample36, sample37, sample38, sample39, sample40].all checkSample) = true
```

```lean
theorem crosscheck_batch_5 :
    ([sample41, sample42, sample43, sample44, sample45, sample46, sample47, sample48, sample49, sample50].all checkSample) = true
```

```lean
theorem crosscheck_all_750 :
    allSamples.all checkSample = true
```

### 复用的 2477 交替共端恒同定理（NoCapUpperTheorems.lean 与 NoCapUpperCandidates.lean）

```lean
theorem dep_eq_on_zigzag_offline {xs : List (Seg P)} {seed : Nat}
    (halt : Alternating xs) (hjoin : Joined xs) :
    noCapDepOffline? xs seed = pullbackDep? xs seed
```

```lean
theorem dep_eq_on_zigzag_online {xs : List (Seg P)} {seed : Nat}
    (halt : Alternating xs) (hjoin : Joined xs) :
    noCapDepOnline? xs seed = pullbackDep? xs seed
```

```lean
theorem zigzag_hit_props {xs : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (halt : Alternating xs) (hjoin : Joined xs)
    (h : scanHitB? xs seed req = some hit) :
    hit.branch = .viaThird ∧ hit.k + 1 = hit.z.stop ∧
      (hit.hasExp = true → hasSameSideExpansionAfter xs hit.z hit.side hit.k = true)
```

```lean
theorem cand_eq_scanHitB_on_zigzag (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed : Nat} {req : Bool}
    (halt : Alternating xs) (hjoin : Joined xs) :
    scanHitCand? sp cp sameSide xs seed req = scanHitB? xs seed req
```

```lean
theorem cand_online_eq_on_zigzag (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed : Nat} {req : Bool}
    (halt : Alternating xs) (hjoin : Joined xs) :
    onlineScanHitCand? sp cp sameSide xs seed req = onlineScanHitB? xs seed req
```

---

## 六、没做完或证不出的

本节如实列出范围边界、未展开项与原因：

1. **第 3 项（丙：两层分离或替代方案的测量）**：按任务指令由另一并行任务负责，本工作完全未涉及。
2. **全枚举的段数与价位上限**：全量穷举在价位 `0..5` 推进至 13 段（`109,297,012` 条，耗时 86.7 秒），价位 `0..4` 推进至 14 段（`19,246,280` 条，耗时 32.8 秒）；`0..5` 的 14 段约 3.84 亿条，受时间与算力平衡未继续全枚举，40/60/80 段及更宽价位（`0..15`、`0..20`）改用固定种子随机严格交替共端折线抽样（每批 5 万至 10 万条）给出统计读数。
3. **A 项枚举统计中高端消费者的低频特征**：在 13 段以内的短折线全枚举中，双中枢结构与第 1 层离开回试极罕见，因此 `expandsWith`、`classifyTrend`、`thirdAt`、`firstOnlineBreakOrExpand?`、`TrendFormingProspect` 在短折线全枚举中均为 0，仅在 40/60/80 段随机长折线上呈现非零统计读数，并均已由 Lean 独立真实规范塔内核见证（A1 至 A7）确证其必然发生。另 `isFirstSell`/`isSecondSell`/`ForceWindow.ofDecomp?`/`consolWindowPair`/`trendEndClassify` 依赖外接力度判据或 `DivFrame` 构造，未纳入 C++ 批量计数，改由 Lean 内核定理（含对任意规则阻断真实 `DivFrame` 的全称定理）完整覆盖。
4. **无上限处理一与处理二在门一第 1 层失 `Joined` 后的潜在分歧**：全量 19 批逾 1.75 亿条序列上 `NoCap` 的 `G1_Filter` 与 `G1_Veto` 统计读数恰好完全相等（均未触发门一第 1 层失 `Joined` 且多候选切点分化的极端构型）。本文已在门二全层上通过 `#2477` 恒同定理说明二者为何无分歧，但未针对「门一第 1 层失 `Joined` 后 `noCapFilterGate` 与 `noCapVeto` 是否存在极长构造反例」另行搜索或证明恒等，暂记为未决边界。
5. **形式化与 C++ 引擎的等价性范围**：C++ 引擎未从 Lean 提取代码，其正确性由 `CrossCheck.lean` 的纯内核定理 `crosscheck_all_750`（50 条涵盖全部分支的样本 × 3 规则 × 5 变体 = 750 组规范塔 100% 逐位零分歧）与 1.75 亿条序列一致域恒等检查 `[EQ_OK]` 双重担保，未在 Lean 内核中穷举亿级序列。

---

## 七、产物清单、主干摘要对比、公理与构建日志、镜像同步

### 7.1 产物清单与 SHA-256

工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2493-measure/`。

| 相对路径 | 字节数 | SHA-256 |
|---|---:|---|
| `formal_math/ChanExplore/Measure2493/BaseDefs.lean` | 17622 | `ebc03047f2e2decdc66594624d09a87740de7fdc73e4af9a82214b46ffdf0930` |
| `formal_math/ChanExplore/Measure2493/PartAConsumers.lean` | 65162 | `6c155d11fbb2f7a4e096eab2aa430e5fe5a1ed6e24a912cc9f53da3fc6b19add` |
| `formal_math/ChanExplore/Measure2493/NoCapUpperTheorems.lean` | 97980 | `1389325d7a01010892fc462ad16967c1fdae70fbe8c6d4104058f076b22f41f0` |
| `formal_math/ChanExplore/Measure2493/NoCapUpperCandidates.lean` | 38591 | `a12efb8a7118e62ecc0c15bdb9c78eb9e8fa673995eb32d691c1ad39583bf43a` |
| `formal_math/ChanExplore/Measure2493/PartBGates.lean` | 114212 | `94bda84c104fba633e2db61f625b9c84dfa60a3608824f5a1b2e1aa268ef1097` |
| `formal_math/ChanExplore/Measure2493/PartBUpperShape.lean` | 36618 | `4a68993bca229b423107fc15b2da9df554ba674010cb4fa6ea0ca1f8d3c1c3d1` |
| `formal_math/ChanExplore/Measure2493/CrossCheck.lean` | 47337 | `ac3d21a48a443412413e83f10f606ca749872bb1451925679f96f5a1e4f4d884` |
| `formal_math/ChanExplore/Measure2493/AuditAllAxioms.lean` | 2141 | `9902ccf04f7b92283de05f0e1ce53d4d6d1d974d5db96a49726a1e775e7696d5` |
| `chan_engine.hpp.txt` | 20334 | `93adb1b203769a2178a8e5704cb52b2fdb78fd7ac40897f153270a6c5d2e478f` |
| `enum_2493.cpp.txt` | 40049 | `533548a70c8da1c330782f82853b4c2178502524eda03137ef047404475c7970` |
| `search_witnesses.cpp.txt` | 9220 | `404f9f5365af40139b1c9b68cbcc5e947d24369e8bb4ba0bc20cfcaf925afd71` |
| `test_handcrafted.cpp.txt` | 26070 | `8623443f784c8af07f5a1e437bc26dca5fdd6913204c4cd6ca1342db3aac8aa2` |
| `gen_crosscheck.py` | 8416 | `2e60c8bb56e5de681739f22ad40c2897b43a4982758602fe258baff516a968da` |
| `samples_2493.txt` | 17742 | `bf3a834bb37a39a4a07cb089bbb50ba21facce5ed9b6f33e57b84795caf013b3` |
| `lean.sh` | 467 | `559774a4b5fd4c23e52a1a7b4e606550f8d24f5b7c1daf9ecb78411e74bd5c98` |
| `rebuild.py` | 2437 | `747d267a73cb9f1f4243a60e03fef64850509d0d0a82b5d616890c3258f58526` |
| `baseline-before.sha256` | 5291 | `e0f3fc7613a9d65fb513f16d5ad480a43f3b84333cfe28b427bd02755bbe83b2` |
| `baseline-after.sha256` | 5291 | `e0f3fc7613a9d65fb513f16d5ad480a43f3b84333cfe28b427bd02755bbe83b2` |
| `logs/BUILD.log` | 2602 | `cddd04f4fa595f05c0f919c9d50611de28052ac84a6226cdd592838d9e04eccb` |
| `logs/AXIOMS.log` | 178841 | `e408d808bdeed2371afbba9266a5d145db71a95230547bb458826dbfc4ef45b0` |
| `logs/BASELINE_DIFF.log` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `logs/HYGIENE.log` | 38 | `1727dafa395d41eb45d59de74967a616b39cb8bb350b18d8bd397b8addead9dc` |
| `logs/enum_full.log` | 77131 | `2a36981d70ac2cd3ff1d941efe0c1d048a2bba2a1c41184fd85888e6df63addc` |

注：`REPORT.md` 自身不包含自身哈希，其最终内容以工作目录与镜像提交为准；C++ 源码同步留存 `.cpp.txt` 与 `.hpp.txt` 副本以便镜像脚本归档；临时目录 `tmp_work/` 与编译产物 `private-lib/` 不纳入源码镜像。

### 7.2 主干固定提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 文件摘要对比

- 对比范围：`formal_math/` 下从固定提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 拉取的全部 **56 个**基线文件（含 `Chan/`、`ChanTest/`、`ChanExplore/`、`Chan.lean`、`ChanExplore.lean`、`lakefile.toml`、`lean-toolchain`、`lake-manifest.json`）。
- 施工前基线摘要：`baseline-before.sha256`（SHA-256：`e0f3fc7613a9d65fb513f16d5ad480a43f3b84333cfe28b427bd02755bbe83b2`）。
- 施工后基线摘要：`baseline-after.sha256`（SHA-256：`e0f3fc7613a9d65fb513f16d5ad480a43f3b84333cfe28b427bd02755bbe83b2`）。
- 差异日志：`logs/BASELINE_DIFF.log` 精确为 **0 字节**，证明全部 56 个主干文件零修改。

### 7.3 构建日志、全量公理日志与卫生扫描位置

- **全量从零清编日志**：`/Volumes/AgentStorage/fm/tmp/fm-pre-2493-measure/logs/BUILD.log`。使用 Lean 4.36.0（`--threads=2 -D autoImplicit=false -D relaxedAutoImplicit=false -D linter.unusedVariables=true -D warningAsError=true`），复用了只读 Mathlib 预编译包，从零构建主干依赖与全部 7 个新增模块共 **33 个模块**，全部 `[OK]`，零警告、零错误。
- **全量公理清单日志**：`/Volumes/AgentStorage/fm/tmp/fm-pre-2493-measure/logs/AXIOMS.log`。由 `AuditAllAxioms.lean` 遍历环境中属于全部 7 个新增模块的每一个 `.thmInfo` 常量（含全部公开、私有、自动生成引理，总计 **1,187 条**），汇总行：`AXIOM_SUMMARY total_theorems=1187 union_axioms=[propext, Classical.choice, Quot.sound]`，退出码 0，无任何非标准公理。
- **禁用词卫生扫描日志**：`/Volumes/AgentStorage/fm/tmp/fm-pre-2493-measure/logs/HYGIENE.log`。对全部 7 个证明模块源码剥离注释后扫描 `sorry`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`admit`、`trustCompiler`、`ofReduceBool`，`SCANNED_FILES=7, FORBIDDEN_CODE_HITS=0`。
- **全量枚举与抽样日志**：`/Volumes/AgentStorage/fm/tmp/fm-pre-2493-measure/logs/enum_full.log`（19 批逾 1.75 亿条序列完整原始读数）；750 组抽样数据 `samples_2493.txt` 与 Lean 内核对拍定理 `ChanExplore.Measure2493.CrossCheck.crosscheck_all_750`。

### 7.4 镜像同步

- 同步命令：`/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "2493-measure"`
- 同步执行日志与最终镜像提交 SHA 记录于同目录 `logs/MIRROR.log`，并在最终汇报中一并给出。
