# 票 #2556 研究报告：背驰与极限五处未定问题

## 〇、基线、环境与起点证据复核

- 任务目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2556-div/`
- 主干基线：`origin/main` 提交 `6657f4e17aa4f9849019fa9c1c6524e2a06dc0f4`（提交时间 `2026-12-07T01:03:36Z`，消息：`fix(formal_math): #2551 run_lake_check.sh 改用 tee 实时流式输出日志并补 T23 行为回归 (#2554)`），已从该提交导出只读 `formal_math` 副本至临时工作区编译。
- 编译器：`Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`，只读 Mathlib 缓存取自 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`（零写入）。
- 编译开关：所有 Lean 文件统一使用 `lean -DautoImplicit=false -DrelaxedAutoImplicit=false`，零 `sorry`、零 `native_decide`、零自定义公理。
- 起点独审证据复核（镜像分支 `wip/fm-pre-research-mirror` 提交 `236b9fb291b0edce99c365d021e1742fc8db86e0`，目录 `pre-research/fm-pre-close-2322-audit/`）：对基线 `6657f4e17aa4f9849019fa9c1c6524e2a06dc0f4` 重新编译 5 份 Lean 文件，全部退出码为 0，日志见 `logs/baseline-audit2322.log`：
  - `Scope.lean`：退出码 0，`Audit2322.last_scope_is_singleton` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
  - `Regression.lean`：退出码 0（含 `stageClock`、`per_layer`、`no_uniform` 等全部定理）。
  - `Internal.lean`：退出码 0，`Audit2322.internal_reachable` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
  - `Lemmas.lean`：退出码 0。
  - `inventory/CloseoutWitnesses.lean`：退出码 0，6 条见证与定理全部依赖 `[propext, Classical.choice, Quot.sound]`。
- 引文核验口径：硬证据只认博文正本 `docs/chanlun/text/blog/`（109 课），按 `docs/agents/doctrine-rules.md` 核对行号、逐字文本、正文界（`---------↑正文---------` 之前）与行首注及行内注；答疑区及旧教义文件仅作二级旁证并单列标注。

---

## 一、第 1 处：创新极值的参照集（K-3）与出核关系

### 1.1 候选定义与主干对照

Lean 文件：`Part1ExtremeRef.lean`（sha256: `dd967998686a7a985276b0b0c0692dc7954c6c6ba594d2813f7697600227aca9`，编译退出码 `0`，日志见 `logs/part1.log`）。

把主干 `Chan/Defs/Dynamics/Divergence.lean:37` 的 `MakesNewExtreme` 与 `:200` 的 `DivGeometry.passes` 中极值参照集抽出为显式参数 `ExtremeRefKind`，构成四个并列候选：

| 代号 | 构造子 | 参照集定义 | 与主干关系 |
|---|---|---|---|
| C1 | `earlierOnly` | 仅前一比较段 `w.earlier` | `makesNewExtremeWith_earlierOnly_eq`（`rfl`）与 `passesWith_earlierOnly_eq`（`rfl`）与主干逐定义相等 |
| C2 | `betweenSegments` | 两比较段之间的闭跨度 `[w.earlier.first, w.later.first]` | 参数替换版（对应裁定 K-3 建议跨度） |
| C3 | `earlierAndCover` | `w.earlier` 与中枢覆盖 `cov`（`w.anchor = some (cov, _)` 时合取检验；无锚退化为 C1） | 参数替换版 |
| C4 | `sinceTrendStart` | 自本走势起点至后段起点 `[min trendStart w.earlier.first, w.later.first]` | 参数替换版 |

### 1.2 正文判例与规定对照

检索范围：全部 109 课正文（`docs/chanlun/text/blog/`，`---------↑正文---------` 之前，剔除行首注与行内注），关键词 `创新高|创新低|新高|新低|高点|低点|中枢震荡.*背驰|背驰.*新高|背驰.*新低`，共 138 条命中，精读 `014, 015, 024, 027, 033, 037, 038, 039, 044, 049, 053, 056, 057, 060, 061, 064, 078, 079` 课。

| 课行号与层级 | 逐字原文（已核界前且剔除注） | 数字化输入与求值定理 | C1 | C2 | C3 | C4 | 与原文对照 |
|---|---|---|---|---|---|---|---|
| `[037:20]` 正文（界 `:40`，无注） | 「还有，如果a+A+b+B+c是上涨，c一定要创出新高；a+A+b+B+c是下跌，c一定要创出新低。否则，就算c包含B的第三类买卖点，也可以对围绕B的次级别震荡用盘整背驰的方式进行判断。」 | `hK3 = [15,20,15,25,18,23]`，`b=[0,1]` 高点 20，`B` 覆盖 `[1,4]` 核 `[18,20]` 含高点 25，`c=[4,5]` 为 `18->23`（`wit_sep_c1_vs_c2_c3_c4`） | `true` | `false` | `false` | `false` | 原文要求 `c` 创出新高，否则按围绕 `B` 的盘整背驰处理；`c` 未越过 `B` 内高点 25，C1 判 `true` 与此不合，C2、C3、C4 均判 `false` |
| `[027:32]` 正文（界 `:78`，无注） | 「第三段跌破第一段的3.2元，但MACD明显出现标准的背弛形态」 | 以 0.1 元为单位 `hVanke027 = [60,32,50,35,45,30]`，`a=[0,1]` 低点 32，中枢 `[1,4]` 区间 `[35,50]`，`c=[4,5]` 跌至 30（`case_027_32_vanke_all_true`） | `true` | `true` | `true` | `true` | 四候选全与原文一致，无法区分 |
| `[061:28]` 正文（界 `:56`，已避开文末行内娇注） | 「对于65开始背驰段的内部走势，当下走到69时，并不构成任何背驰，为什么？因为背驰如果没有创新高，是不存在的。所以，只有等70点出现时，大盘才进入真正的背驰危险区。」 | `hLesson061 = [10,20,16,19,17,18,22]`，`65-66` 至 20，`66-69` 核 `[16,19]`，走到 69（18）与走到 70（22）（`case_061_28_at69_all_false_at70_all_true`） | 69:`false` / 70:`true` | 69:`false` / 70:`true` | 69:`false` / 70:`true` | 69:`false` / 70:`true` | 四候选全与原文一致；原文无具体点位显示中枢内高于 66 的震荡，无法区分 |
| `[024:40]` 正文（界 `:52`，无注） | 「9 点35的第一个红柱，由于并没创新高，所以不构成背驰」 | 同型三段结构（A 达最高点，B 回调中枢，C 第一红柱未超 A） | `false` | `false` | `false` | `false` | 四候选一致，无法区分 |
| `[038:36]` 正文（界 `:42`，无注） | 「直到下一段向上的30分钟走势类型相对前一段向上的走势类型出现不创新高或者盘整背驰为止」 | 相邻同向两段比较（中间仅一段反向段，无更高震荡） | 一致 | 一致 | 一致 | 一致 | 四候选一致，无法区分 |
| `[044:234]` 二级旁证（界 `:66` 之后，答疑区） | 「==创新高或新低才有背驰或盘整背驰的可能。未创新高的情况，其实可以按中枢震荡的方式去看，等于达不到上次震荡的力度」 | 仅作旁证，不作淘汰依据 | 旁证 | 旁证 | 旁证 | 旁证 | 未区分 C2、C3、C4 |

为什么原文正文区分不了 C2、C3、C4：在标准趋势 `a+A+b+B+c` 中，中枢 `A` 与 `B` 同向分离，前段 `a+A` 不高于 `b+B`，且 `b` 与 `B` 无缝衔接，此时 C2、C3、C4 落入一致域；正文未给出「盘整再离窗中枢前段含更高点」「两比较段间有未入枢过渡段含更高点」或「上涨趋势极早期 `a` 段冲高超过 `B` 顶」的明确数值判例。

### 1.3 两两蕴含、一致域定理与分歧见证

1. **无条件与带条件蕴含链**：
   - `c3_imp_c1`：C3 无条件蕴含 C1。
   - `c2_imp_c1`：C2 无条件蕴含 C1。
   - `c4_imp_c2`：C4 无条件蕴含 C2。
   - `c2_imp_c3_of_cover_within`：当中枢覆盖满足 `w.earlier.first ≤ cov.first ∧ cov.last ≤ w.later.first`（趋势窗与盘整入枢窗的常态）时，C2 蕴含 C3。
   - `c4_imp_c3_of_cover_within`：当中枢覆盖满足 `min trendStart w.earlier.first ≤ cov.first ∧ cov.last ≤ w.later.first` 时，C4 蕴含 C3。
2. **一致域定理**：
   - `c1_eq_c3_of_no_anchor`：无锚窗口（`w.anchor = none`）上 C1 = C3。
   - `c2_eq_c4_of_trendStart_ge`：当 `w.earlier.first ≤ trendStart`（特别在盘整入枢窗 `trendStart = w.earlier.first`）时，C2 = C4。
   - `c2_eq_c3_of_cover_fills`：当 `w.earlier` 与中枢覆盖 `cov` 无缝填满 `[w.earlier.first, w.later.first]` 时，C2 = C3。
   - `c2_boundary_irrelevant_of_progresses`：当后段满足推进守卫 `progresses h w.later side = true` 且 `w.earlier.first < w.later.first` 时，参照闭跨度含右端点 `w.later.first` 与截到 `w.later.first - 1` 等价。
   - `all_four_agree_of_earlier_dominates`：当 `w.earlier` 已达到 `[min trendStart w.earlier.first, w.later.first]` 及中枢覆盖（若在其内）的最优方向极值时，四候选全相等。
3. **全部 6 对两两分歧见证（内核 `decide +kernel` 验证）**：
   - `wit_sep_c1_vs_c2_c3_c4`（`hK3 = [15,20,15,25,18,23]`，分离 C1 与 C2、C3、C4）：C1=`true`，C2=C3=C4=`false`。
   - `wit_sep_c2_true_c3_false`（`hRepeat = [18,25,18,22,19,24]`，盘整再离窗 `cov=[0,3]` 早于 `w.earlier=[2,3]`，分离 C2 与 C3，及 C1/C2 与 C3/C4）：C1=C2=`true`，C3=C4=`false`。
   - `wit_sep_c3_true_c2_false`（`hGap = [15,20,25,18,21,19,23]`，未入枢过渡段含高点 25，分离 C3 与 C2）：C1=C3=`true`，C2=C4=`false`。与上一见证合并表明：**一般 `ForceWindow` 上 C2 与 C3 互不蕴含**。
   - `wit_sep_c123_true_c4_false`（`hEarlyTrend = [30,10,15,20,18,21,24]`，走势早期含高点 30，分离 C1/C2/C3 与 C4）：C1=C2=C3=`true`，C4=`false`。

### 1.4 结构性质对照表

| 性质 | C1 (`earlierOnly`) | C2 (`betweenSegments`) | C3 (`earlierAndCover`) | C4 (`sinceTrendStart`) |
|---|---|---|---|---|
| 镜像等变（价格取负且翻转 `side`） | 成立（`makesNewExtremeWith_mirror`） | 成立（`makesNewExtremeWith_mirror`） | 成立（`makesNewExtremeWith_mirror`） | 成立（`makesNewExtremeWith_mirror`） |
| 前缀因果（只依赖 `h.take (w.later.last + 1)`） | 无条件成立（`makesNewExtremeWith_causal`） | 无条件成立（`makesNewExtremeWith_causal`） | 仅在 `cov.last ≤ w.later.last` 时成立；一般 `ForceWindow` 不成立（反例 `wit_c3_noncausal_future_cover`） | 无条件成立（`makesNewExtremeWith_causal`） |
| 右延拓稳定（`h ++ tail` 不改结果，`w.later.last < h.length`） | 无条件成立（`makesNewExtremeWith_append_stable`） | 无条件成立（`makesNewExtremeWith_append_stable`） | 仅在 `cov.last ≤ w.later.last` 时成立 | 无条件成立（`makesNewExtremeWith_append_stable`） |

### 1.5 专门回答：创新极值是否蕴含出核（`MakesNewExtreme` 与 `Points.firstExit`）

必须区分两个不同谓词：
1. **窗口极值出核** `windowExtremeExitsCore h z side w.later`：后段全窗极值严格越过 `edge side z.core`。
2. **收束端价出核** `Points.firstExit z side lastPrice`：后段收束端价 `h[w.later.last]` 严格越过 `edge side z.core`。

内核证明与反例结论：
- **对收束端价 `Points.firstExit`**：**全部四个候选（含最强的 C4）均不蕴含 `firstExit`**。反例 `wit_all_four_not_implies_firstExit_endpoint`（`hOvershootBack = [0,20,15,25,18,30,19]`，中枢核 `[18,20]`，离开段 `c=[4,6]` 冲高至 30 后收于核内 19）：C1、C2、C3、C4 与窗口极值出核全部为 `true`，但 `firstExit zOB .up 19 = false`。补充充分条件 `window_exit_implies_firstExit_of_extreme_at_end`：若 `c` 的方向极值恰在收束端点取到，则窗口极值出核推出 `firstExit = true`。
- **对窗口极值出核 `windowExtremeExitsCore`**：
  - C3：`c3_implies_window_exit` 证明只要首成核段 `z.a` 被观测且 `z.a.source ⊆ cov`，C3 无条件蕴含窗口极值出核，无需折线前提。
  - C2 与 C4：`c2_implies_window_exit` 证明只要 `z.a.source ⊆ [w.earlier.first, w.later.first]`（趋势窗与盘整入枢窗满足），C2（进而 C4）无条件蕴含窗口极值出核。
  - C1：**即使在首尾相连的连续折线上，C1 也不蕴含窗口极值出核**。反例 `wit_c1_not_implies_window_exit_even_polyline`（`hPoly = [0,10,25,18,22,18,19]`，`b: 0->10`，`z.a: 10->25`，`z.b: 25->18`，`z.c: 18->22`，核 `[18,22]`，`c: 18->19`）：连续折线满足，C1 为 `true`（`19 > 10`），但窗口极值 19 未出核 `[18,22]`（C2、C3 均为 `false`）。此反例同时证否了裁定 `RULINGS.md:415` 关于「只参照 b 时加折线前提即成立」的纸面猜测。真正充分条件见 `c1_implies_window_exit_of_earlier_reaches_edge`：需 `w.earlier` 自身至少有一个样本不劣于 `edge side z.core`（例如回调成核 `z.a` 向下且与 `b` 共端）。

### 1.6 结论归类

- **结论类别：并列保留（C2、C3、C4 留成显式参数 `ExtremeRefKind`；C1 在 `[037:20]` 趋势背驰判例上被淘汰，不作趋势背驰主口径）**。
- **适用场合与一致域**：
  - 趋势背驰与盘整入枢窗上，只要无未入枢过渡段且走势前部无更高极值，C2、C3、C4 三者完全一致；若需无条件保证前缀因果与涵盖过渡段，适用 C2；若在盘整再离窗上要求同时越过整个中枢覆盖，适用 C3（需附带 `cov.last ≤ w.later.last`）；若要求越过本走势起点以来全部历史，适用 C4。
  - 个人倾向（非结论）：工程与公理化默认档倾向 **C2（`betweenSegments`）**，理由是它不依赖 `anchor` 是否非空、无条件满足前缀因果与右延拓稳定、自动覆盖过渡段并在趋势窗与入枢窗上无条件保证窗口极值出核。

---

## 二、第 2 处：内部反转支的入枢窗

### 2.1 独审两结论复核与五候选定义

Lean 文件：`Part2InternalBranch.lean`（sha256: `fdb916f3965d82c3150acc92b0ebe3a70ff40fee651a28388ea6a9cbf185a0aa`，编译退出码 `0`，日志见 `logs/part2.log`）。

1. **独审两结论复核（全部成立）**：
   - `sameScope_zStart_is_singleton` 与 `consolWindowPair_zStart_entry_none` 复核并重证：外层 `sameScope f.stage since h.length` 末项为 `z` 时，`sameScope f.stage z.start h.length = [z]`，且入枢窗守卫 `z.start < z.start` 恒假，故入枢窗恒为 `none`。
   - 进一步证得全称等价定理 `confirmedCaseWith_zStart_eq_repeatOnly`：主干现行定义（B1）在所有输入上与「显式只调用 `ConsolDivRepeat`」（B5）逐点相等。
   - `wit_repeat_b145_internal_b23_none` 复核：经由再离窗，主干现行版本仍可返回 `some .internalReversal`。

2. **五种候选定义**（把 `Chan/Defs/Dynamics/Divergence.lean:375` 第二支的盘背调用抽成 `InternalScopeMode`）：

| 代号 | 构造子 | 第二支盘背调用 | 与主干关系 |
|---|---|---|---|
| B1 | `zStart` | `ConsolDiv rule analyse depth z.start h side spec mode` | `confirmedCaseWith_zStart_eq`（`rfl`）与主干逐定义相等 |
| B2 | `trendSince` | `ConsolDiv rule analyse depth since h side spec mode`（走势起点） | 参数替换版 |
| B3 | `prevStart` | `ConsolDiv rule analyse depth prev.start h side spec mode`（倒数第二枢起点） | 参数替换版 |
| B4 | `prevStop` | `ConsolDiv rule analyse depth prev.stop h side spec mode`（倒数第二枢结束点） | 参数替换版 |
| B5 | `repeatOnly` | `ConsolDivRepeat rule analyse depth z.start h side spec mode` | 参数替换版，由 `confirmedCaseWith_zStart_eq_repeatOnly` 证与 B1 全称等价 |

**关键结构发现（淘汰 B2 与 B3）**：外层 `confirmedCase?`（`:361`）已通过 `guard (trendSide side zs)` 强制 `zs.length ≥ 2`，而 `consolWindowPair`（`:158`）第一行要求单枢模式匹配 `let [z] := sameScope f.stage arg h.length`。因此：
- B2（`arg = since`）使作用域长度恒 `≥ 2`，`confirmedCaseWith_trendSince_never_internal` 证明 B2 永不返回 `some .internalReversal`（连再离窗也被一并杀死）。
- B3（`arg = prev.start`）由 `sameScope_prevStart_length_ge_two` 使作用域至少含 `[prev, z]`，长度恒 `≥ 2`，`confirmedCaseWith_prevStart_never_internal` 证明 B3 同样永不返回 `some .internalReversal`。
- B4（`arg = prev.stop`）由 `sameScope_prevStop_is_singleton` 证明在任意合法分解上，只要外层 `zs.reverse = z :: prev :: rest`，从 `prev.stop` 重筛精确等于 `[z]`；当两枢间存在连接段（`prev.stop < z.start`）时，入枢窗守卫 `prev.stop < z.start` 成立，且 `xs[z.start - 1]` 严格位于 `prev` 之外；当两枢紧邻无连接段（`prev.stop = z.start`）时，自动关闭入枢窗（不误抓 `prev` 内部末段），再离窗保持完整可用。

### 2.2 正文判例与规定对照

检索范围：全部 109 课正文，关键词 `盘整背驰|趋势.*内部|中枢.*内部|第一个中枢|第二个中枢|最后一.*中枢.*背驰|围绕.*中枢.*比较|c段.*中枢|没有c|a和c`，共 99 条命中，精读 `024, 027, 032, 033, 037, 049, 053, 057, 061` 课。

| 课行号与层级 | 逐字原文（已核界前且无注） | 与第二支语义的对照 | B1/B5 | B2/B3 | B4 |
|---|---|---|---|---|---|
| `[033:24]` 正文（界 `:56`） | 「在最极端的情况下，在a+A+b+B+c的走势系列类型里，a和c并不是必然存在的，而b完全可以是一个跳空缺口，这样，整个走势就可以简化为两个孤零零的中枢。」 | 确认趋势可无独立 `c` 段，在末枢 `B` 内部完成转折 | 支持再离窗 | 恒不可达（淘汰） | 支持入枢窗与再离窗 |
| `[037:16]` 正文（界 `:40`） | 「当然，对于最后一个中枢B，背驰与盘整背驰有很多类似的地方，用多义性，可以把b、c当成B的次级波动。」 | 明确允许把连接段 `b` 与围绕末枢 `B` 的出核段 `c` 看成围绕 `B` 的盘整背驰比较（即入枢窗） | 封死入枢窗（漏判） | 恒不可达（淘汰） | 激活入枢窗（符合） |
| `[037:18]` 正文（界 `:40`） | 「其次，c必然是次级别的，也就是说，c至少包含对B的一个第三类买卖点，否则，就可以看成是B中枢的小级别波动，完全可以用盘整背驰来处理。」 | 直接对应 `confirmedCase?` 第二支 `w.last ≤ endZ`（无独立 `c`、留在 `B` 内）；用完整盘整背驰处理 | 仅认再离窗，漏掉首次出核对 `b` 盘背 | 恒不可达（淘汰） | 两窗均认（符合） |
| `[053:24]` 正文（界 `:36`） | 「注意，a+B+c中，a和c的盘整背驰，其实都可以看成是B的中枢震荡，虽然a存在时，B还没出现，但也不妨这样看。」 | 确认进入段对离开段（入枢窗）属于中枢震荡盘整背驰 | 封死入枢窗（不合） | 恒不可达（淘汰） | 激活入枢窗（符合） |
| `[061:26]` 正文（界 `:56`） | 「只要是围绕一中枢的两段走势都可以比较力度。显然，对于60-65这个1分钟中枢，55-60与65开始的一段之间就可以比较。」 | 通则两窗俱收，示例直接用入枢窗 | 封死入枢窗（不合） | 恒不可达（淘汰） | 两窗均认（符合） |

数字化内核求值对照：
- 情景 1（无独立 `c`，末枢 `B` 内部首次向上出核段 7 幅度 9 弱于连接段 `b` 段 3 幅度 17，创新高 25 > 20，随即反向离开段 8 跌破核 `[16,19]` 至 10，`wit_b4_entry_internal_b1235_none`）：B4 返回 `some .internalReversal`，B1/B2/B3/B5 全部返回 `none`。
- 情景 2（同一前缀接反向第三类卖点回试 `tail = [10, 14]`，`wit_b4_internal_vs_b1235_reverseThird`）：B4 识别为 `some .internalReversal`（末枢内部盘背后反转），B1/B2/B3/B5 因入枢窗失灵全部落入第三支 `some .reverseThird`（被误标为无盘背的直接反向三卖）。
- 情景 3（再离窗正例 `hRepPre = [0,3,0,3,16,20,14,24,16,25]`、`tail = [12]`，`wit_repeat_b145_internal_b23_none`）：B1、B4、B5 均返回 `some .internalReversal`，B2、B3 返回 `none`。

### 2.3 两两关系、一致域与结构性质

- **全称等价与单调保留**：
  - `confirmedCaseWith_zStart_eq_repeatOnly`：B1 与 B5 在所有输入上逐点相等。
  - `b1_internal_implies_b4_internal`：B1 返回 `some .internalReversal` 必蕴含 B4 返回 `some .internalReversal`（核心原因：`consolWindowPair_departure_eq_of_same_singleton` 证明在单枢作用域下再离窗分量不依赖起点参数）。
- **B1 与 B4 的精确一致域**：
  - `b1_eq_b4_when_adjacent_centers`：当倒数两枢紧邻无连接段（`prev.stop = z.start`）时，B1 = B4。
  - `b1_eq_b4_when_entry_window_fails`：当在 `prev.stop` 下入枢窗不存在或调用方 `spec` 未命中入枢窗（例如指名再离窗）时，B1 = B4。
- **结构性质**：
  - 因果性：B4 与 B1 同样只读 `analyse depth h` 与 `analyse depth (h ++ tail)`，不读任何未来样本。
  - 镜像对称：`prev.stop` 与 `z.start` 均为段表下标，价格取负与方向翻转下保持不变。
  - 边界注记：若两枢间存在多段连接段（`prev.stop + 1 < z.start`），`consolWindowPair` 的入枢窗只取紧邻末枢的末连接段 `xs[z.start - 1]`，而非 `trendWindowOfDecomp?` 合并后的整段 `prev.stop .. z.start - 1`；在单段连接段（`prev.stop + 1 = z.start`）时二者重合。

### 2.4 结论归类与受影响主干清单

- **结论类别：唯一幸存（B4：`prev.stop`；主干现行 B1 的 `z.start` 属起点取错）**。
  理由：B2（`since`）与 B3（`prev.start`）由全称定理证为恒不可达而淘汰；B1（`z.start`）等价于 B5（只认再离窗），违背 `[037:16]`、`[037:18]`、`[053:24]`、`[061:26]` 与 `#2322` U-2 对盘整背驰应容许入枢窗（进入段 `b` 与末枢内离开段比较）的要求，并在无前次出核的末枢内部反转场景上产生漏判或误入 `reverseThird`；B4 是同时满足单枢作用域不变式（`sameScope_prevStop_is_singleton`）、完整保留再离窗（`b1_internal_implies_b4_internal`）并正确激活入枢窗（且紧邻无连接段时不越界）的唯一幸存候选。

- **改为主干 `prev.stop` 后对现有全部主干定理与见证的影响清单（全量扫描 `origin/main` @ `6657f4e17aa4f9849019fa9c1c6524e2a06dc0f4`）**：
  1. **定义本体（1 处必改）**：`Chan/Defs/Dynamics/Divergence.lean:356-383` 的 `DivGeometry.confirmedCase?`（由 `let z ← zs.getLast?` 改为匹配 `let z :: prev :: _ := zs.reverse | none`，并将 `:375` 的 `ConsolDiv rule analyse depth z.start ...` 改为 `ConsolDiv rule analyse depth prev.stop ...`）。因 `guard (trendSide side zs)` 已保证 `zs.length ≥ 2`，改写不收窄定义域。
  2. **直接派生定义（0 处签名变化，行为同步更新）**：`Chan/Defs/Dynamics/Divergence.lean:390-392` 的 `trendEndClassify` 直接封装 `confirmedCase?`，签名与函数体不需改动。
  3. **主干证明与见证（`Chan/Proofs/`、`ChanTest/`、`ChanExplore/`、`ChanDyn/`）**：全量 `grep` 核实，现有主干中**零条定理、零条见证**引用 `confirmedCase?`、`trendEndClassify` 或 `TrendEndCase`（`ChanTest/DynamicsCrossingWitnesses.lean` 仅直接调用 `ConsolDivEntry` 与 `DivOnline`，不经过 `confirmedCase?`）。因此主干现有证明与见证的陈述与证明**均不受破坏（影响数 = 0）**。
  4. **声明锁与台账（2 处需同步）**：`formal_math/statement-lock.json` 中 `DivGeometry.confirmedCase?` 对应哈希需在落地票中按冻结/解冻规程更新；`formal_math/formalization.yaml`（约 `:1252`）对 `confirmedCase?` 第二支说明可补充标注「以 `prev.stop` 为单枢作用域起点，同时启用入枢窗与再离窗」。
  5. **历史独审档案参考（非主干代码）**：`fm-pre-close-2322-audit/Internal.lean` 的再离窗正例 `internal_reachable` 由 `b1_internal_implies_b4_internal` 保证在改后仍然成立；`CloseoutWitnesses.lean` 的 `thm_second_branch_entry_always_none` 是针对旧参数 `z.start` 的历史性质，不再适用于 `prev.stop`。

---

## 三、第 3 处：区间套的右端点

### 3.1 候选定义与核心塌缩定理

Lean 文件：`Part3NestedRightEnd.lean`（sha256: `59e2c4eac83aef5311c12a1e3d78a9e1d7de33271845a71778443588e38becc6`，编译退出码 `0`，日志见 `logs/part3.log`）。

将主干 `Chan/Defs/Dynamics/Divergence.lean:436, 444` 的 `NestedDivChain` 与 `StrictNestedDivChain` 附加显式右端点策略 `RightEndPolicy`，构成四项定义：

| 代号 | 构造子 | 附加右端点约束 | 与主干关系 |
|---|---|---|---|
| N1 | `unconstrained` | 无附加约束（`true`） | `nestedDivChainWith_unconstrained_eq` 与 `strictNestedDivChainWith_unconstrained_eq` 证与主干全称相等 |
| N2 | `lastAtNow` | 末项右端点等于当下：`chain.getLast?.any (fun (_, s) => s.last + 1 == h.length)` | 附加约束版 |
| N3a | `allAtNow` | 每一项右端点等于当下：`chain.all (fun (_, s) => s.last + 1 == h.length)` | 派生谓词 `PinnedNestedDivChain` / `StrictPinnedNestedDivChain` |
| N3b | `pairwiseAligned` | 相邻两项右端点对齐：`(chain.zip chain.tail).all (fun ((_, u), (_, v)) => u.last == v.last)` | 附加约束版 |

**核心数学塌缩定理（N2、N3a、N3b 全称等价）**：
- 引理 `divSegment_last_eq_now` 证明：因为主干 `trendWindow?`（`:128`）与 `consolWindowPair`（`:160`）均以 `h.length - 1` 构造后段 `c`，所以只要顶层 `DivSegment` 为真，必有 `0 < h.length ∧ s₀.last + 1 = h.length`。
- 又因相邻两项满足 `SpanWithin v u`（故 `v.last ≤ u.last`），沿链右端点单调不增：`h.length - 1 = s₀.last ≥ s₁.last ≥ ... ≥ s_last.last`。
- 由此证得两条全称三等价定理 `nested_n2_n3a_n3b_equiv`（普通档）与 `strict_nested_n2_n3a_n3b_equiv`（严格档）：**在 `NestedDivChain` 与 `StrictNestedDivChain` 之上，N2（下层末点等于当下）、N3a（逐层右端点等于当下）与 N3b（逐层相邻右端点对齐）三者两两逐点全称相等！** 三个带右端点约束的候选实际塌缩为同一个数学规格（下文统称 N2/N3，对应派生谓词 `PinnedNestedDivChain` 与 `StrictPinnedNestedDivChain`）。真正不等价的只有两档：N1（不要求）与 N2/N3（右端点钉死于当下）。

### 3.2 正文判例与规定对照

检索范围：全部 109 课正文，关键词 `区间套|背驰段|转折点|精确定位|精确地定位|最后一笔|季.*月.*周`，共 61 条命中，精读 `027, 029, 032, 037, 053, 056, 061, 086, 102` 课。

| 课行号与层级 | 逐字原文（已核界前且无注） | 数字化与内核对照 | N1 | N2/N3 |
|---|---|---|---|---|
| `[027:38]` 正文（界 `:78`） | 「以万科为例子，季度图上的第三段，在月线上，可以找到针对月线最后中枢的背驰段，而这背驰段，一定在季度线的背驰段里，而且区间比之小，把这个过程从月线延伸到周线、日线、30分钟、5分钟、1分钟，甚至是每笔成交，这区间不断缩小，在理论上，甚至可以达到这样一种情况，就是明确指出，就这一笔是万科历史底部的最后一笔成交」 | 区间不断缩小并共同包含同一历史底部转折点；在当下转折点处，各层右端点皆延至当下 | 放行不含当下点的早结束下层 | 保证当下点落在每一层跨度内（`pinned_contains_now`） |
| `[027:44]`、`[027:46]` 正文（界 `:78`） | 「定理：某大级别的转折点，可以通过不同级别背驰段的逐级收缩范围而确定。」「换言之，某大级别的转折点，先找到其背驰段，然后在次级别图里，找出相应背驰段在次级别里的背驰段，将该过程反复进行下去，直到最低级别，相应的转折点就在该级别背驰段确定的范围内。」 | 定位转折点要求目标转折点位于最底层背驰段范围内；在线读法下该转折点即当下 `h.length - 1` | 不保证当下点落在下层跨度内（反例 `wit_n1_true_n23_false_early_end`） | 保证当下点落在每一层跨度内 |
| `[061:32]`、`[061:34]` 正文（界 `:56`） | 「因此，65开始的走势是第一重背驰段，69开始的是第二重背驰段，也就是65开始背驰段的背驰段，而71开始的是第三重背驰段，也就是65开始背驰段的背驰段的背驰段」「由此可见，72点这个背驰点的精确定位，是由65开始背驰段的背驰段的背驰段的背驰段构成的，这就构成一个区间套的精确定位，这一切，都可以当下地进行。」 | `case_061_32_pinned_chain_all_true`：`[(1,[4,6]),(0,[5,6])]` 右端点齐平于当下 6、左端点严格右移 `4 < 5`；定理 `strictPinned_left_strictly_increases` 证严格当下套恰对应左端严格右移、右端齐平 | `true`（普通与严格均真） | `true`（普通与严格均真） |
| `[086:42]` 正文（界 `:96`） | 「最精确的机会，一定是符合区间套的，而并不是任何的小级别买点，都必然在大级别买点对应的区间套中。」 | 说明在线精确定位转折点需当下区间套；未否定事后或内部极值（结合 `[053:18]`、`[070:48]` 块极值可不在末端）中下层背驰段先于顶层段尾结束的几何嵌套 | 兼容事后内部嵌套 | 专司当下在线定位 |

### 3.3 一致域、分歧见证与结构性质

- **蕴含与一致域**：
  - `pinned_implies_unconstrained`：N2/N3 无条件蕴含 N1。
  - `n1_eq_pinned_of_singleton`：单层链 `[(k, s)]` 上，N1 与 N2/N3 全称相等。
  - 当链末项右端点满足 `s_last.last + 1 = h.length` 时，N1 与 N2/N3 一致。
- **分歧见证**：`wit_n1_true_n23_false_early_end`（`hNest = [0,10,6,9,7,10,11]`，当下索引 6，`chainEarlyEnd = [(1,[4,6]),(0,[4,5])]`）：N1 在普通与严格两档均为 `true`，但下层跨度 `[4,5]` 不含当下点 6；N2、N3a、N3b 全部为 `false`。
- **结构性质对照**：

| 性质 | N1 (`NestedDivChain`) | N2/N3 (`PinnedNestedDivChain`) |
|---|---|---|
| 删去任意非首项封闭性 | 成立（保留首项且相邻满足 `j < k ∧ SpanWithin`） | 成立（`pinned_subchain_of_all_mem`，全链右端点均等于当下，删非首项仍全部等于当下） |
| 当下点 `h.length - 1` 落在每层跨度内 | 不成立（反例 `wit_n1_true_n23_false_early_end`） | 无条件成立（`pinned_contains_now`） |
| 严格档下左端点严格收缩（对应 `[061:32]`） | 不必然（可仅右端点收缩而左端点不动，如 `[4,6] -> [4,5]`） | 必然成立（`strictPinned_left_strictly_increases`：`u.first < v.first ∧ u.last = v.last`） |
| 镜像等变与前缀因果 | 与价格正负无关且不读 `h` 之后样本 | 同左（`s.last + 1 == h.length` 仅依赖历史长度与坐标） |

### 3.4 拆成派生谓词 vs 修改现有两个的权衡与结论

- **拆成派生谓词（保留现有 `NestedDivChain` / `StrictNestedDivChain` 作 N1，新增 `PinnedNestedDivChain` / `StrictPinnedNestedDivChain` 作 N2/N3）的理由**：
  1. 几何嵌套（跨度逐级包含且可观测，适用于事后复盘及内部极值不在末端时的历史区间套）与「当下右端点钉死」（在线精确定位当下转折点）在数学上完全正交，且由 `nested_n2_n3a_n3b_equiv` 证实只需在现有谓词上合取单条右端点检验即统一覆盖 N2、N3a、N3b 三种写法。
  2. 不破坏 `#2322` U-4 已落盘的声明锁，与裁定 `RULINGS.md:209`「写定位命题时显式带上这条前提，或在冻结前加一条派生谓词」一致。
- **反对拆成派生谓词（主张直接修改现有两个）的理由**：
  1. 现有 `NestedDivChain` 的顶层 `DivSegment` 已强制在线当下语义（`divSegment_last_eq_now` 证顶层右端点必为 `h.length - 1`），它本就不是事后任意历史跨度的区间套；在顶层钉死当下而允许下层提前结束，容易导致下游定理误用 `NestedDivChain` 却推不出当下点落在下层跨度内。
  2. 多一套派生名字会增加调用方记错谓词的风险。

- **结论类别：并列保留（保留现有 N1 作为纯可观测跨度嵌套，并列新增派生谓词 `PinnedNestedDivChain` / `StrictPinnedNestedDivChain` 作为当下在线定位口径；同时 N2、N3a、N3b 三者经内核证为全称等价，合一为同一派生谓词）**。
  - 适用场合：在线定位当下转折点（`[027:44]`、`[061:32]-[061:34]`）必须使用 `PinnedNestedDivChain` / `StrictPinnedNestedDivChain`；事后对非末端极值或已完成子跨度做层间结构嵌套记录时使用 `NestedDivChain` / `StrictNestedDivChain`。
  - 个人倾向（非结论）：在冻结窗口内倾向保留现有两个谓词不动并新增派生谓词 `PinnedNestedDivChain` / `StrictPinnedNestedDivChain`（同时在 `NestedDivChain` 文档串显式标注「不约束下层右端点等于当下，在线定位请用派生谓词」），既避免无谓解冻又消除误用陷阱。

---

## 四、第 4 处：有界终结的跨层界

### 4.1 候选定义与主干对照

Lean 文件：`Part4BoundedTerm.lean`（sha256: `476d24f0806ea1ef3bdcec972281ada0303af2942298178c47152603064082c2`，编译退出码 `0`，日志见 `logs/part4.log`）。

将主干 `Chan/Defs/Limits/Liveness.lean:65` 的 `BoundedTerminationSpec` 中 `bound` 与层深 `depth` 的量化方式抽出为三种规格：

| 代号 | 名称 | 形式规格 | 与主干关系 |
|---|---|---|---|
| T1 | `BoundedTerminationUniform` | 跨层常数界：`bound : Nat` 置于 `∀ depth` 之外，所有层共用同一常数 | `t1_eq_main`（`rfl`）与主干 `BoundedTerminationSpec` 逐定义相等 |
| T2 | `BoundedTerminationPerLayer` | 按层给界：将 `bound` 换为 `boundFn : Nat → Nat`，第 `depth` 层取 `boundFn depth` | 参数化替换版 |
| T3 | `BoundedTerminationAtDepth` | 只对指定层陈述：将 `depth : Nat` 提为规格外层参数，界为 `bound : Nat` | 与主干 `LivenessHyp` 同形 |

### 4.2 独审分离复核、原文对照与一致域

1. **独审分离复核与几何倍率升级**：
   - 已在基线 `6657f4e17aa4f9849019fa9c1c6524e2a06dc0f4` 重编独审 `Regression.lean`（退出码 0），`stageClock`（`B(k) = k + 1`）上的 `per_layer` 与 `no_uniform` 成立。
   - 进一步构造贴合缠论三级递归的几何分层模型 `geometricClock`（第 `k` 层需 `3^k` 步成段，对应高一级一段至少含三段低一级段）。`wit_geometric_t2_true_t1_false` 证明：T2（取 `fun k => 3 ^ k`）与逐层 T3 均成立，而对任意常数 `B : Nat`，T1 均不成立（取 `k = B`、`n = 0`，因 `B < 3 ^ B` 矛盾）。
2. **正文规定对照**（检索全部 109 课正文，关键词 `走势必完美|必然完成|九段|升级|扩展|有限|级别.*完成|永远|一字涨停|延异性`，共 177 条命中，精读 `017, 018, 025, 028, 030, 057, 101` 课）：
   - `[017:60]`（正文，界 `:98`，无注）：「因为上涨和盘整必然要在图形上完成，而上涨和盘整在图形上的要求，是必须包含三个以上的次级别运动」。高一级完成须累积至少三段次级别运动，时间尺度随级别严格递增。
   - `[028:18]`（正文，界 `:34`，无注）：「年线图就是最长线的图了，因为任何一个人大概也就能经历70、80根的年K线，一个年线的第一类买点加一个年线的第一类卖点，基本就没了。」明确体现跨级别的完成时间不存在统一常数界，与 T1 冲突。
   - `[057:42]`（正文，界 `:48`，无注）：「显然，这10个线段，已经组成了一个更高级别的5分钟中枢，结合方式如下：（12+23+34）+（45+56+67）+（78+89+910）」。九段次级别结构才升格为高一级中枢，说明不同层深完成步数按级别递推倍增。
   - `[025:20]`（正文，界 `:54`，无注，「股票不断一字涨停」）与 `[030:24]`（正文，界 `:40`，无注，「交易具有延异性」）：确认完成以活性前提为条件，非无条件定律。
   - 原文没有在「按层给界（T2）」与「指定层陈述（T3）」两种数学写法之间作区分。
3. **三候选的逻辑关系、一致域与分离见证**：
   - `t1_implies_t2`：T1 蕴含 T2（常函数特例）。
   - `t2_iff_forall_t3`：**T2 全称等价于对每一层 `depth` 同时成立 `T3 depth (boundFn depth)`**。
   - `t1_iff_forall_t3_const`：T1 全称等价于对每一层同时成立同一常数界 `bound` 的 T3。
   - `t1_t2_t3_equiv_on_single_depth`（单层一致域）：若 `pending` 仅在单一层深 `d₀` 上可成立，则 T1、T2（`boundFn d₀ = bound`）与 T3（`d₀`, `bound`）三者全称等价。
   - `t2_implies_t1_of_bounded_depth`（有限层上界一致域）：若 `pending` 仅对有限范围 `depth ≤ K` 成立，则 T2 蕴含 T1（取 `maxUpTo boundFn K`）。
   - 分离见证 1（T2/T3 vs T1）：`wit_geometric_t2_true_t1_false`（几何 `3^k` 步数增长，T2 与逐层 T3 为真，任意常数 `B` 的 T1 为假）。
   - 分离见证 2（T3 vs T2）：`wit_single_layer_liveness_t3_true_t2_false`（读取器 `layer0OnlyReader` 在层 0 满足 `LivenessHyp` 界 2，而层 `≥ 1` 永不成段）：T3 在层 0 以界 2 成立，但对任意 `boundFn : Nat → Nat`，T2 均不成立。

### 4.3 专门回答：「指定层有界活性 + 九段升级封顶 ⇒ 有界终结」在各规格下的陈述、证明与卡点

1. **各规格下的可陈述性与可证性对照**：

| 规格 | 命题陈述方式 | 能否证明 | 内核证明或反例/卡点 |
|---|---|---|---|
| T1（跨层常数界） | 无法用跨层常数界覆盖多层；仅当 `pending` 强行限定在单层 `d₀` 时等价于 T3 | 多层不可证（被证否）；单层归结于 T3 | 反例 `wit_geometric_t2_true_t1_false`；单层退化定理 `t1_t2_t3_equiv_on_single_depth` |
| T2（按层给界） | 仅凭「指定单层 `d₀` 的有界活性」**不能**推出 T2；须将前提升级为**逐层活性族** `∀ d, LivenessHyp ... d (L d) x ∧ StepsMonotone ... d x` 及逐层封顶桥接 `∀ d, CarryCapBridge ... d (K d)` | 仅单层活性时**不可证（有反例）**；升级为逐层活性族后**可证**，界为 `fun d => K d * (L d + 1)` | 反例 `wit_single_layer_liveness_t3_true_t2_false`；肯定定理 `t2_of_all_layer_liveness_and_cap_bridge` |
| T3（指定层陈述） | 前提恰好与主干 `LivenessHyp rule readStage d₀ L x` 同形，加上前缀单调保段 `StepsMonotone` 与 `K` 段封顶桥接 `CarryCapBridge`（九段封顶 `K = 9`，含进入段 `K = 10`） | **可证**，显式步数界为 `K * (L + 1)` | 核心引理 `liveness_accumulates_K_disjoint_steps` 与主定理 `t3_of_liveness_and_cap_bridge` |

2. **形式化证明中暴露出的两条真实结构卡点（缺之不可直接推出）**：
   - **卡点 A（`StageReader` 缺少前缀单调保段约束）**：`StageReader` 类型定义只约束单次返回的 `d.rule` 与 `d.depth`，未保证 `t₁ ≤ t₂` 时先前已完成段仍保留在 `readStage d₀ (prefixOf x t₂)` 中。加上显式前提 `StepsMonotone` 后，`liveness_accumulates_K_disjoint_steps` 即可在 `K * (L + 1)` 步内严格累出 `K` 个两两不交新段。
   - **卡点 B（`CarryNineParams.searchLead = true` 且允许段间跳空时，`LivenessHyp` 不保证三段成核）**：`CarryNine.lean` 默认开启前导搜索 `firstSeedFrom`，九段封顶从成核起点 `seed` 算起（`seed + 9`）。内核反例 `wit_gap_ladder_never_seeds` 构造出无限跳空阶梯段列（持续交替升降，满足双向成段活性），对任意长度 `N` 与任意位置 `i` 均有 `Center.CanSeedCenter = false`，故 `firstSeedFrom = none`，九段封顶永不触发。反之，正面几何定理 `joined_alt_four_must_seed` 证明：**在无跳空共端交替折线段前提下，任意连续 4 段中前 3 段或后 3 段必有一组成核**，即前导搜索偏移至多为 1，此时「指定层活性 + 无跳空共端 + 九段封顶」即在有限段数（至多 `1 + 9 = 10` 段，对应步数 `10 * (L + 1)`）内必然触顶。

### 4.4 结论归类

- **结论类别：并列保留 T3（`BoundedTerminationAtDepth`）与 T2（`BoundedTerminationPerLayer`）；淘汰 T1（跨层常数界）作为多层主规格**。
- **适用场合与一致域**：
  - T3 与主干 `LivenessHyp`（按指定层 `depth` 与 `bound` 陈述）及 `DynamicsInputs` 直接对齐，是陈述「指定层有界活性 + 九段封顶 ⇒ 有界终结」的精确规格。
  - T2 由 `t2_iff_forall_t3` 等价于逐层 T3 族，适用于全塔同时具备逐层活性族时的统一接口。
  - 仅在 `pending` 限制于单一层深或有限层深上界时，T1 落入与 T2/T3 的一致域。
  - 个人倾向（非结论）：主干 `Chan/Defs/Limits/Liveness.lean` 优先采用 **T3（指定层 `depth` 参数）** 作基础规格，并以 `∀ depth, BoundedTerminationAtDepth ... depth (boundFn depth) ...`（即 T2）作按层汇总派生；理由是与现行 `LivenessHyp`、`DynamicsInputs` 保持同构，避免单层前提与全层结论的类型错配。

---

## 五、第 5 处：小转大的接线（K-7）

### 5.1 候选定义与主干对照

Lean 文件：`Part5SmallToBig.lean`（sha256: `ee40017ea68b59def3983cce07a4364a538a7673315cc4cd2bd4becc4a215ba6`，编译退出码 `0`，日志见 `logs/part5.log`）。

将主干 `Chan/Defs/Signal/Points.lean:63` 的 `firstPoint` 按小转大接线方式参数化为 `firstPointWith`（参数 `SmallToBigWire`）：

| 代号 | 构造子 | 形式定义 | 与主干关系 |
|---|---|---|---|
| S1 | `unwired` | `firstPoint d judge side cut`（只走注入的力度判定 `judge`，不接小转大） | `firstPointWith_unwired_eq`（`rfl`）与主干 `Points.firstPoint` 逐定义相等 |
| S2a | `wireSmallDiv` | `firstPoint d judge side cut \|\| SmallDivTriggersBigTurn rule analyse small big since turn h tail side.flip spec mode` | 接 `SmallDivTriggersBigTurn` 变体 |
| S2b | `wireTurnNoSameDiv` | `firstPoint d judge side cut \|\| TurnWithoutSameLevelDiv rule analyse big since h tail side.flip spec mode` | 接 `TurnWithoutSameLevelDiv` 变体 |

### 5.2 正文判例与规定对照

检索范围：全部 109 课正文，关键词 `小级别转大级别|小转大|第一类买|第一类卖|小级别.*背驰.*大级别|必要条件|不是背驰|没有背驰|无背驰`，共 91 条命中，精读 `017, 027, 043, 044, 053, 056, 072, 101` 课。

| 课行号与层级 | 逐字原文（已核界前且无注，已避开 `[043:48]` 行内注） | 对接线的约束 | S1（不接） | S2a / S2b（接） |
|---|---|---|---|---|
| `[053:28]` 正文（界 `:36`，无注） | 「第一类买卖点，就是该级别的背驰点，这足以应付最大多数的情况，但有一种情况是不可以的，就是前面反复强调的小级别转大级别的情况。为什么？因为当小级别背驰时，并未触及该级别的第一类买卖点，所以就无须操作。对这种情况，就需要第二类买卖点来补充。……但在小级别转大级别的情况下，第二类买卖点就是最佳的，因为在这种情况下，没有该级别的第一类买卖点。」 | 直接判定：小转大时**没有该级别的第一类买卖点**，操作上由该级别第二类买卖点补充 | 符合（`false`） | 直接冲突（判 `true`，淘汰） |
| `[101:20]` 正文（界 `:68`，无注） | 「第一类买卖点就是背驰点，第三类买卖点就是中枢破坏点，这都是很清楚的。」 | 一类买卖点等价于该级别背驰点 | 符合 | 冲突（无本级背驰仍判一类点，淘汰） |
| `[027:66]` 正文（界 `:78`，无注） | 「第一类买点肯定是趋势背驰构成的」 | 同上 | 符合 | 冲突（淘汰） |
| `[044:24]`、`[044:26]`、`[044:30]` 正文（界 `:66`，无注） | 「小级别顶背驰引发大级别向下的必要条件是该级别走势的最后一个次级别中枢出现第三类卖点；」「小级别底背驰引发大级别向上的必要条件提是该级别走势的最后一个次级别中枢出现第三类买点。」「注意，关于这种情况，只有必要条件，而没有充分条件，也就是说不能有一个充分的判断使得一旦出现某种情况，就必然导致大级别的转折。」 | 小转大没有当下充分条件，只能事后观测转折确认，不能作为当下切点一类买卖点的成立通道 | 符合 | 冲突（强依赖未来 `tail` 事后确认，破坏因果性，淘汰） |
| `[017:70]`、`[017:72]` 正文（界 `:98`，无注） | 「“缠中说禅趋势转折定律”：任何级别的上涨转折都是由某级别的第一类卖点构成的；任何的下跌转折都是由某级别的第一类买点构成的。」「注意，这某级别不一定是次级别……所以这里只说是某级别。」 | 大级别转折由「某级别（可为小级别）」一类点构成，不要求是本级别一类点，与 `[053:28]` 自洽 | 符合 | 把小级别一类点强行抬成大级别一类点，混淆级别 |
| `[043:48]` 正文（界 `:52`，已避开行内注） | 「如果一定要按30分钟级别来进行同级别分解，那么该分解点就是那1分钟的背驰点，a+A+b+B+c+C=（a+A+b+B+c）+C。」 | 区分「同级别分解点」与「该级别第一类买卖点」：事后可在小级别背驰处做分解切分（由 `SmallDivTriggersBigTurn` 的 `turn` 表达），但不改变 `[053:28]` 无该级别一类点的规定 | 符合 | 混淆分解点与本级一类买卖点 |

二级旁证对照：`#2479` 结论已记录旧教义正本 `.chanlun/definitions/beichi.md` 裁定小转大不是独立概念，且 `#2479` 证实 `SmallDivTriggersBigTurn` 与 `trendEndClassify` 的 `.reverseThird` 在抽象分析器上相交且互不蕴含。

### 5.3 一致域、分歧见证与结构性质

1. **全称蕴含与纯当下退化**：
   - `s1_implies_s2a` 与 `s1_implies_s2b`：S1 无条件蕴含 S2a 与 S2b。
   - `smallDivTriggersBigTurn_empty_tail_false`（纯当下退化定理）：当未来后缀 `tail = []` 时，`SmallDivTriggersBigTurn` 恒为 `false`。推论 `s1_eq_s2a_on_empty_tail`：**在纯当下（`tail = []`，不偷看未来）上，S2a 与 S1 全称相等**，S2a 只有在偷看非空未来 `tail` 时才能产生与 S1 不同的输出。
   - `s1_eq_s2_when_no_smallToBig`：当小转大谓词为假（或本级 `firstPoint` 已为真）时，S1、S2a、S2b 一致。
2. **结构性质对照（前缀因果性）**：
   - **S1（不接）满足严格前缀因果性**：定理 `s1_with_divJudge_causal` 证明配合主干 `divJudge` 时，S1 只依赖 `h.take (cSeg.source.last + 1)`，与任意未来后缀 `tail` 完全无关。
   - **S2a 与 S2b 均破坏前缀因果性**：`wit_s1_vs_s2_and_noncausal` 构造完整两层 18 点有理数行情（大级别层 1 为下跌趋势，连接段 `b` 幅度 5、离开段 `c` 幅度 9，本级绝无背驰 `divJudge = false`；小级别层 0 在 `hS` 上盘整底背驰，延拓 `tailS = [10, 8, 12, 9, 11]` 确认底背驰并给出最后次级中枢向上第三类买点与大级别盘整后继块）。在完全相同的当下分解 `bigDecompNow` 与当下历史 `hS` 上：
     - `tail = []` 时：S1=`false`，S2a=`false`，S2b=`false`。
     - `tail = tailS` 时：S1=`false`，S2a=`true`，S2b=`true`。
     同一当下切点因未来 `tail` 不同而翻真翻假，直接证否 S2a 与 S2b 的前缀因果性，同时构成 S1 与 S2a/S2b 的完整内核分歧见证。

### 5.4 结论归类与架构连带注记

- **结论类别：唯一幸存（S1：不接；`Points.firstPoint` 保持只走注入的本级力度判定 `judge`，不接入 `SmallDivTriggersBigTurn` 或 `TurnWithoutSameLevelDiv`）**。
- **依据**：
  1. 原文硬证据 `[053:28]`、`[101:20]`、`[027:66]` 逐字明确：小级别转大级别时没有该级别的第一类买卖点，第一类买卖点就是该级别的背驰点。
  2. 数学与因果性依据：`[044:30]` 指出小转大无充分条件；内核证明 `smallDivTriggersBigTurn_empty_tail_false` 与 `wit_s1_vs_s2_and_noncausal` 证实 S2a/S2b 强依赖未来延拓 `tail`，接入 `firstPoint` 会破坏一类点的前缀因果性（且连锁破坏依赖 `firstPoint` 的 `secondStrength?`）。
  3. 架构连带注记（非改动建议，仅作事实登记）：主干 `Points.lean:130` 的 `secondStrength?` 当前以 `!(firstPoint d judge side (cut - 2))` 为前置门，因此在小转大无本级一类点时，`secondStrength?` 也会返回 `none`。依据 `[053:28]`（「但在小级别转大级别的情况下，第二类买卖点就是最佳的，因为在这种情况下，没有该级别的第一类买卖点」）与 `[072:42]`（纯形态学第二类买卖点），未来若要形式化覆盖小转大后的本级第二类买卖点，应在二类点侧另立形态入口或转折切点入口，而不应污染 `firstPoint`。

---

## 六、五处之间的依赖关系

1. **第 1 处（创新极值参照集）影响第 2 处（内部反转支入枢窗）**：第 2 处改用 B4（`prev.stop`）激活入枢窗后，入枢窗前段 `a = xs[z.start - 1]` 紧邻末枢 `z`，而 `z` 内部先前震荡可能超过 `a`；因此第 1 处取 C1 还是 C2/C3/C4 会直接影响第 2 处入枢窗在「末枢内部有高于入枢段的震荡」上的真值。此外，在盘整再离窗中 `cov.first < w.earlier.first`，使第 1 处的 C2 与 C3 互不蕴含（`wit_sep_c2_true_c3_false`）。
2. **第 1 处（创新极值参照集）影响第 3 处（区间套右端点）的顶层准入集，但不影响其等价定理**：`NestedDivChain` 与 `PinnedNestedDivChain` 的顶层 `DivSegment` 依赖 `MakesNewExtreme`，第 1 处收紧参照集会单调收紧合法区间套集合；但第 3 处的三等价定理 `nested_n2_n3a_n3b_equiv` 只依赖 `trendWindow?` 与 `consolWindowPair` 对后段 `c` 右端点的构造（`h.length - 1`），与第 1 处选哪一档无关。
3. **第 1 处（创新极值参照集）影响第 5 处涉及的 `divJudge` 与 `TurnWithoutSameLevelDiv`，但不改变第 5 处结论**：第 1 处从 C1 收紧为 C2/C3/C4 会使 `divJudge` 更严、`TurnWithoutSameLevelDiv` 的 `!divergent` 更宽，但第 5 处不接线（S1 唯一幸存）由 `[053:28]` 与前缀因果性独立决定，不受第 1 处影响。
4. **第 2 处（内部反转支入枢窗）与第 5 处（小转大接线）的关系**：第 2 处由 B1 改为 B4 后，原先因入枢窗失灵落入 `.reverseThird` 的部分趋势终结会被 `.internalReversal` 捕获（`wit_b4_internal_vs_b1235_reverseThird`），缩小了 `trendEndClassify` 的 `.reverseThird` 外延；`Points.firstPoint` 不依赖 `confirmedCase?`，故不反向影响第 5 处。
5. **第 4 处（有界终结跨层界）与其他四处无直接定义耦合**：第 4 处位于 `Chan/Defs/Limits/Liveness.lean` 与 `Chan/Hypotheses/Dynamics.lean`，与 `Divergence.lean`、`Points.lean` 无互相调用，仅在顶层理论证明链上经 `CarryNine` 与 `StageReader` 接口对接。

---

## 七、定理与见证总清单

所有 Lean 文件统一使用以下命令独立编译（零写入只读缓存，零 `sorry`，零 `native_decide`，零自定义公理）：

`LEAN_PATH="<baseline_build_olean>:<readonly_mathlib_8_pkg_oleans>" lean -DautoImplicit=false -DrelaxedAutoImplicit=false <file.lean>`

全部 5 份 Lean 文件均以退出码 `0` 编译通过，全部公开定理与见证的 `#print axioms` 仅含标准 Lean/Mathlib 公理子集（`propext`、`Quot.sound`，及必要时的 `Classical.choice`），完整编译与公理日志见 `logs/part1.log` 至 `logs/part5.log`。

| 文件 | sha256 | 退出码 | 定理 / 见证名 | 陈述一句话 | 公理 |
|---|---|---|---|---|---|
| `Part1ExtremeRef.lean` | `dd967998686a7a985276b0b0c0692dc7954c6c6ba594d2813f7697600227aca9` | 0 | `makesNewExtremeWith_earlierOnly_eq` | C1 与主干 `MakesNewExtreme` 逐定义相等（`rfl`） | `propext, Classical.choice, Quot.sound` |
| `Part1ExtremeRef.lean` | 同上 | 0 | `passesWith_earlierOnly_eq` | C1 下参数化 `passesWith` 与主干 `passes` 逐定义相等（`rfl`） | 同上 |
| `Part1ExtremeRef.lean` | 同上 | 0 | `makesNewExtreme_mono_ref` | 参照跨度增大时创新极值单调收紧 | 同上 |
| `Part1ExtremeRef.lean` | 同上 | 0 | `c3_imp_c1` / `c2_imp_c1` / `c4_imp_c2` | C3 蕴含 C1、C2 蕴含 C1、C4 蕴含 C2（均无条件） | 同上 |
| `Part1ExtremeRef.lean` | 同上 | 0 | `c2_imp_c3_of_cover_within` / `c4_imp_c3_of_cover_within` | 覆盖落在对应跨度内时 C2、C4 蕴含 C3 | 同上 |
| `Part1ExtremeRef.lean` | 同上 | 0 | `c1_eq_c3_of_no_anchor` / `c2_eq_c4_of_trendStart_ge` / `c2_eq_c3_of_cover_fills` / `all_four_agree_of_earlier_dominates` | 四候选两两及共同一致域定理 | 同上 |
| `Part1ExtremeRef.lean` | 同上 | 0 | `c2_boundary_irrelevant_of_progresses` | 后段推进时参照闭跨度含或不含交界点 `w.later.first` 等价 | 同上 |
| `Part1ExtremeRef.lean` | 同上 | 0 | `makesNewExtremeWith_mirror` / `makesNewExtremeWith_causal` / `makesNewExtremeWith_append_stable` | 镜像等变（全 4 档）、前缀因果与右延拓稳定（C1/C2/C4 无条件，C3 需 `cov.last ≤ w.later.last`） | 同上 |
| `Part1ExtremeRef.lean` | 同上 | 0 | `wit_c3_noncausal_future_cover` | 抽象 `cov.last > w.later.last` 时 C3 破坏前缀因果的反例 | 同上 |
| `Part1ExtremeRef.lean` | 同上 | 0 | `wit_sep_c1_vs_c2_c3_c4` / `wit_sep_c2_true_c3_false` / `wit_sep_c3_true_c2_false` / `wit_sep_c123_true_c4_false` | 覆盖 4 候选全部 6 对的两两分歧见证（含 C2 与 C3 互不蕴含） | 同上 |
| `Part1ExtremeRef.lean` | 同上 | 0 | `case_027_32_vanke_all_true` / `case_061_28_at69_all_false_at70_all_true` | 第 27 课与第 61 课正文判例数字化内核求值 | 同上 |
| `Part1ExtremeRef.lean` | 同上 | 0 | `makesNewExtreme_implies_window_exit_of_seed_within` / `c3_implies_window_exit` / `c2_implies_window_exit` / `c1_implies_window_exit_of_earlier_reaches_edge` / `window_exit_implies_firstExit_of_extreme_at_end` | 创新极值推出窗口极值出核与收束端价出核 `firstExit` 的精确充分条件定理 | 同上 |
| `Part1ExtremeRef.lean` | 同上 | 0 | `wit_c1_not_implies_window_exit_even_polyline` | 连续折线上 C1 仍不蕴含窗口极值出核反例（证否裁定 `:415` 猜测） | 同上 |
| `Part1ExtremeRef.lean` | 同上 | 0 | `wit_all_four_not_implies_firstExit_endpoint` | 四候选全真且窗口极值出核但收束端价 `firstExit` 为假的反例 | 同上 |
| `Part2InternalBranch.lean` | `fdb916f3965d82c3150acc92b0ebe3a70ff40fee651a28388ea6a9cbf185a0aa` | 0 | `confirmedCaseWith_zStart_eq` | B1 与主干 `confirmedCase?` 逐定义相等（`rfl`） | `propext, Classical.choice, Quot.sound` |
| `Part2InternalBranch.lean` | 同上 | 0 | `sameScope_zStart_is_singleton` / `consolWindowPair_zStart_entry_none` / `confirmedCaseWith_zStart_eq_repeatOnly` | 复核独审并证 B1 与 B5（只查再离窗）全称等价 | 同上 |
| `Part2InternalBranch.lean` | 同上 | 0 | `sameScope_prevStop_is_singleton` / `consolWindowPair_departure_eq_of_same_singleton` / `b1_internal_implies_b4_internal` | B4（`prev.stop`）保持单枢作用域并单调保留 B1 全部再离窗内部反转 | 同上 |
| `Part2InternalBranch.lean` | 同上 | 0 | `sameScope_prevStart_length_ge_two` / `consolWindowPair_of_length_ge_two` / `confirmedCaseWith_trendSince_never_internal` / `confirmedCaseWith_prevStart_never_internal` | 全称淘汰定理：B2（`since`）与 B3（`prev.start`）永不返回 `some .internalReversal` | 同上 |
| `Part2InternalBranch.lean` | 同上 | 0 | `b1_eq_b4_when_adjacent_centers` / `b1_eq_b4_when_entry_window_fails` | B1 与 B4 的两类精确一致域定理 | 同上 |
| `Part2InternalBranch.lean` | 同上 | 0 | `wit_b4_entry_internal_b1235_none` / `wit_b4_internal_vs_b1235_reverseThird` / `wit_repeat_b145_internal_b23_none` | 入枢窗内部反转（B4 捕获 vs B1/B2/B3/B5 返回 `none` 或误入 `reverseThird`）及再离窗分离见证 | 同上 |
| `Part3NestedRightEnd.lean` | `59e2c4eac83aef5311c12a1e3d78a9e1d7de33271845a71778443588e38becc6` | 0 | `nestedDivChainWith_unconstrained_eq` / `strictNestedDivChainWith_unconstrained_eq` | N1 与主干 `NestedDivChain` / `StrictNestedDivChain` 全称相等 | `propext, Classical.choice, Quot.sound` |
| `Part3NestedRightEnd.lean` | 同上 | 0 | `divSegment_last_eq_now` | 顶层 `DivSegment` 成立必蕴含 `0 < h.length` 且右端点等于当下 `h.length - 1` | 同上 |
| `Part3NestedRightEnd.lean` | 同上 | 0 | `nested_n2_n3a_n3b_equiv` / `strict_nested_n2_n3a_n3b_equiv` | 全称三等价定理：N2、N3a、N3b 在普通与严格区间套上均全称等价 | 同上 |
| `Part3NestedRightEnd.lean` | 同上 | 0 | `pinned_implies_unconstrained` / `n1_eq_pinned_of_singleton` | 蕴含关系与单层链一致域 | 同上 |
| `Part3NestedRightEnd.lean` | 同上 | 0 | `pinned_contains_now` / `strictPinned_left_strictly_increases` / `pinned_subchain_of_all_mem` | 当下定位包含、严格左端递增与非首项删项封闭定理 | 同上 |
| `Part3NestedRightEnd.lean` | 同上 | 0 | `wit_n1_true_n23_false_early_end` / `case_061_32_pinned_chain_all_true` | 早结束分歧见证与第 61 课当下区间套数字化求值 | 同上 |
| `Part4BoundedTerm.lean` | `476d24f0806ea1ef3bdcec972281ada0303af2942298178c47152603064082c2` | 0 | `t1_eq_main` / `t1_implies_t2` / `t2_iff_forall_t3` / `t1_iff_forall_t3_const` / `t1_t2_t3_equiv_on_single_depth` / `t2_implies_t1_of_bounded_depth` | T1/T2/T3 的全称等价与单层/有限层一致域定理 | `propext, Quot.sound` |
| `Part4BoundedTerm.lean` | 同上 | 0 | `wit_geometric_t2_true_t1_false` | 几何 `3^k` 分层分离见证：T2 与逐层 T3 成立，任意常数界 T1 证否 | `propext, Classical.choice, Quot.sound` |
| `Part4BoundedTerm.lean` | 同上 | 0 | `altPath_live_at_layer0` / `wit_single_layer_liveness_t3_true_t2_false` | 单层活性分离见证：层 0 满足 `LivenessHyp` 与 T3，对任意 `boundFn` 的 T2 证否 | 同上 |
| `Part4BoundedTerm.lean` | 同上 | 0 | `liveness_accumulates_K_disjoint_steps` / `t3_of_liveness_and_cap_bridge` / `t2_of_all_layer_liveness_and_cap_bridge` | 指定层活性加单调保段与 `K` 段封顶桥接推出 T3（显式界 `K * (L + 1)`）及逐层族推出 T2 | 同上 |
| `Part4BoundedTerm.lean` | 同上 | 0 | `wit_gap_ladder_never_seeds` / `joined_alt_four_must_seed` | 跳空阶梯永不成核反例（卡点 B）与无跳空共端交替 4 段必成核定理 | 同上 |
| `Part5SmallToBig.lean` | `ee40017ea68b59def3983cce07a4364a538a7673315cc4cd2bd4becc4a215ba6` | 0 | `firstPointWith_unwired_eq` / `s1_implies_s2a` / `s1_implies_s2b` | S1 与主干 `Points.firstPoint` 逐定义相等（`rfl`）及单调包含 | `propext, Classical.choice, Quot.sound` |
| `Part5SmallToBig.lean` | 同上 | 0 | `smallDivTriggersBigTurn_empty_tail_false` / `s1_eq_s2a_on_empty_tail` / `s1_eq_s2_when_no_smallToBig` | 纯当下 `tail = []` 下 `SmallDivTriggersBigTurn` 恒假，S2a 退化为 S1 | 同上 |
| `Part5SmallToBig.lean` | 同上 | 0 | `s1_with_divJudge_causal` | S1 配 `divJudge` 的严格前缀因果性定理 | 同上 |
| `Part5SmallToBig.lean` | 同上 | 0 | `wit_s1_vs_s2_and_noncausal` | 两层 18 点完整见证：分离 S1 与 S2a/S2b，并证否 S2a/S2b 前缀因果性 | 同上 |

---

## 八、未做完或未核实事项清单

1. **规范塔直连见证（第 2、3、5 处）**：本报告中 `Part2InternalBranch.lean`、`Part3NestedRightEnd.lean`、`Part5SmallToBig.lean` 的分歧见证均在严格满足 `observed`、`chronological`、`boundary` 与 `StageLedger` 全部不变量的 `DivFrame` / `DivAnalysis` 上由 Lean 内核求值完成，但使用人工指定的 `BlockRule` 与帧映射，**未核实**由同一条价格历史经主干三条现行规范塔规则（`carryNineRule`、`noCapRule`、`sameLevelRule`）自动生成的两层规范塔是否精确复现第 5 处与第 2 处的具体数值实例。
2. **多段连接段 `b` 与盘整入枢窗（第 2 处注记）**：当倒数两枢间连接段 `b` 由多于 1 段构成（`prev.stop + 1 < z.start`）时，`consolWindowPair` 的入枢窗取紧邻末枢的单段 `xs[z.start - 1]`，而趋势窗 `trendWindowOfDecomp?` 合并 `prev.stop .. z.start - 1`；是否需要把入枢窗也推广到多段合并属于 `consolWindowPair` 自身设计问题，不在本票范围，**未展开**。
3. **第 4 处从真实 `carryNineRule` 到 `CarryCapBridge` 的端到端连接**：本报告已把 `LivenessHyp + StepsMonotone + CarryCapBridge ⇒ BoundedTerminationAtDepth` 证明完毕，并分别给出跳空无成核反例（`wit_gap_ladder_never_seeds`）与无跳空共端交替 4 段必成核定理（`joined_alt_four_must_seed`），但尚未把主干 `CarryNine.lean` 的 `carryNineRule` 完整规范塔分解器实例化为满足 `StepsMonotone` 与 `CarryCapBridge` 的具体 `StageReader`（属下游 FM-4x 证明工程，**未做完**）。
4. **正文附图的逐像素核对**：第 61 课、第 27 课等正文插图均为外部图片链接，本报告只基于 `docs/chanlun/text/blog/` 文本正文做四步核验，**未核实**外部配图中的非文字标号。
5. **生产引擎 `rust/` 未触碰**：遵照铁律未修改 `rust/`，亦未对比 `rust/` 与这五处候选定义的实现差异（仅限 `formal_math` 数学规格研究）。
