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
