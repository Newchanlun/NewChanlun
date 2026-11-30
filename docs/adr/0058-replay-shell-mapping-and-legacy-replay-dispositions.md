# ADR 0058：#1304 回放外壳映射与旧回放件终态

> #1742 迁移说明：本文对三份历史纪律的引用已退役，原文及当时行号按 `.chanlun/review-results/ARCHIVE-INDEX.md`「三份历史纪律」恢复。现行产品名分见 ADR 0004「现行名分与现役线」；通用交付见 `.sandcastle/docs/graph-engineering.md`「交付与关票」及 `.sandcastle/CODEX-CHILD.md`。历史取证文字保留，不作为要求新报告入 Git 的现役入口。 本次保留 AT-14 的具名 schema、报告路径、绑定 #1304 与全部产品验收义务；更改该专用报告合同需要 #1304/#1418 的消费者迁移依据，本批不据通用归档规则改写它。

> 正本：本文件是 #1550（FU-19）#1304 回放外壳与唯一 launcher `production_session` 之间的 seam、外壳输出合同映射、旧回放件终态表、#1528/#1607 处置与 AT-14 实体报告（`at14-report/1`）载体、路径和判定口径的正本；#2127 的现行正式多臂合同见裁定五，采用 `at14-report/2`。
> 最后裁定：#1550（FU-19，2026-10-31，#1323 Notes N-1 预授权 T 类判定）
> 受影响代码清单：见本文「受影响票与 blocking 边变化」节（`rust/src/bin/production_session.rs:25-26`、`rust/src/bin/x_execution_session.rs:22/:55`、`rust/src/bin/replay_compare.rs:94`、`rust/src/trading/replay_comparator.rs:151`、`rust/src/trading/replay.rs`、`rust/tests/replay_compare_test.rs`、`scripts/replay_compare.sh`、`.github/workflows/ci.yml:516-523`；实施归 #1769、#1381、#1411、#1413、#1418）

**状态**：T 类裁定，文书待 main 合入。本 ADR 只裁映射与终态，不产运行证据（同 ADR 0052:7、ADR 0033:5）。
**行号基线**：草稿行号以起草时 main 为准；本文照搬草稿行号，不重定位。落地基线 main `457902e3c3`。

## 问题

#1550（FU-19）要把 #1304「生产回放验收系统」接进 #1323 的完整生产程序。票面有三项待决：

1. **外壳调用什么**。#1304 票面 :7 写的是「复用生产 runner 路径本身（判定面已统一），新建的只是**历史 feed 适配 + 确定性回放控制 + 对拍 harness**」。但 main 上 `rust/src/bin/replay_compare.rs:94` 实际是 `let engine = Box::new(MinimalEngine);`。#1304 评论 6245981746 已核认它「产生空信号/固定3层零账；ReplayBook只有bar/snapshot计数与层名，比较器仅长度及时间戳，业务字段仍TODO」，所以不能代完整回放。ADR 0039 裁定三已把正式 launcher 定为 `production_session`，main 上 `rust/src/bin/production_session.rs`（502 行，首行自述「#1769（ADR 0039 迁移步骤 1）：唯一生产 launcher 可运行骨架」）和 `x_execution_session.rs` 都已存在。还没定的是 seam：#1304 外壳与这个唯一入口之间怎么接，外壳包括什么、不包括什么。
2. **外壳输出合同**。票面五个词「逐重状态、毛账、订单/成交/持仓、恢复、AsKnown」，各自对应哪个已裁对象。
3. **AT-14 实体报告**。由谁产出、写哪些字段、放在哪里、CI 怎么查、PASS/FAIL 按什么判。

考古标出、本次取证坐实的冲突：

- **#1528 旧正文与 ADR 0039:217 冲突**。#1528 body :19 要「将 `replay_compare` CLI 从 `MinimalEngine` 替换为 `run_theta_v0_pi` 生产链」；ADR 0039:217 已把 `theta_backtest`→`run_theta_v0_pi` 定为「冻结影子：π 批量对照臂，只出组件证据（C10.1）」，并写明「`backtest_bin` 不进 `production_session` feature」。#1528 的头注（body :3）已经自降为「具名组件/影子工具」，但旧正文没改。ADR 0052:292 把这条冲突和 #1607 比较器的去向一起交给本票裁。
- **ADR 0052:336 的验收项还没闭合**。它要求 #1550 评论里 `#1528`、`#1607` 各出现至少 1 次。实测 #1550 现有两条评论（6404224864、6543393815），两者都是 0 次。
- **代码里的 `dry-run` 与正本 evidence_class 三值冲突**。`production_session.rs:26` 的 `PROFILES` 和 `x_execution_session.rs:22` 的 `MODES` 都是四个值，多出一个 `dry-run`。ADR 0038:74、ADR 0056:23-27、CONTEXT.md:374 只认 `{simulation, experiment, production}`，而且 adapter 装配（ADR 0039:280）和时钟 kind（ADR 0056:52）都挂在这三个值上，`dry-run` 没有对应规则。**订正考古**：考古 Q7 拿 #1536 评论 6391077284「dry-run 不算已裁定」当这条冲突的证据。核原文后，这条评论说的是 decision-claimer 的 dry-run 运行态（「仅有旧 dry-run `shadow_p` 的 `/Volumes/AgentStorage/decisions/1536` 改名保留」），与 profile 值 `dry-run` 无关。本 ADR 不用它作依据，冲突只凭代码与正本的直接对照成立。
- **ADR 0052:25 和 :368 登记的图结构风险**。ADR 0052:25 写「如果再加 #1523 blocks #1381，就会出现 TB-07 等 #1523、#1523 又等 TB-07 的环」；:368 要求把「`production_session` 骨架什么时候可供 #1381 使用」作为图结构风险「在 #1550 一并登记」。现在骨架由 #1523 的子票 #1769 交付（ADR 0039:493「B10、B11 的验收票写作『#1523（经子票 #1769）』」；`rust/Cargo.toml:293` 注释「#1769：唯一生产 launcher」），#1769 没有 blocker，但它和 #1381 之间没有边。
- **chong-traceability.md:50 与 main 现状不符**。它写「该基线尚无这两个文件」，但这句话锚定的是文件头 :3 声明的基线 `99df2ed762201236b89f0e81c0276cb3aa847f0a`，相对那个基线是真的。本票不改教义，只在 :65 补指针。

本票只裁映射与终态，不产运行证据（先例：ADR 0052:7、ADR 0033:5）。不涉及资金参数和真实账户，也不裁 #1304 关票和 #1279 去向（这两件归 TB-11 #1369 / FU-20 #1551）。

## 权威依据

**入口与 seam（A）**
- `docs/adr/0039-production-entry-inventory-and-unique-launcher.md:276`：「全仓只有这一个 launcher。`theta_backtest`、`trading_system/live/runner.py`、`newchan` CLI、任何 `*_launcher.py` 都不是 launcher。」
- 同 ADR `:280`：「`evidence_class` 只决定 adapter 装配：`simulation` 装受控撮合，`experiment` 和 `production` 装场所 adapter。三种运行环境只在 adapter 处分叉（ADR 0027:46）。」
- 同 ADR `:296`：「AT-01/02/03/16 以 `production_session` 拉起的独立进程为最高缝（C12.1）。直接调用 `s_structure_session` 等域 bin 只算组件证据。」
- 同 ADR `:217`：`theta_backtest` 行，终态「冻结影子：π 批量对照臂，只出组件证据（C10.1）」，失去写权的机制是「`backtest_bin` 不进 `production_session` feature」。`:220`：「42 个无 required-features 的 bin、`lav_seal_samples`」也是冻结影子，「不在生产二进制集合内」。
- 同 ADR `:493`：B10、B11 由「#1523（经子票 #1769）」验收，运行对象是 #1769 交付的两个二进制。
- `docs/adr/0027-classification-chong-operating-program-ownership.md:46`：「历史回放、paper 与 live 必须共用同一个结构判定域实现和同一个重操作程序实现。不得为任一运行环境保留特有的结构判定、重状态推进或交易决策程序。」
- `.chanlun/definitions/chong-traceability.md:11`：「唯一正式 launcher 是 `production_session`……`run_theta_v0_pi` 不是正式 launcher 的替代链。」`:65` 是本票承接行：「#1304 外壳调用正式 launcher，输出逐重状态与毛账、恢复和 AsKnown 证据，完整 AT-14 报告。」
- `docs/adr/0052-history-input-profile-and-model-order-unspecified.md:285`：「验证入口只有 `production_session`……它以 `evidence_class=simulation` 装配受控撮合 adapter……并装载 `history-input-profile/1`。」`:286`：「#1523 交付之前，这条路径处于『等前置』状态，不用影子工具顶替。」`:291` (d)：「`theta_backtest`/`replay_compare`/`theta_replay` 的产出只标为『组件证据』，不进入 FU-14 判据。」`:292`：「#1528 旧正文……和 #1607 比较器的去向，登记交给 #1550 裁决。」`:300` 是 `scenario_contract.fault_schedule[]`；`:301` 是 `scheduler = "launcher-sched/sequential/1"`。
- #1340 body `:344`（C10.1）：「提供唯一完整会话入口……单独 π batch、ThetaPiStream 或旧 Python 递归结果仅可标注对应组件证据。」`:350`（C10.7）：「#1304 的历史数据/回放外壳接入本入口」。`:363`（C12.1）：「以最高完整会话入口为主测试缝」。`:448`（范围外）：「用局部研究臂 alpha、单组件回放或 UI 图形代替完整程序及真实场所验收。」
- `rust/src/bin/production_session.rs:25` 是 `MANIFEST_REVISION: &str = "production-session-manifest/1"`；`rust/Cargo.toml:293-302` 中两个 bin 都是 `required-features = ["production_session"]`。

**输出合同（A）**
- `docs/adr/0038-dual-run-determinism-recovery-seek-asknown.md:49-54` 定六面：1 S 结构快照；2 各重 B 账（Voice、TStage latch 值与转换历史、筹码、毛账、cost_remaining）；3 E 责任；4 订单/成交原件（epoch、身份、前后状态、cause 链）；5 物理持仓（场所回报与内部投影对账）；6 外效历史。
  - `:56`：「checkpoint 取每 bar 收盘后、下一 bar 开盘前」，批内顺序为 `Unknown`。
  - `:60`：「launcher 启动时检测上次 checkpoint，从该点加载六面快照并重放至当前 bar；杀停等同未完成 bar 的全部外效未发生，S/B/E 回退到上一 checkpoint。」这是原裁定的恢复口径；现行仅 `simulation` 沿用未完成 bar 的解释，非模拟按 ADR 0038:138。
  - `:74`：evidence_class 三值；「simulation 产出不进 TStage 触闸计数」。
- #1340 body `:323`（C08.6）：「AsKnown 使用实际 S/E/B/X 记录和依赖向量；恢复的晚到应用不能回填为故障当时已处理。RecomputedWithRevision 独立命名并绑定输入/规则，不冒充当时可知。」`:338`（C09.9）：「B 恢复重放原归属应用，不从场所净仓重建成本」。`:347`（C10.4）：「比较完整结构关系、逐重状态/毛账、责任、命令/回报/分配和 AsKnown……禁止只比较最终净仓。」
- `docs/adr/0056-three-mode-shared-core-adapter-boundary.md:70`：「比较面与时点：ADR 0038:49-54 六面全部字段……各面导出按（域, `event_id`）排序」。`:59`：「一个会话只有一个 `evidence_class`，也只有一个外部事实源」。
- ADR 0052 `:280`：「#1418 的报告单列 `ModelOrderUnspecified` 计数。双跑比较面（ADR 0038:49-54 的第 3、4 面）包含这个终态事件。」`:350`：「#1418（TB-07-D）：报告单列 `ModelOrderUnspecified`、`DiagnosticNotProduction`、`InputSourceUnavailable` 计数，以及『校验源』标注。」
- `CONTEXT.md:451`：「`TStage` latch 只投影 campaign 内达标事件史（AsKnown 不回填）」。

**判定口径与报告（A / B）**
- ADR 0038 `:84`：「任一 H1–H4 的 diff 非空 ⟹ FAIL 并留档……四项全空 ⟹ PASS。」此为原报告判据，正式多臂按裁定五第 5 条。`:88-91` 是四个 cargo test 名：`dual_run_determinism_h1`、`recovery_after_kill_h2`、`seek_no_future_leak_h3`、`asknown_evidence_segregation_h4`。`:94`：「TB-11 整图验收包含 H1–H4 四项 oracle 的实际运行证据」。
- ADR 0052 `:288-291`：FU-14 判据 (a)–(d)，四条都是二值。
- #1340 body `:434`：「现有对拍仅信号面硬断言、PASS 可含 inconclusive、同进程第二实例恢复、忽略测试或缺依赖跳过，都不能计作本 SPEC 通过」。`:436`：「新增一个从正式 launcher 启动的完整会话测试夹具……使用两个独立新进程双跑及真正杀进程/重启……不继承旧 expected/advisory 规则掩盖差异」。`:438`：「运行报告保存输入/schema/构建/政策/能力 hash、实际负载、故障与调度序列、完整输出、未执行项以及独评绑定面」。`:426` 是 AT-14 行。
- #1418 body :11：「报告至少含输入/schema/构建/规则/模型/政策/能力hash、实际负载、故障与调度、三面及完整域差异、未跑项、证据与独评绑定，不能只输出信号计数」。:12：「验收报告器和生产改动触发的回归锁有真实代码/CI或项目既定载体及失败负对照」。:13：「报告明确只证明有界受测域」。
- `docs/agents/delivery-discipline.md:16`（第 6 项）：「关票时本票报告……已入 git，以仓内相对路径引用（如 `chanlun/review-results/`）……引 `/tmp` 或绝对路径视同未入仓」。`:15`（第 5 项）：「有在制品未合入的不得关票，先处置在制品」。`docs/agents/generation-constitution.md:52`：「review-results / handoff = **工作草稿**……**活期绑定票**——关联票 open 期间留仓，票关后月度归档」。 （已退役原件。）
- `.github/workflows/ci.yml:516-523`：已有 `cargo test … --features production_session_testonly --test production_session_entry`（:517）和纯生产构建 `--features production_session`（:523）两段。
- `rust/src/bin/theta_accept.rs:27`：「`--out DIR` 报告写盘（每品种一份 <SYMBOL>.md + summary.md；默认只打 stdout）」。这是影子工具的先例。

**旧件终态（A / B）**
- #1532 评论 6286105763 表行：「`trading::{replay, replay_comparator}`、`bin/replay_compare.rs` | **冻结影子** | — | 不持域库 | D4 回放对拍器 | **不由本票定**：回放功能件去向归 #1304」。
- `docs/adr/0048-legacy-engine-module-level-dispositions.md:20`：「不替 #1096/#1304 做退役取舍」。`:208` B-Q11：「`ThetaPiStream`/`PyThetaStream`：默认值 冻结影子，本票不授权删除。退场条件 = #1385 :16 OE08 勾选 ∧ #1413 CLOSED ∧ #1550 CLOSED；删除由 #1304 路径定」。`:287`（`backtest_bin` 门内 bin，退场 `#1390:17✓ ∧ #1413 CLOSED`）、`:288`（42 个无 required-features 的 bin，同一退场条件）、`:289`（ThetaPiStream 行「#1304 外壳接入由 #1550 裁」）。
- #1323 body `:64-69` 是六项 Destination，其中 :67 ④「完整历史回放可执行：历史数据驱动的确是上述完整程序，输出逐重状态、毛账、订单投影、成交与唯一真账；同输入双跑确定」，:69 ⑥「#1304 作为回放功能工作线接入本图」。`:275`：「#1096/#1304 义务不提前删除，#1319/#1320/#1279 继续受本图约束。**#1279 不关图、不宣布试运行放行」。
- #1304 评论 5501144736：「#1304 保留回放功能工作线名分……不得把核级 theta_replay 结果冒充完整程序读数」。评论 5596451156：「完整历史入口、恢复/AsKnown、全部状态对拍由TB-07 #1366接单，其中内部TB-07-D明确交付实际验收报告器和生产改动回归锁……#1320七标的十年1min/冻结7/7重型测量额外义务单列保留」。评论 6245981746：「1381完整历史feed→全部权威域；1399 seek/修订/AsKnown；1411双独立进程/全状态及真实崩溃恢复；1418实际报告器与回归锁」，以及「p123消费列式OHLCV，replay CLI消费对象数组；真实DIV/TERM/CERT与比较器要求的bar/timestamp_ms格式不符」。
- #1607 body :21：「本票先请 #1304 owner 定：是补齐这条比较，还是随影子退场删除」。:30-33 是二选一，其中「**退场**：随冻结影子删除，并在 #1304 记录去向」。
- ADR 0056 `:92`（裁定八）：「现有 Python/NT 外壳只做模式输入、协议与展示适配……不得成为第二个 launcher……逐条去向归 #1550 与 TB-10 #1368。」#1340 body `:330`（C09.1）、`:355`（C11.2）「旧 Python 回放/session/API 外壳迁为同核 adapter」、`:357`（C11.4）「每个条目仅有收编、冻结影子、删除之一的终态，附替代入口、失去的生产写权、保留用途和退场条件……冻结影子只输出明确带 provenance 的比较读数，不能影响准入、资金或订单」。

**通则**
- `AGENTS.md:48`（#799）：「同一个判断不得存在宽严两档实现，更不得让宽松的那档接管严格那档的失败」。`:55` 限定词 2：「诊断模式 vs 生产模式：诊断口径可更宽……但不得参与准入」。
- `docs/adr/0041-degrees-of-freedom-configurable-not-excluded.md` 裁定一（:9 适用范围）、裁定二（:11 与 #799 的关系）、裁定三（:17 落法）、裁定四（:27-30 合法候选保留，真错仍排除）。
- `.agents/skills/domain-modeling/SKILL.md:68-72` 是 ADR 三条件；`.sandcastle/docs/graph-engineering.md:23` 是 T 类范畴。

## 候选

### Q1 入口（A，沿用）
唯一入口是 `production_session`（ADR 0039:276；ADR 0052:285；chong-traceability.md:11）。不列为待决。

### Q2 旧回放件终态与 #1528/#1607 的处置（B）
默认值：**全部「冻结影子·只出组件证据」；不接 `run_theta_v0_pi`，不升级为完整回放；各件沿用 ADR 0048 现有行的退场条件**（出处：#1532 评论 6286105763 表行；ADR 0039:217/:220；ADR 0052:291；ADR 0048:287/:288/:289；ADR 0027:46）。

推理链重过 `[新缠论:选择]`：
1. ADR 0039 裁定三已定全仓唯一 launcher，且 `backtest_bin` 不进 `production_session` feature（:217）。以 `run_theta_v0_pi` 为主干的「接入生产链」等于第二条决策主干，与 ADR 0027:46 正面冲突，所以 #1528 旧正文的目标不可执行。这不是「比较下去的合法取值」，而是违反已裁推论，按 ADR 0041 裁定四（:30）排除。
2. #1607 要补的是 D4↔p123 dump 的 CERT/DIV/TERM 对拍（`replay_comparator.rs:151` 现在是 TODO 加 DevSkim 抑制注释）。AT-14 的正式比较面已由 ADR 0038:49-54 六面加 ADR 0056:70 导出规则规定。补上它只会多一个与正式 oracle 平行的比较器，产出仍是组件证据，产生不了 Destination ④ 证据，还落进 #1340 :448 的「单组件回放代替完整程序」。
3. 代码实测：`MinimalEngine` 在 rust/ 里共 18 处，全部在 `replay.rs`(5)/`replay_comparator.rs`(4)/`bin/replay_compare.rs`(3)/`tests/replay_compare_test.rs`(6)。`trading::{replay, replay_comparator}` 的使用方只有 `bin/replay_compare.rs:17-20` 和它的测试，没有任何域进程引用。`cargo metadata` 显示 `replay_compare` 是 `required-features: null` 的自动发现 bin，属于 ADR 0039:220 / ADR 0048:288 那一行；`theta_replay`/`theta_accept` 在 `Cargo.toml:206-208/:213-215` 是 `backtest_bin` 门内 bin，属于 ADR 0048:287 那一行。所以终态和退场条件都已有现成的行，本票不另立新条件。
4. ADR 0048:208/:289 把 `ThetaPiStream` 的退场条件绑在「#1550 CLOSED」上，本票不裁，这条退场链就断在这里。删除本身仍走 #1304 路径（#1323:275「#1096/#1304 义务不提前删除」）。本票只提供这个前置，不授权删除任何文件。

保留可选用途：`theta_replay`/`theta_accept`/`replay_compare` 继续作诊断臂，输出必须带 provenance、标明「组件证据」（#1340 :357）。这属于 AGENTS.md:55 限定词 2 的正当分化，不是宽严两档。

### Q3 输出合同映射（A，沿用）
票面五个词映射到 ADR 0038 六面、ADR 0038:56/:60/:74 和 #1340 C08.6，详见裁定二。

### Q4 AT-14 报告的载体与路径（B）
默认值：**由 #1418 报告器在 `production_session`（`evidence_class=simulation`）完整会话夹具结束时产出。载体是具名版本化记录 `at14-report/1`（机器可读 JSON）加一份人读 `summary.md`。入仓路径是 `.chanlun/review-results/issue1304-at14-<YYYYMMDD>-<short-sha>/`。CI 载体是 ADR 0038:88-91 的四个具名 cargo test，进 `ci.yml` 的 `production_session` feature 段**（出处：#1340 :438；#1418 :11-13；ADR 0052:280/:350；ADR 0038:88-94；delivery-discipline.md:16；generation-constitution.md:52；ci.yml:516-523；theta_accept.rs:27 只借形式）。 （已退役原件。）

推理链重过 `[新缠论:选择]`：
1. 字段清单已由 #1340 :438、#1418 :11 和 ADR 0052:280/:350 写死，缺的只是载体与路径。
2. 仓内「实体报告」唯一的硬口径是 delivery-discipline.md:16（入 git、用仓内相对路径）；generation-constitution.md:52 又规定 `review-results/` 活期绑定票，所以目录必须绑一张 open 票。考古默认绑 #1366，本裁定改绑 **#1304**，理由： （已退役原件。）
   - 报告的消费者是 #1304 和 #1279，两张票都在 TB-11 才得到合法去向（#1340 :378）。
   - 绑 #1366 的话，报告可能在 TB-11 总验之前就被月度归档移出仓。
   - 仓内已有 `.chanlun/review-results/issue1304-phase0-specs-20261017.md` 和 `issue1304-replay-system-frontier-20261017.md`，同前缀有先例。
   - 绑 #1304 不改 #1304 的任何义务。
   `issue1366-…` 作为另一种合法取值留在字段说明里，代价是 #1366 一关就被归档（ADR 0041 裁定四 :29）。
3. CI 可查性来自四个具名测试进 `production_session` feature 段（ci.yml:516-523 已有该段），不来自报告文件。报告是测试夹具的产物，它的 `ci_run_id` 字段指向那次 run，不构成第二个判据。四个测试名在 rust/ 当前 0 命中，这是 #1411/#1418 的实施缺口，不是裁决缺口。
4. `theta_accept.rs:27` 的「`<SYMBOL>.md + summary.md`」只借「人读 md + 机器数据」的双形式，不借它的比较面。

### Q5 判定口径（A，沿用）
沿用 ADR 0038:84、ADR 0052:288-291 (a)–(d)、#1340 :434/:436。此为 #1550 原口径；现行正式多臂以裁定五第 5 条为准。

### Q6 实施归属（A，沿用）
#1381 负责输入与 profile 装载，#1399 负责 seek/AsKnown，#1411 负责双进程与恢复，#1418 负责报告器与回归锁（#1304 评论 5596451156 / 6245981746）。本票只裁映射。

### Q7 `dry-run`（B）
默认值：**#1304 外壳只以 `evidence_class=simulation` 调用 `production_session`。回放/AT-14 路径不接受 `dry-run`，#1418 报告器拒收 profile 值不属于 `{simulation, experiment, production}` 的会话产物。`dry-run` 在 launcher 里的存废作为冲突登记转给 #1769（骨架 owner），本票不代裁**（出处：ADR 0038:74；ADR 0056:23-27/:52/:53；ADR 0052:271/:285；CONTEXT.md:374；`production_session.rs:26`；`x_execution_session.rs:22/:55`；ADR 0039:322；#1769 body :17）。

推理链重过 `[新缠论:选择]`：
1. 正本三处一致只认三个值，并把 adapter 装配（ADR 0039:280）、时钟 kind（ADR 0056:52「由 `evidence_class` 一一推出……不设可选值」）、TStage 触闸（ADR 0038:74）都挂在 evidence_class 上；`dry-run` 没有对应规则。evidence_class 的取值集合是已裁推论，不是 ADR 0041 意义上的自由度（裁定一 :9），不能给它补一个可调值。
2. ADR 0039:322 的「这一步可以无凭据 dry-run」是对离线 Step 2 的口语描述，不是 profile 值。#1769 body :17「simulation 与 dry-run 的运行命令文档」说明骨架作者把它当成了一种运行模式。
3. 回放外壳按 ADR 0052:271/:285 只走 `simulation`，与 `dry-run` 没有交集，所以本票不裁它的存废也能完成映射。

### Q8 #1304 / #1279 / #1320 的去向（A，沿用）
归 TB-11 #1369 与 FU-20 #1551。#1279 不关，#1320 单列（#1323:275；#1340 :226/:378；#1304 评论 5596451156；ADR 0052:310）。本票不动。

### Q9 旧回放数据协议（B）
默认值：**不修。此处原裁定的 #1304 外壳输入是 `history-input-profile/1` 加 `production-session-manifest/1`（由 #1381 交付；新版改按 :149、:154，v1 档案只读）。p123 dump、replay CLI 对象数组和 `scripts/replay_compare.sh` 保持现状，终态表标「协议已断、不修复、仅诊断」**（出处：ADR 0052:3/:285/:306；`production_session.rs:25`；#1304 评论 6245981746；#1340 :448）。

推理链重过：正式输入合同已由 ADR 0052（:3 正本声明）定为 `history-input-profile/1`，和 p123 dump、对象数组都不是同一个东西。旧协议两端按 Q2 都是冻结影子，影子之间的协议断裂不影响任何正式证据。要修就得写转换脚本和 manifest，产出仍只是组件证据，又落进 #1340 :448。数据源缺失按 ADR 0052:306 的 `input_source` 可调字段处置，本票不派探针。

### Q10 Python/NT 外壳（A，沿用）
按 ADR 0056:92 裁定八和 chong-traceability.md:52：只做 adapter，不得成为第二个 launcher。终态实施归 TB-10 #1368，条目见 ADR 0048:289-290。本票只给指针。

### Q11 正本落点（B）
默认值：**新立 ADR 0058（英文短名 `replay-shell-mapping-and-legacy-replay-dispositions`）；chong-traceability.md:65 行末只补 ADR 指针，不改教义和三行头**（出处：同系 FU-14/15/16 都落在 ADR 0052/0038/0056；domain-modeling SKILL.md:68-72 三条件；chong-traceability.md:3 基线声明）。

推理链重过：本票要裁四件事——旧回放件终态、#1528/#1607 处置、`dry-run` 冲突登记、报告 schema。四件都难逆转、没有上下文看不懂、而且有候选被比较下去，满足 ADR 三条件。同系 FU 票都以 ADR 为正本，TB-11 逐项核验时形式一致。chong-traceability.md 是教义正本，代码清单锚定 :3 的基线，不适合承载入口终态表；:50 相对该基线为真，不改。

### C 类
无。考古 C 类为 0 项，本次取证也没有新增事实缺口。

## 裁定

本条依 #1323 Notes N-1 预授权判定（T 类）。

### 一、#1304 外壳的 seam：包括什么、不包括什么 `[新缠论:推论]`（ADR 0039 裁定三与 ADR 0052 裁定三的组合）

1. **#1304 外壳由三件非主干物组成**：
   - (a) 只限 `simulation` 臂（H1–H3 的模拟臂与 H4 的模拟臂）：一份 `production-session-manifest/1`（`production_session.rs:24`）和一份 `history-input-profile/2` 的静态输入段（必含新版 profile 与 scheduler 标识，见 :154）（ADR 0052:271，两份的 `evidence_class` 均固定为 `simulation`）；
   - (b) #1340 :436 要求的「从正式 launcher 启动的完整会话测试夹具」（两个独立新进程，真杀进程、真重启）；
   - (c) 供 #1418 报告器汇总的 `simulation` 臂取证接口。
   三件都只调用 `production_session`，不包含任何 `main`、runner、引擎、分类或账本代码。
2. **外壳不是**：不是新 bin；不是 `*_launcher.py` 或 shell 包装里的判定逻辑；也不是 `theta_replay`、`theta_accept`、`replay_compare`、`MinimalEngine`、`ThetaPiStream`、`run_theta_v0_pi` 中的任何一个（ADR 0039:276；chong-traceability.md:11）。允许存在的 shell/CI 包装只做 exec 转发，不读结果，也不判定。
3. **调用形式**：#1304 夹具只走 `simulation`，由 `production_session` 加载第 1 条 (a) 的 manifest 与 profile 的启动快照。由此装配受控撮合 adapter（ADR 0039:282）、`logical-bar/1` 时钟（ADR 0056:52）、`fault_schedule`（ADR 0052:300）和 `launcher-sched/sequential/2`（版本分派依据 ADR 0052:301）；时钟与 evidence_class 不符时，在拉起任何域之前以 `InvalidDomain` 退出（ADR 0056:53）。正式模拟保留 ADR 0052:301 固定主槽 S→操作→B→E→X→事实→B→观察；正式模拟完整 `x-exact-authority/2` 与 E/B 原签链由 FIN `/7` 按 ADR 0038:176、ADR 0038:253 交付并验真，不接受 `TestOnly` FIN `/6` 组件原件代证。**同 bar 快速路径**仅在 S 无更早待处理队首、当前稳定点按 C09.5 仍有合法核验配额且全批所需子步均能在原 bar 合法完成时准入；S 在同一串行边界实核 FIFO 队首与配额，不因进入 X 槽获得额外配额。每条原命令按冻结接纳序（同点并列按规范命令 ID）由 X 持久 `ExecutionRequested`，S 持久入队（`Enqueue`）并首次持久提交终态（`Verdict`），X 只读查回并实际获知（`ObserveTerminal`）。原批各项获知并满足原资格与责任门后，X 对全部可调用项按实际一次持久 `MayHaveCalled` 占有事务记独立批步骤 `ClaimMayHaveCalled`，绑定占有事务原件（原批、占有的原命令集合、写者代、提交切面及实际相位）；无可调用项不记占有。X 仅在批结案事务实际提交后记 `Settle`（每批一次，绑定另一事务原件），不得以占有冒充结案。S 子步骤只处理当前申请及其队列项，不重跑 S 主槽、不处理别的队列项、不推进时钟。**常规主槽 FIFO 路径**在有更早队首或须按 C09.5 推进结构时采用：当前申请按持久接纳序入队等待，不插队、不阻塞结构推进。S 主槽在每次结构 Commit 后、下一 Begin 前对非空队列恰核验队首一项，再推进下一结构输入；无结构输入时仍逐项有限服务。当前项在轮到它的合法稳定点裁决，X 只在查回实际终态且原时序门满足后占有或结案。**两类承诺分开。资格申请承诺**：X 只绑定此刻完全可知、已持久接纳的不可变 `ExactCommand` 原字节与有序命令组，按 ADR 0038:170 预检完整帧后持久组及逐项申请原件，不预读未来行情、不预定执行 bar、不锁执行 `Batch`。持续结构输入时各项按 C09.5 在实际合法稳定点逐项获裁决：队首先裁、一稳定点仅一项，X 保持原申请及队列身份，只读查终态。等待期间可按实提交该 bar 的其他合法批或空批，不回填已过的 bar。**批执行结案承诺**：组内所有命令实际获知合格时序的 S 终态后，按 ADR 0038:221 在最早可合法结案的最终实际执行 bar 的 X 槽，才持久绑定该 bar 的真实 OHLC、容量、`scenario_busts`、完整原批及全部原裁决；组不改写、不拆开结案，可调用成员遵守原占有与唯一执行门。无积压且配额足够时在同一 bar 完成两类承诺，先获知终态，再绑定该 bar 的原批并占有／结案；已入快路径却因故不能完成时按 ADR 0038:204 中断／留停或判失败，不改走 FIFO 补裁。验收实跑持续输入下双命令混合组跨稳定点逐项裁决并在实际 bar 结案；另让 bar 15 的 S 配额先给更早队首，X 在 bar 15 无 bar 16 行情仍凭命令承诺入队，bar 16 裁决后以该 bar 实际 OHLC 等结案。正式模拟新版固定配对 `history-input-profile/2` 与 `launcher-sched/sequential/2`，所有尝试（含无 X 子步骤）均标识该版本对；历史 `history-input-profile/1`／`launcher-sched/sequential/1` 只读，只按原 v1 形状和算法验 `content_hash`，不改原字节、不混用版本或跨版混算、失败不降级。 阶段 1 在封存计划的正式模拟调度合同中冻结上列版本对、执行步骤编码 `x-same-bar/1` 及其顺序规则，阶段 2 在原调度轨迹的每次 `(bar, attempt_seq)` 内，以 `{bar, attempt_seq, slots}` 记录主槽数组（每项 `{slot}`，按数组位置区分两个 B 槽），仅 X 槽可附 `version: "x-same-bar/1"` 和有序 `substeps` 数组：每项 `{sub_seq, phase, role, op, batch_id, command_id, origin_ref}`，继承父 bar 和尝试；尚未建立执行批时，实有子步骤用父 `(bar, attempt_seq)` 作为尝试身份，`batch_id = null`，以 `command_id` 及 `origin_ref` 核持久原命令组及实测原件；原批实际持久绑定后的批级步骤才填原 `batch_id`，不回填建批前记录，不臆造批内容或身份；`sub_seq` 自 1 逐项递增，`phase` 取冻结映射可核的实际原 bar 相位且严格递增，均为 `u64` 的规范十进制字符串；`history-input-profile/2` 本身（全部调度、故障、接续轨迹及嵌套输入记录）一律按 ADR 0038:202 将 `bar`（`i64`）、`attempt_seq`（`u64`）及其余 `i64`／`u64` 字段验界并编码为规范十进制字符串，零仅 `"0"`，无多余前导零、加号或负零，负数仅单 `-` 前缀，JCS 前拒 JSON 数字、浮点及指数；`origin_ref` 指向独立实测的持久原件或获知记录；仅批级占有和结案的 `command_id` 为 `null`，没有尝试动作时子步骤为空（仅保留 `{slot}`）；已发起尝试仍须记录实有子步骤，即使始终未建批。单命令相位向量见 ADR 0038:265。主槽 FIFO 路径不嵌 S 子步骤，逐尝试在正式调度审计中以实际主槽位置关联原件：S 主槽关联各稳定点的裁决及后续结构推进，X 主槽关联命令组、申请、实际获知、最终执行 bar 的批绑定及其后实际提交的占有、结案；保留共同时间域与原相位，不合并不同 bar 或尝试。恢复尝试只记录实际发生的合法子步骤，引用原申请、入队、裁决或原占有，不合成或重做已提交步；待决只读核证以 `ObserveUndecided` 绑定实读 `Undecided` 原件，不作终态观察。ADR 0038:222 标准正控冻结同一原项的恢复轨迹为 `ObserveUndecided` → S₂ 在合法恢复稳定点首次提交 `Verdict` → `ObserveTerminal`；若冻结计划要求多次待决实读，则各次均绑定独立实读切面且都在 `Verdict` 前，不凭报告增减。已入队而未裁决时只记录待决；`ObserveTerminal` 只用于合法采纳并实际获知已提交终态。发送前专项的 `NoRecord` 另记 `ObserveNoRecord`，迟到终态专项另记 `ObserveLateTerminalArchive`，后者只归档实读原件与观察证据、不记为已知；两种留停步均用尝试身份、`batch_id = null`，分别止于实读前缀，不作待决或正常终态观察。E 已持久并实际交付 `ReleasedExact`、X 尚未持久 `Accepted` 时，按 ADR 0038:236 以 `x-sim-released-unaccepted-hold/1` 为独立终点，X 无接纳、申请、批或 S 查询，不补子步；原 `Accepted` 已持久而原申请未提交时，`x-sim-accepted-no-batch-hold/1` 以独立真杀实录、具名留停原件和零 S 查询为独立终点，不造原申请或观察子步；已发送未获确认专项按 ADR 0038:265 只查回原项，实录有待决才记 `ObserveUndecided`，通过时序门实际获知终态才记 `ObserveTerminal`，迟到仅作归档；已发非零字节且未获确认、X₂ 实查 S 得 `NoRecord` 时，按 ADR 0038:238 留停并单列 `x-sim-sent-unacked-norecord-hold/1`，只在实际查回的尝试记 `ObserveSentUnackedNoRecord`（`batch_id = null`，引用当次已验实读原件），不冒记发送前 `ObserveNoRecord` 或零发送。专项保留原组、责任和前沿，不重发、不推进；三种实读状态及迟到归档均不补占有或结案。具名交接的 `Settle` 引用实际交接事务和旧占有原件，不新增占有步；按 ADR 0038:204 区分完成轨迹与独立故障证据所定精确前缀，逐臂核原件引用，跨臂按主槽、原业务身份及子步顺序对拍，不把臂局部原件标识视为业务差异。`dry-run` 不是 evidence_class，回放/AT-14 路径不得出现它；报告器遇到即拒收。它在 launcher 里的存废不在本票裁，作冲突登记转 #1769。H4 的 `experiment` 臂及本类 H1 连续双臂、H2 连续臂／恢复臂另走独立的正式 `experiment` 会话入口；`production` 类 H1 连续双臂、H2 连续臂／恢复臂另走独立的正式 `production` 会话入口。两类仍由 `production_session` 启动但不经 #1304 夹具；由独立监督器按 ADR 0038:202–206 放行、签认并归档该臂实有的进程树和启动前输入／配置承诺，核到实际消费字节和逐域启动回执。
4. **输入协议**：#1304 夹具只接第 1 条 (a) 的两份 `simulation` 输入，运行后才封存含轨迹的终态 `history-input-profile/2`。两类独立入口各自加载获准的正式 manifest 和配置、场所连接及账户边界（ADR 0039:280-282），不装历史撮合器、不伪造或加载 `history-input-profile/1` 或 `history-input-profile/2`；运行后将实际场所原件、账户状态及调用绑定与独立监督签认一并封存为该臂证据；H1 双臂和 H2 连续参照各自绑定空的外部验收故障计划，监督器核实 0 故障；H2 恢复臂另核其外部验收计划及独立记录的真实故障触发和恢复。p123 列式 dump、replay CLI 对象数组、`scripts/replay_compare.sh` 的协议断裂（#1304 评论 6245981746）不修复，标「协议已断、仅诊断」。

### 二、输出合同：票面五个词对应的已裁对象（沿用 A，不新立对象）

| 票面词 | 对应的正本对象 | 出处 |
|---|---|---|
| 逐重状态 | ADR 0038 面 2：Voice、TStage latch 值与转换历史、筹码、cost_remaining（逐重） | ADR 0038:50；CONTEXT.md:467 |
| 毛账 | ADR 0038 面 2「毛账」 | ADR 0038:50 |
| 订单/成交 | ADR 0038 面 4：订单/成交原件（epoch、身份、前后状态、cause 链），含 `ModelOrderUnspecified` 终态事件 | ADR 0038:52；ADR 0052:280 |
| 持仓 | ADR 0038 面 5：物理持仓（场所回报与内部投影对账） | ADR 0038:53 |
| 恢复 | 每 bar 收盘后作 checkpoint，按 C09.9 各域次序恢复，用 H2 oracle 核验。`simulation` 按现行修订，仅在未命中 ADR 0038 专项留停或具名接续、且属常规可重跑分支时，才以未完成 bar 外效视作未发生并重跑，`unexplained_diff == []` 才能通过。ADR 0038:200 的任一专项留停优先于通用重跑（含原申请已持久未发且实查 `NoRecord`、`x-sim-accepted-no-batch-hold/1`、`x-sim-bound-no-claim-hold/1`）；保留原组、责任和业务前沿，不得重发或推进。AT-14 报告器和校验器按各窗原件及实际边界验得合规留停即判该专项 PASS，不作已恢复推进；已核证恢复差异归 `certified_recovery_diff`。非模拟（`experiment`／`production`）不得把杀停等同于未完成 bar 外效未发生：保留 checkpoint 后全部已提交事实、应用、调用占有和外部责任，核真实已提交外效及恢复对账；未知按最大责任保留，丢失已提交外效一律 FAIL | ADR 0038:56/:60（checkpoint／模拟旧文）；ADR 0038:136–139（现行恢复，非模拟见 ADR 0038:138）；#1340 :338 |
| AsKnown | ADR 0038:74 分证（simulation 产出不进 TStage 触闸计数）、latch 不回填，加 C08.6（`RecomputedWithRevision` 独立命名、另列）；用 H3/H4 oracle 验 | ADR 0038:74；CONTEXT.md:467；#1340 :323 |

补充约束：面 1、3、6 也不得缺（ADR 0056:70「六面全部字段」）；各面导出按（域, `event_id`）排序，批内顺序不比（ADR 0038:56）；禁止只比最终净仓（#1340 :347）。序列化载体格式归 #1411/#1418 实施，本票不裁。

### 三、旧回放件终态表（按 #1340 :357 的列）

| 条目 | 终态 | 替代入口 | 失去的生产写权 | 保留用途 | 退场条件 |
|---|---|---|---|---|---|
| `bin/replay_compare.rs`（无 required-features）及只被它使用的 `trading::{replay, replay_comparator}`、`MinimalEngine`、`tests/replay_compare_test.rs`、`scripts/replay_compare.sh` | 冻结影子（#1532 表行） | `production_session` simulation | 本来就不持域库；不在生产二进制集合内（ADR 0039:220） | D4 回放对拍诊断；协议已断、不修复 | 沿用 ADR 0048:288 行：`#1390:17✓ ∧ #1413 CLOSED`；删除走 #1304 路径。删除时 `replay_comparator.rs:151` 的待办注释与 DevSkim 抑制随文件一并消失，#1607 的退场臂至此才完成（裁定四第 2 条） |
| `theta_replay`、`theta_accept`（`backtest_bin` 门内） | 冻结影子 | 同上 | `backtest_bin` 不进 `production_session` feature（ADR 0039:217） | 组件证据，输出必须标 provenance | 沿用 ADR 0048:287 行 |
| `ThetaPiStream`/`PyThetaStream` | 冻结影子（ADR 0048:289 不变） | 同上 | 生产进程不加载 cdylib | 同上 | 沿用 ADR 0048:289 原条件；本票关票即满足其中「#1550 CLOSED」一项 |
| 旧 Python 回放/session/API 外壳（`trading_system/`） | 按 ADR 0056:92 只做 adapter；逐条终态归 ADR 0048:289-290 与 TB-10 #1368 | — | — | — | 本票只给指针 |

### 四、#1528 与 #1607 的处置

1. **#1528**：旧正文目标「替换为 `run_theta_v0_pi` 生产链」与 ADR 0039:217、ADR 0027:46 冲突，**不实施**。改题关闭为「不实施：与 ADR 0039 冻结影子终态冲突」。它要的「逐 bar 分类/信号/订单/持仓/账目」对拍由父票 #1411 的六面 oracle（ADR 0038:49-54）覆盖，不另开票。在制分支 `codex/issue1528-replay-compare-20261018`（origin head `72b1dbcc73`，见 #1528 评论 6243030915 / 6278136284）按 delivery-discipline.md:15 先处置，再关票：不合入，在 #1528 留下 head SHA 后删除远端分支。#1411 要复用这批组件，就按该 SHA 自取。 （已退役原件。）
2. **#1607**：选票面的「退场」臂，**不补齐**。原验收合同（#1607 body :30-34）不变：退场 = 随冻结影子删除 ∧ 在 #1304 记录去向，完成后删掉 `replay_comparator.rs:151` 的待办注释和 DevSkim 抑制。
   - 文件不在本票删除：终态表第一行的退场条件（ADR 0048:288）还没成立。本票也不为满足关票去删影子源码。
   - 本票能交付的只是选臂与去向：在 #1304 发去向登记（臂 = 退场、删除走终态表第一行、ADR 0058 指针）。这一步只完成退场臂里「记录去向」那一半，**不算 #1607 完成**。
   - **#1607 保持 OPEN**，直到影子文件按终态表第一行实际删除、`:151` 的待办注释与 DevSkim 抑制实际清除，再由删除那次交付关闭 #1607。
   - 过渡期 `:151` 的 TODO 改为带 #1607 票号、指向 ADR 0058 的一行指路注释，这项订正归 #1413（TB-10-I 入口排除边界）；它只是注释过渡，不替代原「完成后删掉」义务。
   - #1550 的映射裁定交付（合入并关闭 #1550）不依赖 #1607 关闭，也不表示 #1607 已实施完成。
3. 两项处置都在 #1550 发冲突登记评论，补齐 ADR 0052:336 的验收项。

### 五、AT-14 实体报告 `[新缠论:选择]`

1. **产出者**：#1418 报告器在正式报告汇总层写出报告。原格式报告仍在第一条第 1 项 (b) 的夹具会话结束时写出；正式 `at14-report/2` 分别接纳 #1304 夹具的 `simulation` 臂产物、H4 独立正式 `experiment` 入口的证据，以及 `experiment`、`production` 各自 H2 连续臂／恢复臂的证据；正式 H1 则分别接纳并要求 `simulation`（只经 #1304）、`experiment`、`production`（各经本类独立正式入口）的连续双臂；所有非模拟臂证据均由各类独立正式入口产生并经外部监督签认。报告器按冻结计划逐臂绑定并核验，不得用另一臂的产物补缺。`TestOnly` 会话、诊断夹具和 `backtest_bin` 影子的产出不得写入报告目录。
2. **载体**：具名版本化报告（JSON，按本报告格式作 JCS 规范化后取 `content_hash`，并非权威交换 `/2` 帧的编码规则）；`at14-report/2` 报告中的 64 位整数用有类型的规范十进制字符串，精确外层帧、原件和签名只用保留原字节的无填充 base64url 或绑定其原字节摘要的引用，不把原件解析后交给 JCS；`at14-report/1` 为原字段，正式多臂报告用 `at14-report/2`，每臂按冻结的 `evidence_class` 选择相应事实原件与故障字段，不得混源，字段如下：
   - `profile`/`manifest` 回显与 hash（含 `evidence_class`、`clock.kind`、`scheduler`）；`at14-report/2` 中移入每条独立臂记录，按证据类分别回显实际加载的 manifest 静态字段及静态业务输入、运行后封存件及各自摘要；`experiment`、`production` 不填历史 profile。另绑定该臂的封存计划臂标识、实际正式 launcher 启动回执及逐域启动回执、部署证据、放行前及运行后两阶段承诺（ADR 0038:202–206）；
   - 构建指纹（commit、lockfile hash、features）；`at14-report/2` 另绑定冻结构建清单 `build_manifest` 及首启与每次恢复的 launcher、E、各 Bᵢ、S、X 实际执行镜像 SHA-256 回执（按 `(角色, 阶段, 实际执行实例)` 分列 launcher 、各域的 `init`、`recover`、`serve` 独立进程、E/B 每次 `financial-basis` 子进程及各自的 `exec` 前放行证据），并逐次附 `financial-basis` 实际开库与本臂 S 原登记一致的读取回执及放行原件，另附该事务的发布切面及 WAL 视图核验，以及 E/B 每次跨域财务读取的对端实际连接、部署原登记和一致读切面旁证，按 ADR 0038:204 和 ADR 0038:206 核等；
   - 规则/政策/模型版本集；
   - 能力 manifest hash；
   - 实际负载（`input_range`、bar 数、checkpoint 数）；
   - `fault_schedule` 与调度轨迹的实际值；`at14-report/2` 中`simulation` 各臂分别记录声明的 `fault_schedule`、实际调度轨迹及实测 `fault_trace` 并绑定本臂原件；`experiment` 臂的模拟故障字段标不适用，`production` 臂亦同；两类绑定实际场所原件及外部监督、账户记录，H2 另记外部计划与实测触发、退出和恢复接续证据；H1 各连续臂另记空外部计划与 0 故障监督实录；
   - `h1`..`h4`，原版各为 `{result: PASS|FAIL, diff_summary}`；`at14-report/2` 各为 `{result: PASS|FAIL, unexplained_diff, arms}`，`arms` 按冻结计划逐一绑定该 H 项全部参与臂的独立记录；H1 的 `arms` 必须各按 `simulation`、`experiment`、`production` 列全 C₁/C₂ 和各类自身 oracle 结果，不得从 H2 借记录；H2 的 `arms` 按 ADR 0038:200 的独立必测矩阵，逐一列全 `simulation`、`experiment`、`production` 各自必测标准故障窗的 C/R₁/R₂（证据类、标准故障窗 ID、臂角色共同定位，含模拟 X 已持久 `MayHaveCalled` 后、本地批提交前的受控跨代结案），并在 H2 的 `special_cases` 按同一独立矩阵另列全部适用必测专项（证据类、专项 ID、实际故障边界、各自 C/R₁/R₂ 的臂记录引用、专项判据及实测原件、`result: PASS|FAIL|UNVERIFIED`），含 `MayHaveCalled`（实验、生产）、`x-sim-accepted-no-batch-hold/1`（原申请未提交时核真实故障及零 S 查询）、`sent-no-ack-no-batch`（只读查回原申请）、`x-sim-bound-no-claim-hold/1`（模拟已建批未占有，绑定原批及留停原件，保留前沿与责任、无首次占有或结案）及 B 已 `Prepared`／E 尚未 `Reserve`（三类）；独立列有凭据可核的 `certified_recovery_diff`，不混入标准窗结果；H3 的 `arms` 独立于冻结计划枚举，至少绑定一条正式 `simulation` 臂及 H3 oracle 结果，并引用同一会话、同一目标 bar 的原始 latch、seek 后 latch、`as_of` 输出三项原件；同臂另附实际 seek 前前沿（`pre_seek_bar > target_bar`）、目标时已知的原事实及针对它的迟到修订原件与获知记录（`event_bar <= target_bar < first_known_bar`，`as_of(target_bar)` 保留原事实并排除该迟到修订）、目标 bar 后确已发生的阶段转换、seek 前末端实际持久 latch 的实读原件及末端成本重算原件（含实际成本输入及重算值）。须证明历史 latch 同时不同于末端实际持久 latch 和末端成本重算值；负控只把 seek 后 latch 替换成末端实际持久 latch，保持 `as_of` 正确，H3 仍须 FAIL；冻结计划须独立预绑该臂、目标 bar、oracle、原事实与迟到修订、成本对照夹具，及三项原件和所有对照的必验取证槽；H4 的 `arms` 同时列同一历史窗口的 `simulation` 与正式 `experiment` 两个独立臂；启动前在同一历史窗口冻结三处独立必验检查点及逐臂取证。正向槽 A：仅 `experiment` 达阈，实验臂出现首次持久闸门事件、模拟臂该事件投影仍为 `false`。反向槽 B1（模拟单独达阈）：`simulation` 单独达阈、实验自有证据严格低于阈值（阈值 10 例：模拟 10、实验 4），实验臂的首次持久闸门事件投影保持 `false`。反向槽 B2（跨类叠加达阈）：两类各自严格低于阈值，仅相加达阈（如实验 6、模拟 5），实验臂的首次持久闸门事件投影仍为 `false`。三槽的阶段、闸门及累计各自独立，不以任何槽状态或累计承接另一槽；计划逐槽逐臂冻结检查点、campaign、证据输入、触闸判据、预期阶段和转换，报告留存独立实读的 `TStage` 枚举原值（`CostReduction`、`CapitalRecovered`、`EarningShares`）及书账转换原件，分别核 `phase.latch` 的前后阶段、转换事件与事实依据，以及 `phase.gate` 从空转为首次持久闸门记录的独立原件（未发生则按实读切面核证为空），均核检查点、campaign、证据类别、时点和原事实绑定。布尔 `first_gate_committed` 仅精确投影具名事件 `FirstGateCommitted`，即本臂本 campaign 截至该检查点，首次 `phase.gate` 写入已持久可证；否则为 `false`。实验正向槽 A 还须按 ADR 0036:26 同时核 B 首次 `phase.gate`、已 Applied 的触发事实引用与 E 的同源持久正式 `GateReachedEvent`。两域原件必须同一臂、campaign、profile、事实及政策版本，并与同一获知时点和稳定点相符，触发原件无 Pending 覆盖且对账一致。B 单边持久不得报正向通过；`GateReachedCandidate` 和 `SimulatedGateReached` 均不计实验正向槽。负控分别只保留 B、把 E（或 B）正式类型换成候选或模拟，保持阶段、事实引用与报告布尔位不变，均须 FAIL。该位不代表真实阶段，也不得代替任一转换原件。任一枚举或原件不符即 FAIL，即使布尔位未变；负控将 `CostReduction` 错推为 `CapitalRecovered` 且仍无首次 gate，H4 必拒；
   - 六面逐面行数与 diff 摘要；
   - `model_order_unspecified_count`、`diagnostic_not_production_count`、`input_source_unavailable_count` 和「校验源」标注（ADR 0052:280/:350）；
   - `unexecuted[]`；
   - `bounded_domain_statement`（「仅证有界受测域」，#1418 :13）； 正式模拟的调度轨迹另按 :154 的 `x-same-bar/1` 及 ADR 0038:204 逐尝试复验：用冻结命令组、`(bar, attempt_seq)`、已建立时实际执行 bar 的原批及独立原件逐项核对主槽、X 槽内子步骤和同 bar 相位；同 bar 合法子轨迹必须通过；S 恢复正控按 `ObserveUndecided` → 同项 S₂ `Verdict` → `ObserveTerminal` 核实读原件和首次持久裁决，拒绝非法换序或越权多步。核 `ClaimMayHaveCalled` 与其占有事务原件以及独立的 `Settle` 提交原件，区分占有前、占有后未结案、已结案三界；声称已占有却缺原件、提前记结案均拒。建批未占有另核原批绑定及具名留停原件，不得补占有或结案；未建批留停不填批身份。`x-sim-released-unaccepted-hold/1` 分开核已送达与尚未发出／未送达的实际边界，均独立核 E 持久原交付与原签、真杀、X 的 `Accepted`／申请／批均缺席、原责任与前沿保留、零 S 查询／重发／无证切代；不以已接纳留停代证，不补造前缀后的步骤。原 `Accepted` 已持久、原申请未提交的 `x-sim-accepted-no-batch-hold/1` 以具名留停原件、独立实测的真实故障边界和零 S 查询证据为独立终点；缺任一证据、留停名不符或补造申请或查询后缀即 FAIL。发送前、迟到留停分别以 `ObserveNoRecord`、`ObserveLateTerminalArchive` 核实读终点，不记正常终态获知；已发送未获确认专项另按 ADR 0038:265、ADR 0038:238 核限定原申请的真实查回与归档终点，拒占有或结案后缀。其中已发非零字节且未获确认的实读 `NoRecord`，按 `x-sim-sent-unacked-norecord-hold/1` 核具名留停原件、独立发送／未确认与故障证据、原组及申请、`ObserveSentUnackedNoRecord` 实读和未结责任及不变前沿；零重发、零推进且前缀无后造步骤才为专项 PASS，冒称零发送、补造后缀或证据缺失均 FAIL。标准多组同批另按 ADR 0038:236 核逐组限窗、各组实读终态、E 和完整逐组 S 撤权先于单次结案；A 已撤、B 未撤时真杀 X₂ 的再故障边界另核同请求替补直接重取原 A/E 回执、只续撤 B 及零重开旧权／重查／重复占有，收齐方可单次结案；非模拟 X₂ 标准窗按 ADR 0038:216 核两种模式各自的 S 两权生效凭据以及首笔新交付的入队确认、原队列身份与终态查回。B 的两种事务窗口按 ADR 0038:244 真杀并独立核证：提交前 `Prepared`、锁、回执、原签全部缺席；提交后未交付，从原库只读重取 B₁ 完整 `PreparedReceipt` 与同事务原签并验真。主槽 FIFO 用实际的入队序、稳定点配额、队首裁决与结构推进原件验收；已有更早队首且下一结构输入待推进时，快路径须拒，常规路径须先核验队首并推进结构，当前项待其合法稳定点裁决。非 X 槽嵌子步、越权多步、主槽换序、将跨 bar 结果冒作同 bar 子步或原件错绑均拒；故障前缀终点落在 X 槽内时，主槽与子步都须精确止于独立实测边界，不得补造后缀；
   - `ci_run_id`；
   - `review_binding`（独审 commit）。

   人读的 `summary.md` 从同一份数据渲染，不含独立判定。改字段即升为 `at14-report/2`。
3. **路径**：`.chanlun/review-results/issue1304-at14-<YYYYMMDD>-<short-sha>/{at14-report.json, summary.md}`，用仓内相对路径引用。#1304、#1279、#1369 的评论只引这个相对路径和 commit。另一种合法取值 `issue1366-…` 留在字段说明里，代价是 #1366 先于 TB-11 关闭就会被归档。
4. **CI 载体**：ADR 0038:88-91 的四个具名测试进 `ci.yml` 的 `production_session` feature 段（.github/workflows/ci.yml:830–841 已有该段）。回归锁就是生产改动 PR 触发同一段。报告不是第二个判据，只是测试的产物。
5. **判定口径**（#2127，见 ADR 0038:246 对 ADR 0038:84 的修订）：AT-14 PASS 当且仅当下述独立覆盖门全部通过、全部参与臂逐臂通过正式会话门、原具名测试均通过，且 H1–H4 的未解释差异均为空；任一不成立即 FAIL 并留档。正式多臂一律使用 `at14-report/2`：H1 必须为 `simulation`、`experiment`、`production` 分别入表完整且独立的 C₁/C₂ 连续双臂（含本类时钟比较证据）；即使计划漏列，也不得 PASS，不得以 H2 连续臂替代 H1。三类 H1 各自、H2 每个必测标准窗与每个必测专项、H3、H4 的 oracle 结果均须为 `PASS`，H1–H4 汇总结果也均须为 `PASS`；不得从覆盖齐全或空差异倒推结果。负控：`System` 的 H1 双臂齐备、`unexplained_diff = []`，但时钟越过冻结窗口导致 `h1.result = FAIL`，总门必须拒绝。H2 严格按 ADR 0038:200 的独立必测矩阵，逐类逐必测标准故障窗核完整且各自通过的 C/R₁/R₂；冻结计划与报告分别核覆盖，漏整类、漏窗、缺任一臂或未通过均为 FAIL，不能由专项或另一用例的臂替代。此外，按 ADR 0038:200 的独立必测矩阵逐个（证据类、专项 ID）核全部适用专项；冻结计划与报告分别核覆盖，报告须绑定本专项各臂、实际故障边界、牵涉的原件及可独立复验的专项判据和通过结果。任一适用必测专项漏列、未验（含缺前置）或 FAIL 一律阻断总 PASS，即使标准 H2、H1/H3/H4 和具名测试全过、四项 `unexplained_diff` 全空也不例外。通过专项的合法预期差异仅在 `certified_recovery_diff` 按专项归档，不计入标准 H2 窗判定。H3 独立核至少一条绑定 H3 oracle 结果的正式 `simulation` 臂：计划和报告分别核覆盖，核实该正式会话实际执行了 seek，再复验同一会话、同一目标 bar 的原始 latch、seek 后 latch 与 `as_of` 输出三项原件，须全部齐全且经 H3 oracle 核证通过（seek 后 latch 保留原达标事实，不按当前成本重算；`as_of` 不含未来事实）。从同一会话的有序实录另核 seek 前实际前沿 `pre_seek_bar > target_bar`；按冻结夹具核一笔在 `target_bar` 时已知的原事实，以及针对它的可识别迟到修订（`event_bar <= target_bar < first_known_bar`，在 seek 前已实际获知）。逐项核该次 `as_of(target_bar)` 保留原事实的历史原值，并核 `as_of(target_bar)` 排除该事实的迟到修订；仅按业务发生 bar 过滤而带入修订、或没有符合此条件的迟到修订，均为 FAIL。用 seek 前末端实际成本输入按同一 latch 判据独立重算作对照，证明该值与历史 latch 可观测地不同；另从同臂原件核 :200 要求的目标 bar 后阶段转换与末端实际持久 latch，证它也不同于历史 latch，并核 seek 后 latch 等于历史 latch。仅替换成末端实际持久 latch，哪怕 `as_of` 正确，仍为 FAIL。在末端 seek（`pre_seek_bar == target_bar`）、没有目标时已知的原事实或其合格迟到修订、返回最新态或用当前成本重算，均为 FAIL。计划或报告任一漏列该必需臂、三项原件或前沿、原事实及迟到修订、阶段转换与末端持久 latch、成本对照任一缺失、错绑或未通过即 FAIL；即使计划和报告同时漏列且未解释差异为空，或具名测试通过，也不得 PASS。H4 独立核同一历史窗口的 `simulation` 与正式 `experiment` 两臂及分证判据。计划与报告分别核第 2 条冻结的A、B1、B2 三个独立区分性检查点及各槽逐臂取证；从各臂自己的证据原件独立复算应触闸或不触闸，逐槽逐臂按 :200 核 `TStage` 的实际枚举、`phase.latch` 与首次 `phase.gate` 各自的书账原件及触发依据、证据类别和状态归属，证实状态和累计不共用（不得只核两个导出标签）。正向槽仅实验触闸，按 :200 核 B 和 E 同源正式触闸原件与事件类型；缺 E 原件、候选或模拟事件均不计实验触闸。模拟臂仍未触闸且不借用实验累计；两臂均触闸或均不触闸均为 FAIL。反向槽 B1 从同窗原件核模拟单独达阈、实验不达阈；反向槽 B2 另核两类各自不达阈、只有相加才达阈。两槽均须由正式实验臂实际运行，在各自书账切面实读首次 `phase.gate` 未发生（`first_gate_committed = false`），且阶段与转换原件独立核等，不能以报告混源负控代替正式反向运行。独立向离线合同模型分别注入跨类 OR 触闸与跨类叠加累计触闸，前者必由 B1 判 FAIL，后者必由 B2 判 FAIL；不能用其中一槽的通过替代另一槽。任一缺臂、缺槽、证据错绑或未通过均为 FAIL。保持窗口及其余正式证据不变，负控使任一臂混用另一臂证据或两臂共用 latch，H4 必须确定性判 `FAIL`，即使覆盖齐全且无未解释差异也不得通过。H1–H4 每项按冻结计划绑定其每一条参与臂的独立记录，含各自的正式 launcher 启动证据、逐域启动回执和实际加载的 `pre_launch_input_snapshot`（含 manifest 静态字段和本类输入）与 `evidence_class`、运行后 `post_run_sealed_profile`、放行前的 `pre_launch_input_digest` 和运行后的 `post_run_evidence_digest`；逐臂核启动、输入、部署、两个承诺与实测记录同属本臂，并核首次启动与每次恢复的 launcher、E、每个 Bᵢ、S、X 按 `(角色, 阶段, 实际执行实例)` 分列的回执绑定本臂、同一 `pre_launch_input_digest`、各实例的 `exec` 前放行及实际执行镜像摘要，逐条核等冻结构建清单，禁止跨证据类混用事实源，不得缺项、替代或以恢复臂代表连续臂。逐臂分派 ADR 0052:288-291 (a)–(d)：(a) 逐臂核 `production_session` 为进程树根，S/E/各 Bᵢ/X 均为其子进程；(b) 逐臂核输入非空且实际产生结构对象、资金引用解析结果、命令、持仓投影，再按 `evidence_class` 验外部事实：`simulation` 臂（H1–H3 的模拟臂与 H4 的模拟臂）只经 #1304 正式模拟入口接纳，须有实际模拟 fill 原件；按本臂声明的 `fault_schedule` 判：H1 两条连续臂、H2 连续参照臂及其他连续臂的计划为空，实测 `fault_trace` 必须为 0 条注入故障；指定恢复／故障臂的计划非空，每一项须实际触发并记录，实测 `fault_trace` 与本臂计划逐项、同序吻合，不得缺报或多报。`experiment` 臂（H4 实验臂及本类 H1 连续双臂、H2 连续臂／恢复臂）和 `production` 臂（本类 H1 连续双臂、H2 连续臂／恢复臂）分别须来自第一节的独立正式入口、按本节第 1 条单独接纳，不经 #1304 夹具；逐臂使用受控场所与外部进程监督器，核实际场所原件回报及外部监督、账户记录与本臂调用的绑定；不要求模拟 fill，严禁模拟 fill、装载历史撮合器或使用会话内模拟故障计划（ADR 0056:54、ADR 0056:59；`rust/src/bin/x_execution_session.rs:73-78`），相应模拟故障字段标不适用。两类 H1 双臂及 H2 连续参照均分别按本类外部验收计划取证：每条连续臂声明空计划且实测 0 故障；H2 的每条恢复臂按非空计划逐项真杀，由外部监督器记录实际触发、退出及正式恢复接续并与计划同序核等；(c) 逐臂核域外请求（本项适用于 `simulation`）按 ADR 0052 裁定二得到 `Unsupported{reason: ModelOrderUnspecified}`，旧臂调用为 0，不让未指定序进入撮合；(d) `theta_backtest`/`replay_compare`/`theta_replay` 仅是组件证据，不计入正式判据。各类 H1/H2 均须核等各臂实际加载的阶段 1 业务 `manifest`、本类输入及冻结 `build_manifest`；非模拟 H2 如丢失已提交外效即 FAIL，不得列为已核证差异。分别按 ADR 0038:204 与 ADR 0038:138 核验。`at14-report/1` 四项全空 diff 的旧记录仍按原格式解读，不作为正式多臂通过凭据。`at14-report/2` 各 H 项以 `unexplained_diff` 取代 `diff_summary` 供判定，H2 另用 `certified_recovery_diff` 如实留档（无则为空）。只有按 ADR 0038 逐项核证的恢复差异可列入后者；未核证或只有声明的仍是未解释差异。专项安全结果独立留档，不得用来抵消未解释差异或替代标准 H2。旧的 `expected/advisory`、`inconclusive`、同进程第二实例恢复、降级、忽略或跳过的测试，一律不计 PASS（#1340 :434/:436）。(a)–(d) 判「跑的是不是正式对象」，H1–H4 判「行为对不对」，两者是不同判断，不是宽严两档。

### 六、不裁的事项与指针

- #1304 关票、#1279 去向、#1320 重型义务：归 TB-11 #1369 / FU-20 #1551（#1323:275；#1340 :378；ADR 0052:310）。
- `dry-run` 存废：转 #1769。
- 图结构风险（ADR 0052:25/:368）：加边 #1769 → #1381，让 #1381 显式等待骨架。#1769 没有 blocker，不会成环，也不碰 ADR 0052:368 拒加的那条 #1523 → #1381。
- chong-traceability.md:50 相对 :3 的基线为真，不改；只在 `:65` 行末补 ADR 0058 指针。

正本落点：docs/adr/0058-replay-shell-mapping-and-legacy-replay-dispositions.md

## 验收清单

- [ ] 文件存在：`test -f docs/adr/0058-replay-shell-mapping-and-legacy-replay-dispositions.md` 退出码 0。
- [ ] 命令：`rg -F 'at14-report/1' docs/adr/0058-replay-shell-mapping-and-legacy-replay-dispositions.md | wc -l` 输出 ≥ 1。
- [ ] 命令：`rg -F 'dry-run' docs/adr/0058-replay-shell-mapping-and-legacy-replay-dispositions.md | wc -l` 输出 ≥ 1（冲突登记在正本内）。
- [ ] 命令：`rg -F '0058-replay-shell-mapping' .chanlun/definitions/chong-traceability.md | wc -l` 输出 ≥ 1。
- [ ] 命令（教义未改，diff 只限 #1550 行）：先取两份输入，`CAND` 为待验发布候选（发布 PR 的 head commit，如 `CAND=$(gh pr view 1821 -R xy7365527-lang/NewChanlun --json headRefOid --jq .headRefOid)`，本地须已 `git fetch origin pull/1821/head`），`BASE` 为它的合前基线 `BASE=$(git merge-base origin/main "$CAND")`。然后 `git diff -U0 "$BASE" "$CAND" -- .chanlun/definitions/chong-traceability.md | rg '^[-+][^-+]' | rg -v '^[-+]\| #1550 \|' | wc -l` 输出 = 0，且 `git diff -U0 "$BASE" "$CAND" -- .chanlun/definitions/chong-traceability.md | rg '^[-+]\| #1550 \|' | wc -l` 输出 = 2，且 `git diff -U0 "$BASE" "$CAND" -- .chanlun/definitions/chong-traceability.md | rg '^@@' | rg -v '^@@ -65 \+65 @@' | wc -l` 输出 = 0（三行头所在 :1-3 无改动）。原决策分支 `decision/1550` 不含指针补丁，不作本项输入。
- [ ] 命令：`rg -n 'MinimalEngine|run_theta_v0_pi|ThetaPiStream|replay_comparator' rust/src/bin/production_session.rs rust/src/bin/x_execution_session.rs | wc -l` 输出 = 0。
- [ ] 票状态：`gh api repos/xy7365527-lang/NewChanlun/issues/1550/comments --paginate --jq '.[].body' | rg -F '#1528' | wc -l` 输出 ≥ 1，且把 `'#1607'` 代入同一命令也输出 ≥ 1（ADR 0052:336 项）。
- [ ] 票状态：`gh issue view 1528 -R xy7365527-lang/NewChanlun --json state --jq .state` 输出 `CLOSED`，且 `gh api repos/xy7365527-lang/NewChanlun/issues/1528/dependencies/blocked_by --jq '[.[]|select(.number==1381)]|length'` 输出 `0`。
- [ ] 命令：`git ls-remote --heads origin codex/issue1528-replay-compare-20261018 | wc -l` 输出 = 0，且 `gh api repos/xy7365527-lang/NewChanlun/issues/1528/comments --paginate --jq '.[].body' | rg -F '0058-replay-shell-mapping' | wc -l` 输出 ≥ 1。
- [ ] 票状态（#1607 去向已登记、未冒充完成）：`gh api repos/xy7365527-lang/NewChanlun/issues/1304/comments --paginate --jq '.[].body' | rg -F '#1607' | wc -l` 输出 ≥ 1，且在影子文件实际删除前 `gh issue view 1607 -R xy7365527-lang/NewChanlun --json state --jq .state` 输出 `OPEN`。
- [ ] 票状态：`gh api repos/xy7365527-lang/NewChanlun/issues/1381/dependencies/blocked_by --jq '[.[]|select(.number==1769)]|length'` 输出 `1`。
- [ ] 票状态：对 N ∈ {1304, 1411, 1413, 1418, 1769}，分别运行 `gh api repos/xy7365527-lang/NewChanlun/issues/N/comments --paginate --jq '.[].body' | rg -F '0058-replay-shell-mapping' | wc -l`，五次输出都 ≥ 1（当前基线都是 0）。
- [ ] 票状态：`gh api repos/xy7365527-lang/NewChanlun/issues/1418/comments --paginate --jq '.[].body' | rg -F 'at14-report/1' | wc -l` 输出 ≥ 1。
- [ ] 票状态：`gh api repos/xy7365527-lang/NewChanlun/issues/1413/comments --paginate --jq '.[].body' | rg -F 'replay_comparator.rs:151' | wc -l` 输出 ≥ 1。
- [ ] 票状态：`gh issue view 1304 -R xy7365527-lang/NewChanlun --json state --jq .state` 输出 `OPEN`，且 `gh issue view 1279 -R xy7365527-lang/NewChanlun --json state --jq .state` 输出 `OPEN`。
- [ ] 票状态：`gh issue view 1550 -R xy7365527-lang/NewChanlun --json state --jq .state` 输出 `CLOSED`（PR 合入后）。
- 下游运行验收（不在本票）：测试 `dual_run_determinism_h1`、`recovery_after_kill_h2`、`seek_no_future_leak_h3`、`asknown_evidence_segregation_h4` 归 #1411/#1418，CI 段归 #1418；文件 `.chanlun/review-results/issue1304-at14-*/at14-report.json` 存在，也归 #1418；#1607 关闭归影子删除那次交付，届时 `test -e rust/src/trading/replay_comparator.rs` 退出码非 0，且 #1607 状态为 `CLOSED`。

## 受影响票与 blocking 边变化

| 票 | 状态 | 处置 | 边变化 |
|---|---|---|---|
| #1550 | OPEN→CLOSED | 本票；发 resolution 和 #1528/#1607 冲突登记评论；关票不等 #1607 关闭 | 现有 blocked-by 1533/1536/1537/1538（都已 closed）、blocking 1366/1369/1551 不改；关票即解锁 |
| #1528 | OPEN→CLOSED | 改题「不实施：与 ADR 0039 冻结影子终态冲突」；需求由 #1411 六面 oracle 承接；在制分支按 delivery-discipline.md:15 先处置 | **删** #1381 → #1528 | （已退役原件。）
| #1607 | OPEN 保持 | 选「退场、不补齐」；在 #1304 记录去向；过渡注释订正转 #1413；影子按终态表第一行实际删除、`:151` 待办与 DevSkim 抑制清除后才关闭 | 无（当前无边） |
| #1769 | OPEN | 承接登记：`dry-run` 与 evidence_class 三值冲突，回放路径只接 `simulation` | **加** #1769 → #1381（#1769 无 blocker，不成环） |
| #1381 | OPEN | 承接：外壳输入 = `production-session-manifest/1` + `history-input-profile/1`（原合同，`evidence_class=simulation`；新版见 :154） | 新增被 #1769 阻塞；原 blocked-by 1364/1353/1481/1443 不动 |
| #1411 | OPEN | 承接：四个具名测试（ADR 0038:88-91）与六面导出；并入 #1528 的需求 | 无 |
| #1418 | OPEN | 承接：`at14-report/1` 旧版解读和 `at14-report/2` 正式多臂 schema、`issue1304-at14-*` 路径、ci.yml `production_session` 段回归锁 | 无（blocked-by #1411 不动） |
| #1413 | OPEN | 承接：`replay_comparator.rs:151` 的 TODO/DevSkim 抑制过渡改为带 #1607 票号的指路注释（不替代 #1607 退场删除） | 无 |
| #1304 | OPEN 保持 | 发承接登记（外壳 seam、终态表、报告路径、#1607 去向；去向登记不等于 #1607 完成）；不关票 | 无（blocked-by #1333 不动） |
| #1366 / #1369 / #1551 | OPEN | 被本票阻塞，本票关闭后解锁；TB-11 消费裁定五的判定口径 | 无新增 |
| #1399 | OPEN | 不动（seek/AsKnown 实施方） | 无 |
| #1368 | OPEN | 接收 Python 外壳逐条去向的指针（ADR 0056:92） | 无 |
| #1523 | OPEN | 不动；不加 #1523 → #1381（ADR 0052:368） | 无 |
| #1279 / #1320 | OPEN | 不动 | 无 |
| #1323 | OPEN | Decisions so far 加一行（T 类 N-1；正本 ADR 0058） | 无 |

不需要开 research/probe 票。

**受影响代码清单**（实施归各承接票，本 ADR 不改码）：
- `rust/src/bin/production_session.rs:26`（`PROFILES` 含 `dry-run`）、`rust/src/bin/x_execution_session.rs:22/:55`（`MODES` 含 `dry-run`）：冲突登记转 #1769。
- `rust/src/trading/replay_comparator.rs:151`（TODO 与 DevSkim 抑制注释）：过渡期改为带 #1607 票号、指向本 ADR 的指路注释，归 #1413；随影子删除而清除，归 #1607 退场。
- `rust/src/bin/replay_compare.rs`、`rust/src/trading/replay.rs`、`rust/src/trading/replay_comparator.rs`、`rust/tests/replay_compare_test.rs`、`scripts/replay_compare.sh`：冻结影子，不改不删，退场按裁定三。
- `.github/workflows/ci.yml:516-523`（`production_session` feature 段）：接入 ADR 0038:88-91 四个具名测试，归 #1411/#1418。

## 授权引用

本条依 #1323 Notes N-1 预授权判定。用户 2026-10-18 原话：「其实很多技术的东西 完全不需要我来做 我完全信任你的判断」。原话记录在 #1323 评论 6261281111（`<!-- notes-N-1-20261019 -->`）；另见 #1323 body :73-74 的 Notes N-1 和 `.sandcastle/docs/graph-engineering.md:90`「授权记录」节。分级评论 6543393815 判为 T，本 ADR 不改判。
