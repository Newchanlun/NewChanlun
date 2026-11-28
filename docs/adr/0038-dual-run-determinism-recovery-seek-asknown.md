> 正本：本文件是双跑确定性、恢复语义、seek 不偷未来、AsKnown 分证协议的教义正本。
> 最后裁定：#1537（2026-10-19）；修订：#1539（2026-11-02，见文末「修订」节）
> 受影响代码清单：见「受影响票与 blocking 边变化」节

## 问题

本票 #1537（FU-15）要求裁决「双跑确定性、恢复、seek 不偷未来、AsKnown 分证」的完整协议。票面列出两项验收：固定输入下双跑全状态等价；恢复/seek/AsKnown 反例通过。当前只有比较维度已列，但独立进程杀停/重启、seek 语义、AsKnown 分证的机制缺。

## 权威依据

1. **图内技术合同权威性**：`.sandcastle/docs/graph-engineering.md:23`【裁决面分级】定义「T 类（技术取舍）：数据结构、接口与 seam、owner 落点、状态机与事件 schema、测试锁、迁移步骤、恢复语义。有权威源或本仓判例可援引。→ 自动裁决」，明确将恢复语义列为 T 类判据。

2. **确定性回放的既有模型**：ADR 0033:12【裁定一】定义「第 t 根 bar 适用集合 S_{t−1}（t−1 收盘时已输出并经准入），bar t 的外效构成批 B_t，批内各重独立判定，`intra_batch_order: Unknown`」，v1 确定性标注 `seed: none`。

3. **owner 与写权分离**：ADR 0027:23【裁定一标题】定义「两个域各有一个 owner，所有权互不重叠」，ADR 0027:25-28【裁定一表格】将结构判定域与重操作程序的所有权明确分列。

4. **分档事实不回填**：`CONTEXT.md:435`【阶段事件史/扩量资格】定义「`TStage` latch 只投影 campaign 内达标事实史（AsKnown 不回填）；扩量资格由唯一谓词按当前真实成本 K 与已退本金计算，latch 不得作其输入」。

5. **恢复路径不偷未来**：ADR 0033:14【裁定一】援引 ADR 0018 裁定四「撤单不得用预算到期 bar」（锚 `049-第49课.md:62`【正文】「其后，中枢已经完成就无所谓中枢震荡了」），在多重上的形式即前沿规则。

6. **历史模拟与真实环境同核**：ADR 0027:44【裁定三标题】与 ADR 0027:46-47【裁定三正文】定义「历史回放、paper 与 live 必须共用同一个结构判定域实现和同一个重操作程序实现；环境差异只允许落在行情、撮合和场所 adapter」。

7. **场所 profile 版本化证据射程**：ADR 0028:13【裁定一表格】定义 profile 字段含 `environment`、`execution_form`、`evidence_class`、`credential_scope`，「任一字段变更即新版本；`environment` 与 `execution_form` 不得在版本内切换」。

## 候选

### 候选 A：固定输入下全状态确定性 + 幂等恢复 + AsKnown latch

1. **双跑确定性协议**：固定（input bar 序列，policy 版本，model id/revision，seed，launcher scheduler）五元组，同步在所有检查点比较六项全状态（S 结构快照与变化，各重 B 账与 TStage latch，E 责任与准入历史，订单/成交原件，物理持仓，外效历史）；批内顺序未知不作比较面。
2. **恢复与 seek 语义**：seek(t) 取 S/B/E 最后不晚于 t 的快照，从该快照重放至 t，`as_of` 输出只含 ≤t 的事实；seek 不拉未来数据，不改写 ≤t 的已持久事实，不提前触发 >t 的阶段转换。杀停后恢复按最后持久 checkpoint 重放。
3. **AsKnown 分证机制**：TStage latch（降成本闸、退本金闸、增股闸）只投影 campaign 内达标事实，存储值为「首次达标的 bar 索引+证据指纹」，后续 bar 不回填；回放/恢复时 latch 值按原 campaign 还原，不用当前成本重算；profile 证据类（simulation/experiment/production）进 schema，分证不交叉引用。

### 候选 B：弱确定性 + 可选快照策略

1. 双跑只比较端态（最后一 bar 的六项全状态），中间快照可选取；批内顺序明确排序（by priority/资金剩余/操作级别），以换取单线程确定性。
2. 恢复时允许用当前政策重算 TStage latch，以兼容政策热更新；seek 可看到未来数据做「追溯修订」。
3. AsKnown 只作标签，不作门；回放可用更新的阈值重判历史。

## 裁定

采纳候选 A。双跑确定性、恢复语义、seek 不偷未来、AsKnown 分证是图内技术合同（graph-engineering.md 明文列举「恢复语义」与「状态机」为 T 类），本票有权援引 #799/#804 判据、决策地图 FU-11/14 前置定义及 ADR 0027/0033/0028 已裁的 owner、模型与 profile 条款裁定技术协议。

正本落点：docs/adr/0038-dual-run-determinism-recovery-seek-asknown.md

### 一、双跑确定性协议

固定五元组（input, policy_version, model_id/revision, seed, scheduler）下，两次独立运行在每个 checkpoint 的全状态必须逐位等价。全状态六面：

1. S 结构快照（Classification 全部级别的结构对象、修订链、撤回记录）；
2. 各重 B 账（Voice、TStage latch 值与转换历史、筹码、毛账、cost_remaining）；
3. E 责任（共同占用、在途订单、最大责任保留）；
4. 订单/成交原件（epoch、身份、前后状态、cause 链）；
5. 物理持仓（场所回报与内部投影对账）；
6. 外效历史（已发送命令、回报、更正、bust 的完整 journal）。

批内顺序声明为 `Unknown`（ADR 0033 裁定一），不作比较维度；checkpoint 取每 bar 收盘后、下一 bar 开盘前，不取 bar 内中间态。v1 `seed: none` 确定性；引入随机化时另开版本。

### 二、恢复与 seek 语义

**恢复**：launcher 启动时检测上次 checkpoint，从该点加载六面快照并重放至当前 bar；杀停等同未完成 bar 的全部外效未发生，S/B/E 回退到上一 checkpoint。

**seek(t) 语义**：
1. 取 S/B/E 最后不晚于 t 的快照；
2. 从该快照向前重放至 t 的收盘；
3. `as_of=t` 输出只含索引 ≤t 的事实，不拉 >t 的未来数据；
4. TStage latch 值按原 campaign 的达标历史还原，不用 seek 时的当前成本重算；
5. 不改写 ≤t 的已持久事实，不提前触发 >t 的阶段转换。

**不偷未来**：seek/恢复路径不得利用当下已知而 t 时刻未知的信息（阶段达标、policy 版本更新、后续成交）改写 ≤t 的决策或状态；这是 ADR 0033 裁定一「前沿规则」在时间轴上的不变式。

### 三、AsKnown 分证机制

1. **TStage latch 只投影 campaign 内达标事实**（CONTEXT.md:435）：latch 存储「首次达标 bar 索引 + 证据指纹（成本/频率/速率下界的原始数值）」，后续 bar 不回填，恢复/seek 时按原 campaign 还原该值；
2. **profile 证据类进 schema**：`evidence_class ∈ {simulation, experiment, production}` 作为 profile 版本字段（ADR 0028 裁定一），实验证据不得读为生产有效，simulation 产出不进 TStage 触闸计数；
3. **分证不交叉引用**：回放验证用的 `simulation` profile 不共享 `experiment`/`production` 的 latch 状态，各自独立累计；同一历史窗口在不同 profile 下可有不同 TStage；
4. **政策版本不回退覆盖**：历史 bar 的 latch 值与当时适用的 policy 版本绑定，后续政策更新不追溯修改历史 latch，新 campaign 从新版本起算。

### 四、验收 oracle 与反例机制

1. **H1 确定性对拍**：同一输入五元组在两个独立进程跑至同一 t，diff 六面快照，逐字段 assert 等值；
2. **H2 杀停恢复**：t=1000 时 SIGKILL，重启从最后 checkpoint（如 t=950）恢复并续至 t=1050，六面快照与未杀停的连续运行在 t=1050 相同；
3. **H3 seek 不偷未来**：seek(800) 后 `as_of=800` 输出不含 bar>800 的任何事实；TStage latch 值等于原运行在 t=800 的值，不等于 seek 时的当前成本重算值；
4. **H4 AsKnown 分证**：同一历史窗口分别以 `simulation` 与 `experiment` profile 跑，latch 触发 bar 可不同，各自独立，`simulation` 闸门通过不自动使 `experiment` 通过；
5. **反例通过判据**：任一 H1–H4 的 diff 非空 ⟹ FAIL 并留档，说明违反确定性/恢复/seek/分证之一；四项全空 ⟹ PASS。

## 验收清单

- [ ] `cargo test dual_run_determinism_h1` 通过（同输入双跑六面逐位相同）
- [ ] `cargo test recovery_after_kill_h2` 通过（杀停恢复后续接与连续运行等价）
- [ ] `cargo test seek_no_future_leak_h3` 通过（seek(t) 输出不含 >t 事实，latch 值按原 campaign）
- [ ] `cargo test asknown_evidence_segregation_h4` 通过（simulation/experiment 分证独立）
- [ ] 文件存在 `docs/adr/0038-dual-run-determinism-recovery-seek-asknown.md`
- [ ] TB-07 实施票（#1381/1399/1411/1418）引用本 ADR 的确定性协议
- [ ] TB-11 整图验收包含 H1–H4 四项 oracle 的实际运行证据

## 受影响票与 blocking 边变化

**受影响票**：
- #1534（FU-11，事件 schema 须含 epoch、policy/model hash、前后状态以支持恢复）
- #1536（FU-14，完整历史 profile 须含 model_id/revision、seed、scheduler）
- #1381/1399/1411/1418（TB-07，历史双跑实现须实装 H1–H4 四项 oracle）
- #1387（TB-11，整图验收须核 H1–H4 证据）
- #1340（SPEC，C10.3/AT-14/AT-17 恢复与双跑验收引用本 ADR）

**blocking 边变化**：
- 新增：本票 #1537 blocks #1381（TB-07-A 双跑实现依赖确定性协议）
- 新增：本票 #1537 blocks #1387（TB-11 整图验收依赖 H1–H4 oracle 定义）
- 保持：#1534（FU-11）blocks #1537（依赖既存）
- 保持：#1536（FU-14）blocks #1537（依赖既存）

## 授权引用

本条依 #1323 Notes N-1 预授权判定。用户 2026-10-18 原话：「其实很多技术的东西 完全不需要我来做 我完全信任你的判断」。双跑确定性、恢复语义、seek 不偷未来、AsKnown 分证均属图内技术合同（`.sandcastle/docs/graph-engineering.md:23` 明文列举「恢复语义」与「状态机」为 T 类），本裁决援引 #799/#804 收敛通则、决策地图 FU-11/14 前置定义、ADR 0027（owner）/0033（bar 批模型）/0028（profile 分证）已裁条款，在技术取舍权限内裁定。

## 引用自证

| 引用 | 核实命令 | 结果摘要 |
|---|---|---|
| `.sandcastle/docs/graph-engineering.md:23` | `sed -n '23p' .sandcastle/docs/graph-engineering.md` | 第 23 行：「- **T 类（技术取舍）**：数据结构、接口与 seam、owner 落点、状态机与事件 schema、测试锁、迁移步骤、恢复语义。有权威源或本仓判例可援引。→ 自动裁决。」 |
| ADR 0033:12【裁定一】 | `sed -n '12p' docs/adr/0033-history-simulation-bar-batch-model.md` | 第 12 行：「模型 id `history-sim/bar-batch-known-frontier/1`。第 t 根 bar 适用集合 `S_{t−1}`（t−1 收盘时已输出并经 RD-11 准入）；bar t 的外效构成批 `B_t`；批内各重订单各自独立对 OHLC 判定（严格穿越、开盘取优），互不排序、互不占用对方资金，`intra_batch_order: Unknown`」 |
| ADR 0027:23【裁定一标题】 | `sed -n '23p' docs/adr/0027-classification-chong-operating-program-ownership.md` | 第 23 行：「### 一、两个域各有一个 owner，所有权互不重叠」 |
| ADR 0027:25-28【裁定一表格】 | `sed -n '25,28p' docs/adr/0027-classification-chong-operating-program-ownership.md` | 第 25-28 行：表格分两行，结构判定域拥有 Classification，重操作程序拥有 TStage/Voice/筹码/毛账/交易意图 |
| `CONTEXT.md:435` | `sed -n '435p' CONTEXT.md` | 第 435 行：「**阶段事件史 / 扩量资格**（同上，裁定三）:`TStage` latch 只投影 campaign 内达标事件史（AsKnown 不回填）」 |
| ADR 0033:14【裁定一】| `sed -n '14p' docs/adr/0033-history-simulation-bar-batch-model.md` | 第 14 行含教义依据援引链，指向 ADR 0018 裁定四「撤单不得用预算到期 bar」与 `049-第49课.md:62` |
| ADR 0027:44【裁定三标题】 | `sed -n '44p' docs/adr/0027-classification-chong-operating-program-ownership.md` | 第 44 行：「### 三、历史、paper 与 live 共用两个核心 owner」 |
| ADR 0027:46-47【裁定三正文】 | `sed -n '46,47p' docs/adr/0027-classification-chong-operating-program-ownership.md` | 第 46-47 行：「历史回放、paper 与 live 必须共用同一个结构判定域实现和同一个重操作程序实现。不得为任一运行环境保留特有的结构判定、重状态推进或交易决策程序。」 |
| ADR 0028:13【裁定一表格】| `rg -n "evidence_class" docs/adr/0028-first-capability-verification-profile.md` | 第 13 行起 profile schema 表含 `environment`、`execution_form`、`evidence_class`、`credential_scope` 四字段 |
| `049-第49课.md:62` | `sed -n '62p' docs/chanlun/text/blog/049-第49课.md` | 第 62 行：「其后，中枢已经完成就无所谓中枢震荡了」 |

## 修订（#1539，恢复语义按证据类分述，2026-11-02）

（append-only：裁定一至四与验收清单原文不改，本节为现行修订。依据 #1539 P 类裁定稿，用户 2026-11-02 批复（[批复评论](https://github.com/xy7365527-lang/NewChanlun/issues/1539#issuecomment-6564138279)）；草稿、考古与审查原件：首两轮在 `/Volumes/AgentStorage/decisions/1539/`，其后依次为 `/Volumes/AgentStorage/fu17-repair40r/`、`/Volumes/AgentStorage/fu17-review40y/`、`/Volumes/AgentStorage/fu17-repair41f/`、`/Volumes/AgentStorage/fu17-review41k/`、`/Volumes/AgentStorage/fu17-publish41p/`（获批版本）；本仓存档 `.chanlun/review-results/issue1539-decision-20261102/`。）

**原因**：裁定二「恢复」条（:60）含两句。前句「检测上次 checkpoint、加载六面快照并重放至当前 bar」对三种证据类都成立，ADR 0051 裁定三（:274）即据此定恢复幂等。后句「杀停等同未完成 bar 的全部外效未发生，S/B/E 回退到上一 checkpoint」的前提只在 simulation 成立。experiment/production 下 checkpoint 之后可能已有真实回报和可能已发出的调用，按后句回退与 #1340 C07.6、C09.8、C09.9、AT-13 及 ADR 0030 裁定五相反。ADR 0039 把本条写进正式 launcher 启动序列（:27、:147、:289），故在本文件修订。

1. **通用（三种证据类）。** 恢复＝从最后一个 checkpoint 加载六面快照，再按持久日志重放。幂等判据为 ADR 0051:275-276 的 (a)(b)，任一不成立报 `StorageUnavailable` 并停写。任何证据类下恢复都不删除 append-only 真相行（ADR 0051:310）。
2. **simulation。** :60 后句照旧：未完成 bar 的外效视为未发生，S/B/E 工作态回到 checkpoint 快照，由受控撮合按同一五元组重跑该 bar。重跑产出与已持久行同 `fact_key` 同内容，按 (a) 返回原 application、不新增行；不一致即报 `StorageUnavailable`。
3. **experiment / production。** 不适用 :60 后句。重放持久日志直至最后提交：checkpoint 之后已 Recorded 的 E 事实与 Pending、已 Applied 的 Bᵢ 应用、X 已持久的 OwnAttempt/MayHaveCalled 与观测记录全部保留，不回到旧状态（#1340 C09.9）。恢复后先只读对账在途订单，外部未知按最大责任保留、不伪造终态（ADR 0030:48）；MayHaveCalled 保留最大责任、不自动重发（C07.6）；X 重启或换代先确认旧发送者已退出（C09.8）。
4. **验收。** H1/H2（:80、:81、:89）判据与射程不变：照 ADR 0056:63 裁定七 (a)，三种证据类的同模式会话都在固定完整输入（输入及修订、政策/模型、时钟、种子、数值语义、故障与调度轨迹，#1340 C10.4；experiment/production 的场所侧用受控场所夹具）下验 H2，各证据类以本节第 2、3 条各自的恢复方法满足它。#1340 AT-13「回退保留所有已经发生的外效」与 C07.6 不重发是附加约束，不替代六面 H2。恢复幂等另按 ADR 0051 裁定三 (a)(b)。本修订不增删验收项。
5. seek（:62-67）、不偷未来（:69）与裁定一、三、四不变。

## 修订（#2127，部署位置与双跑身份）

### 一、把账本身份和部署位置分开

同一份档案放在不同目录，应能查到同一笔账，也能验证同一条提交根链。主机本地的运行目录、`state_dir`、库和锁路径、Unix socket 路径、Voice 证据文件和 cap 签署原件的本机路径，都是**部署位置**；不构成事实、权威来源或会话身份。新格式不得把它们放进 E/B 账本原件、图像、提交根、回执或其传递依赖，也不得把它们放进 simulation X 的业务元数据。摘要、嵌入证明、原始见证字符串中间接带入也算带入。部署记录可以留绝对路径，但有独立的版本、校验和保存边界，不充当账本事实或业务根输入。

会话、代际、域、来源、模型、授权与实际外效仍按原语义绑定。本机 Unix socket 路径不同于 ADR 0028 的**场所 endpoint**，也不同于确认写权、代际、因果或权限的任何标识。路径可以决定一次启动能否合法提供服务；不进根并不放宽 ADR 0039 的单写者与代际 gate 或 ADR 0059 的布局拒绝，也不授权迁库、换端点或接管旧端点。原址续服责任由 #2079 裁定，权威升代由 #2129 裁定。

### 二、新格式在写入前固定可验证身份

1. **E/B。** 分别解析封闭、版本化的业务清单和部署清单。业务清单仍承诺政策、书账及资源合同、权威和来源、时钟/故障轨迹等原判据所需字段；业务 `manifest_hash` 只绑定业务清单。各 E/B 库在 `init` 取锁并校验布局后，与业务版本和创世提交同事务登记独立的部署版本和指纹。指纹按该部署版本绑定获准部署清单的规范字节，至少包括各域的库、锁、Unix socket 的规范路径与角色对应。该登记是库内启动元数据，不进业务表比较、图像、根、回执或跨域证明；验收另核登记的格式、值及实际路径。

   新库 `recover` 与任何 `serve` 在升代、业务写入或监听之前，须把当前配置经相同规则解析所得的部署指纹，与**该库首写的持久登记**核等，同时核业务版本及 `manifest_hash`。只验证新清单与其自报摘要相符不够；缺登记、未知版本、混合写合约或不符即拒，不补登或重绑，既有布局、锁与端点门照常执行。离线只读核证用归档的部署记录核其登记，无须重开原址。历史同名 `manifest_hash` 仍按原整份清单算法读。E/B 仍按规范图像、域、会话、会话代际、提交序号、前根和提交时刻算原根，跨域证明与回执只认实际所引原根。
2. **Voice。** 新版 bundle 的 artifact 条目为 `{name, sha256, bytes}`，`name` 是 bundle 内唯一逻辑角色，不是路径；独评仍覆盖整个 bundle 的精确字节、相同有序条目及全部唯一 `evidence_id`，其精确字节摘要与 bundle 摘要由受信业务清单预先固定。保留原有的 authority、标的、重、载体/γ、开局事实与分配、来源映射及 AsKnown 时点校验。部署解析器可供给文件或内容库位置；产品按逻辑角色和内容地址取得限定长度的原件，验证长度与 SHA-256 才接纳，缺项、换件、错独评均失败。B 须先按内容地址持久保存新版 bundle、独评的精确字节和独评覆盖的全部 artifact，再从持久存储读回并核验完整闭包。闭包持久可读且核验通过是 `BindVoice` 提交引用、根与回执的硬前置；闭包未齐、不可读、核验失败或此前中断，均无该次绑定提交、新根或回执。已提交引用所需闭包必须持续可读，使 B、依赖该证据的跨域证明消费者与离线验证器在原目录不可见时仍能按原件核证。部署解析器不能更换受信摘要、独评或原件归属。旧 `/1` bundle/独评里的路径已受字节摘要约束，不能删改、重签冒充旧证据或当成新版输入。
3. **simulation X。** 新版业务 `authority_profile` 持久保存模型、会话及代际、X 身份、事实来源、E/S 权威身份及代、信封版本/producer/namespace、条件清单与资源界；`socket`、`e.socket`、`s.socket` 只在部署清单。受准部署映射将本地路径定到唯一域；同一部署的重新打开仍按冻结位置和现有单写者、布局、回复身份、代际、因果门核对，不接受只换一个 profile 值就把旧库指向另一端点。路径冻结从混合 profile 移到部署边界，权威冻结和事实单源校验留在业务边界。公开权威、启动审计和离线查账按各自边界取数据；不以影子或回放数据冒充 X 原事实，也不把业务 profile 的相等当作迁址许可。

   X 建库时在同一事务登记业务合同和独立的部署版本/指纹。后者保存在本 X 库的部署启动元数据，按获准部署清单绑定 X 库、锁及 `socket`、`e.socket`、`s.socket` 的规范路径与角色。该元数据逐臂单独核验，不进入 `authority_profile`、业务原件或业务全表对拍。重开须先对首写登记核当前部署，不以新清单自洽或对端回复身份代替；缺项或不匹配时在升代、监听和任何权威交换前拒绝，#2129 的权威升代也不更新部署登记。正式 launcher 还须在首次装配时把会话及代、部署版本／指纹和各域库角色登记到独立于 X 库的持久部署记录，且在首次开放服务前完成；正式续服按 :268 先核这份库外登记和同批存活域证据。库外登记不能替代重开时对 X 库内原登记的校验。

   冻结的是创世绑定和每次交换实际使用的绑定。E/S 恢复升代后的活体接续，以 [#2129（ADR 0073）](https://github.com/Newchanlun/NewChanlun/issues/2129) 的具名恢复原回执核验与持久续接已交付为前置：正式 launcher 对同一域库核验当前 `current-recovery` 原回执，确认对端已按获准代启动，X 核旧→新连续关系并原子追加 `x-authority-binding/1`，才开放新交换。只更新恢复域的当前目标代，不改创世 profile、X 自身代、E 的 `authorized_sources` 或原命令；缺证据、旧代或手填新代均不放行。

   历史接纳、S 执行与占有证据按发生时记录的绑定序号和原纪元核验，原请求、回执、时刻和因果引用逐字节不变。新 `QueryReleasedExact` 只按当前获准 E 代发出并核应答信封。新应答不是重签的原回执，也不授予 S 执行资格或新的调用权。S 的历史证据和当前查询按同一原则分开。

   **新版 E 查询用 `x-exact-authority/2`。** `QueryReleasedExact` 保留 `/1` 请求字段和十二个回复字段，`protocol` 改为 `x-exact-authority/2`，回复必带 `release_origin` 和 `release_evidence`。`ReleasedExact` 时，`authority_epoch` 是当前应答代，`receipt_id` 与 `commit_ns` 分别是原交付回执身份与提交时刻，`release_origin` 为 `{writer_epoch, cut}`；其中 `writer_epoch` 沿用原请求的正整数文本，`cut` 是原回执的 `{domain_id, commit_seq, root_hash}`。E 在同一只读切面按命令身份和内容查回实际 `ReleaseExact` 原件及持久 `ReleasedExactReceipt`，从原提交请求的 `writer_epoch` 取原交付代，从原回执取 cut，并核原序号、时刻和回执绑定；不得用当前 writer 或当前 cut 补值。`release_evidence` 携带 :170 所定原交付凭据，由 E 在同一切面从实际持久提交构造；查到已交付却缺原件或原证明时拒绝核证，不答 `NoRecord`。`NoRecord` 和 `Unsupported` 的两字段均为 `null`，不接纳。

   X 在接纳前核 `/2` 实际应答与当前绑定，并核命令和摘要、`release_origin` 的 E 域、合法原切面、原交付代在同一 E 的已核绑定链内且不晚于应答代。缺项或不一致不接纳，`release_evidence` 也须同该原交付相符。X 将本次查询绑定序号、规范请求和应答（含原交付凭据）与交付因果引用同事务持久化；该引用绑定命令摘要、原回执 ID、原交付纪元、原 cut 和原提交时刻。其中 `causal_refs` 的交付 `authority_epoch` 和 `release_cut` 分别取 `release_origin.writer_epoch` 和 `release_origin.cut`。恢复和 `QueryCommand` 从此持久引用核验与读回，不能从当前 profile 填入原交付代或要求外部验收器补证。

   **E 交付的首次获知同时受两条时线约束。** X 按绑定序号持久保存生效时刻证据：创世用获准初始生效记录；续接用受信调度器按共同逻辑时钟记录的实际启用时点。具名恢复回执的 `recover_ns` 只是这个时点的下界，不能代替实际生效时刻。接纳与离线重验须先核原读数的来源、时间域与启动前冻结的共同坐标或映射（组件见 :253），再以本次查询实际使用的绑定，在该坐标上核 `first_known_ns ≥ max(原交付 commit_ns, 该绑定生效时刻)` 及原有相位次序。保留各自原读数；共同域或映射标识不符、缺少可核证据或 X 前沿过早均不接纳，即使原整数相等也不能排序。不得把 `first_known_ns` 改写为下限，或用最新绑定重标历史。

   **新版 S 先核 E 原交付，再分开核原申请、队列、提交和应答。** `RequestConditionalExecution` 和 `QueryExecuteCommitted` 在 `x-exact-authority/2` 保留既有字段；请求新增必有的 `release_evidence`，回复新增必有的 `execution_origin`。`rust/src/history_simulation/runtime.rs:476` 原先只传 `release_receipt_id`；`rust/src/economic_session/finance.rs:705` 可用财务版本、操作和命令 ID 预计算该 ID，不证明已提交。X 两种请求都携带已持久化的同一 E 原交付凭据，同时绑定会话及代、E 身份、原命令及摘要、`release_receipt_id`、E 原提交代（`writer_epoch`）、原 `cut` 与原回执精确字节（或其承诺摘要）。S 在接纳入队或查回结果前，用本地已核的 E 权威证据验明原 `ReleaseExact` 提交及原回执绑定，逐项核等；不得信任请求方自报、只核 ID，或用 E 当前代／当前 cut 补原值。缺证或不符均拒绝。共同信封的生产者与纪元、外层 `authority_epoch` 按本次应答所用的当前获准 S 绑定核验。对已持久的 `ExecuteCommitted`、`Denied` 或 `Aborted`，`execution_origin` 为 `{request_ref, queue_id, writer_epoch, receipt}`。`request_ref` 绑定原资格申请的消息 ID、规范请求摘要与原请求的 S 目标代，X 核它等于发送前持久记录的原申请及当时 S 绑定；`queue_id` 是 S 为该命令与原交付回执唯一持久接纳的队列项，恢复保留原项及其 FIFO 位置，不重新入队。

   持久入队后，`RequestConditionalExecution` 以 `Undecided` 确认入队，返回持久就绪身份；若原项已有终态则只查回原结果。`QueryExecuteCommitted` 在同一只读切面区分：已持久入队、未提交终态为 `Undecided`，`execution_origin` 携原申请引用 `request_ref` 和原 `queue_id`，其 `writer_epoch`、`receipt` 及外层 `receipt_id`、`commit_ns` 为 `null`；只有权威切面确证原申请从未入队、无原结果才答 `NoRecord`，`execution_origin`、`receipt_id`、`commit_ns` 为 `null`。X 发出每次只读查询前，须在同一会话及代的持久 X 身份下先分配并提交严格单调递增的 `query_seq`（正整数文本），同时记录该次规范请求及实际查用的 S 绑定序号；X 重启、写者升代及更换 S 绑定都不重置，重查（含超时重试）另取新号。该序号进入查询的规范请求和 S 的规范回复负载，只区分交换，不改变原资格申请的业务身份、消息或原队列项。S 须在读取队列和终态的同一只读事务内生成权威 `query_frontier`，写入每条权威查询回复的规范负载，含所读 S 切面的可核验标识，覆盖该切面的持久入队与裁决前沿。同一应答代内不同切面必须可区分，不能只用应答代、应答时间或请求身份充作切面。在线接纳与离线重验均以发出前的当次 X 持久记录为准，严格核回复绑定的 `query_seq` 与该记录精确相等，核共同信封的原请求引用及回复负载承诺；不可从回复倒推预期序号或改配查询。X 随该次查询记录归档该前沿和规范回复；在线与离线均按 S 持久证据核前沿对应的切面与结果。查询前沿与终态原提交 `cut` 分开，不能互代；`NoRecord` 和 `Undecided` 不得填占位 `commit_ns` 或 `receipt_id`。已持久裁决的状态穷举为 `ExecuteCommitted`、`Denied`、`Aborted`。终态的 `receipt` 是原决策代在该队列项首次提交时持久化的不可变终态回执，绑定 `queue_id`、原会话及代、S 身份、原命令及摘要、E 原交付回执、实际终态、S 的原提交 cut、时刻与提交代；`Denied`／`Aborted` 还须带原提交持久化的拒绝原因。现有十二字段形状见 `rust/src/economic_session/exact_command.rs:420`（E 侧构造器），不足以核证 S 的原代、cut 和原因。`writer_epoch` 必须与原回执所证的获准 S 写者代相符；外层 `receipt_id`、`commit_ns` 与原回执相符。按 SPEC C09.5–7，S₁ 入队、S₂ 在原项合法稳定点首次提交时，申请代为 1、提交代为 2；X 核连续恢复和原队列因果，不把提交代改为申请代或应答代。S 在同一只读切面核原申请、入队记录与终态回执，逐字节查回原回执，不重签、不重新判定。X 分开留存本次查询及绑定和原申请／队列／终态证据，核原命令与 E 交付回执；只有 `ExecuteCommitted` 才按 `eligibility_ref` 和时序门核执行资格。持久拒绝不授予执行资格或调用权。`Undecided` 与 `NoRecord` 均不触发重发、重判、责任释放或提前授予／拒绝调用权，不得覆盖已核的原项或终态；`Unknown`、`Unavailable` 是查询观察失败（按 SPEC C07.7 保留 `last_known`、权威域及查询前沿），认证、传输或证据失败也不得当作 `NoRecord` 或任何 S 裁决。新版会话首写绑定 E/S 各自查询版本；旧 `/1` 仍按原格式核验，不混写或把失败的 `/2` 降为 `/1`。

   **X 的调用占有和原批结案均不得早于实际获知 S 裁决。** X 以首次实际收到并核证终态回执时的逻辑读数记 `first_known_ns`，保存该次交换、绑定序号和实际生效时刻证据；后来重查不得重标已持久化的首次获知。在线及离线重验先按 :168 核同域或冻结映射。对每一个影响原批结案的 `ExecuteCommitted`、`Denied` 或 `Aborted`，在写批结果、清除 `pending_batch`／`pending_epoch` 或推进 bar 前沿前，须独立核原批结案逻辑边界 ≥ `first_known_ns` ≥ max(S 原提交时刻, 首次获知所用 S 绑定的实际生效时刻)，且同 bar 也须先获知后结案。执行资格与调用占有另核 `claimed_ns ≥ first_known_ns` 和同 bar 的相位次序，其中 `claimed_ns` 取原批。任一终态缺证或迟于原批时，保留原批 `pending`、已提交前沿及责任；查回的真实原件可单独归档，但不得用作原批结案依据，过早的资格证据也不得推进到 `ExecutionReady` 或授予调用权。不回填获知时点，不改原提交或原批时间，不记为 H2 已推进。

4. **FIN cap 激活与精确交付。** 新格式首版登记单一受控写合同 `tb03b-finance/6`，只配套本节新版清单和非内容型 E/B 域。它以 `economic-session/1` 上的 FIN/5 财务语义为底座，保留 `MakeDispatchable`、`ReleaseExact`、`QueryCommand`，并使用上文 `x-exact-authority/2` 的 `QueryReleasedExact`；同时承接 FIN/3、/4 共有的 cap 激活与原鉴权规则，不并入 FIN/4 独有的内容域接口。选用 `/6` 的受控会话在 E 与所有 Bᵢ 首写时统一绑定该版，财务输入、业务图像和恢复均按 `/6` 核验，既有 `/1`–`/5` 边界不变。新旧组合在初始化及打开时先校持久版本，写入口拒绝旧请求形状、未知字段和混合版本。

   `ActivateCapPolicy` 的业务请求中，`policy_record` 只接受 `{sha256}`，角色固定为「cap 签署原件」。部署清单以该角色和已承诺摘要解析唯一位置；调用方直接生成并按新合同鉴权无路径请求；路径不进入消息、payload 摘要、图像或证明。不得接收旧 `{path, sha256}` 再删字段、重算请求摘要。

   **签署原件读取受真实期限约束。** `/6` 虽是非内容型域，新激活也须在打开原件前按冻结资源与请求响应期限确定同一个单调时钟绝对截止点，覆盖打开、文件类型核验、有界读取、校验，直到实际 `COMMIT` 前复核。`TestOnly` 业务时钟不能充当此期限。打开本身不得等待 FIFO 写端，例如用 `O_NONBLOCK` 打开，并在已打开的描述符上核普通文件后才读取；路径预检不能替代这道门。无法保证在截止前停止等待的本机 I/O 不得在 E 写服务线程上直跑；须隔离且可在截止时停止等待、丢弃迟到结果及回收配额，否则该读取部署不准入。非普通文件、读取失败或超时均不提交；若在提交准入时已越限，回滚尚未提交的写入，且不得阻塞 E 处理后续请求。

   新激活仍在原 E 写者锁和当前纪元下，按原 UTF-8、字节上限和上述期限门读取精确签署字节，先核 SHA-256，再照原判据验证签署记录类型、签署者和签署引用、资金 profile/政策/币种/量纲、版本及所取代版本、金额、有效期和签署时点；在同一提交原子点核现有责任和现行 cap 版本。FIN `/6` 的在线提交和离线重验均从已核对的原签署见证取 `authorized_at_ns` 纳入 `knowledge_floor`，硬核 `authorized_at_ns <= first_known_ns <= commit_ns`；获知时点取 E 的实际记录，不得以签署或提交时刻补值。任一界不满足均拒绝，在线不产生消息、回执、cap 或新根。签署引用是业务证据引用，不能用本机定位代替。错件、缺件、越权、过期或责任不符不提交消息、回执、cap 或新根。原始签署字节随 `witness.cap_policy_raw` 保留，与无路径的请求、E 历史和回执原子提交；后续跨域引用、审计重放与离线核验用持久原件及原摘要，不回读部署路径。已提交的同身份同内容重送查回原回执、不同内容仍拒；不得因原文件移动而否定或重发已提交激活。受控 FIN `/6` 仍只用于 `TestOnly` 组件，不能提供正式 `logical-bar/1` 的 E 交付；不新增可签人、真实资金权限或额度。旧 FIN/3、/4 仍用旧请求和原签署字节验旧图像、根与回执，原址续服按旧合同。

   `/6` 的 `Reserve` 在 E 同一事务按当时生效的 cap 版本、金额、有效期和全量责任决定准入，留存实际使用的 cap 记录。`ReleaseExact` 在提交原子点从真实前切面重核当时生效的 cap：其 `valid_through_ns` **替换**旧的创世 cap 期限门，不叠加，也不回退。签署激活取代旧版本的金额和有效期；过期的旧版本无否决权，仍有效的旧版本也不能救济已过期的现行版。全量责任仍须在现行 cap 内且原 grant 责任完整；冻结能力及其独立有效期、Pending、目标代际和条件清单等原交付门照常核验，激活不延长这些前件、不改旧 grant 或已交付命令、不释放既存责任。验收以 E 的激活原件和回执、`Reserve` 记录及 `ReleaseExact` 前后原切面核证；X 按新版查询核原交付，再走 S 条件核验和唯一调用边，不重判 cap。

   **各步使用同一 E 权威来源的现行 cap 期限。** `/6` 的 `PrepareDecision` 不沿用 `rust/src/economic_session/finance.rs:1170` 的创世 `policy.valid_through_ns` 门：B 在授信前只读核证 E 当前权威切面上的生效 cap，把该切面及 cap 证据随 `Prepared` 持久保存，不要求先有 grant。在线与离线均将该证明纳入 `knowledge_floor`，核 `B.first_known_ns >= max(E.current_commit_ns, E.current_epoch_at_ns)`；按 :168 核同一时间域或冻结映射后才比较，不回填获知时刻。另以 B 的拟提交时刻核该 cap 期限。缺证、获知早于下限或过期均不产生 `Prepared`、本地权利锁或回执。`Reserve` 按 :184 在 E 事务内重核现行 cap，不借用准备时的旧切面。B 的 `CommitDecision` 以实际获知且已核证的 E grant 证明之当前权威切面确定该切面的生效 cap，以 B 的拟提交时刻核该 cap 期限与独立能力期限；`Reserve` 留存的 cap 仅作历史证据。E 的 `MakeDispatchable` 在 E 自己的事务前切面取当时生效 cap，以当次拟提交时刻再核两项期限。已被替代的创世版期限不参与任一步；`CommitDecision`、`MakeDispatchable` 缺任一证据或任一项到期后即拒绝，不新增状态或回执，也不清除原 grant 责任。B 的证明只覆盖它实际核到的切面，不替代 E 后续操作的实时门。

   **能力期限来自独立证据。** `/6` 的获准 TestOnly 财务原件必含封闭 `capability_evidence` 记录 `{evidence_id, capability_id, capability_valid_through_ns}`。验收方从经批准的组件能力夹具取得该记录，在冻结财务输入时纳入原件；激活方与交付请求不得提供或修改它。`capability_id` 必须与同份原件的 `policy.capability_id` 相符；期限是该会话冻结时间域中的非负整数文本。首写前校验证据形状、身份和期限，随 `finance.input_sha256` 承诺的财务原件业务字节绑定，打开和审计仍核该登记与原件。缺证、错绑或不可核即拒，不能从 `policy.valid_through_ns`、cap 版本或当前配置补值。三步 `CommitDecision`、`MakeDispatchable`、`ReleaseExact` 各自在原子点核 `commit_ns ≤ capability_valid_through_ns`。重放已提交历史仍用原提交时刻核证。此字段只属 `/6`，不改变旧合同。

### 三、历史原件按原版本核验

旧库已提交的原件、图像、根链、消息、回执、依赖向量、`manifest_hash`、X profile 和获知时刻一律不改、不可回算覆盖。封存账套按原持久版本只读打开：随原件保留完整旧 manifest/profile、所需 SQLite 一致切面（含仍承载事实的 WAL 内容）、跨域依赖、独评所引原件及历史 FIN 激活的原请求与签署见证；在离线只读介质中根据归档索引用摘要取原件，而非连接旧 socket 或要求原目录存在。按原规则核原始根链、配置、证明与回执，再按原切面提供 `AsKnown`；业务读不到、引用不可复算或要求的原件闭包缺件就显式失败，不从别的版本、当前态或 `RecomputedWithRevision` 补齐。旧 Voice 持久重放能用原 witness 核清单和独评的原字节绑定，但这不等于重读了全部外部 artifact；归档若缺后者，差异报告列缺项，不报完整核证通过。

旧会话续服仍用旧写合同、原布局与恢复门；旧账在用不等于允许改历史。新版从新空会话建档，不让 `recover`、`serve` 或对拍器就地升版，不自动迁移存量真实责任。新旧并存时用已登记版本先分派读法，跨版本可独立核原件或另列重算结果，但不可拿旧根与新根的比较销 #1411。同一条历史链不混写格式。需接管旧活账或移动现役部署，分别走 C09.11、C11.5 的迁移及相应运维授权，保留旧权威账的可读链与尾责。

### 四、先冻结计划，再分开验同轨迹确定性与 H2 恢复

**现行 H1/H2 口径。** 本节取代原裁定一（:47）对已核证 `System` 实际读数及其衍生根等字段的无条件逐位相等要求，并覆盖原裁定四（:80、:81、:84）、验收清单（:88–89）和 #1539 第 4 条中相应的 H1/H2 判据。原文按 :132 保留；六面范围、H3/H4 和各证据类恢复方法不变。H1 按第 1 项核六面：固定逻辑读数逐字节相等；`System` 允许实际时钟读数及其传递造成的原根等差异，须按冻结规则逐臂核对时钟读数和原件、复算派生字段及原根。已核证差异留档，不计作违例；其余差异一律失败。H2 的连续参照等价只适用于第 2 项标准窗；第 3 项专项按自身判据验收，实际差异不报为空，也不替代标准 H2。

#1411 验收夹具负责人在任何臂启动前冻结各用例的版本化计划，绑定 #1340 C10.4 的全部输入、实现、证据类、调度、时钟合同、读法与比较版本、检查点、各臂角色和部署记录。**H1** 单独绑定互相隔离且均不中断的 C₁、C₂，固定同一业务输入、时钟合同和调度，不注入故障；正式 simulation 的两臂均为空故障计划。**H2** 对每个故障用例绑定未中断连续臂 C 和两个恢复重复臂 R₁、R₂；预先指定故障边界及所属验收栏（标准等价或本节列出的专项），不按实测差异改栏。H1 与 H2 分列登记并核对各自启动回执，不能拿 H2 的 C 或任一恢复臂替代 H1 的连续臂。同一用例各臂使用同一业务输入及同一场所脚本；脚本按收到的写调用产生回报，不向未调用的臂补送。experiment/production 用受控场所夹具和外部进程监督器做真杀，不在正式 manifest 配置 `TestOnly` 或 `fault_schedule`（ADR 0056 裁定五）。

**正式 simulation 的三臂输入。** 启动前分别封存三臂共用的业务输入与各臂的故障计划；C 的 `scenario_contract.fault_schedule` 为空数组，不注入故障；R₁、R₂ 的有序计划、目标域和触发点完全相同，实际触发必须与计划逐项相符。各臂保留完整原 profile 和同序原件（含实际执行次序、故障触发和接续轨迹）；独立校验器按 ADR 0052 裁定一、五逐臂复算原 `content_hash` 与完整原件序列承诺，并以独立证据逐项核实触发、退出及接续。C 与 R 无须有相同的完整摘要；未能归因到已核轨迹的差异一律失败。

**只比较启动前冻结的业务输入。** 校验器从各臂实际加载、已核证的 `history-input-profile/1` 和原件序列生成比较副本。闭集只排除三类内容：① `/scenario_contract/fault_schedule`；② `model` 中 ADR 0033:48 的运行时调度轨迹字段，以及原件序列中 ADR 0052:302 的调度轨迹原件（实际执行次序、实际注入／触发项和退出／恢复接续记录）；③ 仅为 ①、② 所排除内容生成的摘要或引用。比较版本须在启动前逐项冻结 ②、③ 在原版本中的确切 JSON Pointer 或原件类型，不按键名或臂间差异临时选取。若 `/model/content_hash`、`/model/model_ref/content_hash` 或其他已列明承诺同时覆盖保留项与排除项，先按原合同核其原值，再在比较副本用同一承诺规则从保留项重算；仅绑定业务输入的承诺原值硬比。容量、bust、模型身份／版本／规则、时钟合同、调度器及其他未列项一律保留。把保留项的 JCS 规范字节和同序业务原件与冻结输入逐字节核等，并重算、核等三臂比较摘要。比较副本及其摘要只作验收；不得改写、删减或替换原 profile、原件序列、原 `content_hash`、持久摘要或提交根。

**先封存、再由受信监督器启动。** 验收方将计划规范字节持久封存在试验进程不可写的追加记录中。持有试验启动权的监督器须读取并校验已存在的封存记录，按封存记录 ID、臂和启动序号签发一次性放行；未核封存记录不得创建这次启动的进程。监督器负责启动获准入口；正式会话仍由 `production_session` 拉起各域。监督器在启动边界把实际进程身份（含进程号和能区分同号复用的启动身份）、封存记录 ID、臂、该次放行、实际输入及部署摘要和档案身份绑定并持久记录，才允许进程进入被测流程。登记失败不放行；既有进程不能事后纳入。重启也须走相应入口，由监督器按臂及故障边界另记实际启动身份。

独立校验器核监督器留存的封存记录、放行和实际启动绑定的来源、时序与一一对应，不以追加登记顺序或被测进程自报代替启动证据。冻结计划缺失、错绑、迟登记、未知版本均失败。业务改名闭集为空；同一会话业务身份在互不通信的介质和端点上重复运行。唯一可映射项是成对报告头的 `/run_id`：每个参与臂的非空标签由计划预登记且互异，比较时只核该对头值的双射；空映射时两头均无该字段。部署路径各自核验，不是重命名。会话、域、代际、源身份、时钟、事实、根和因果引用都不能改名；不借用 ADR 0056 裁定七 (c) 的跨模式闭集。

1. **同轨迹对拍（H1 的 C₁ 对 C₂；H2 的 R₁ 对 R₂）。** H1 两臂同为未中断；R₁、R₂ 在隔离部署重跑同一冻结故障和调度。每个检查点先逐臂核实际原根链、原件闭包、回执与引用，再比完整六面及 E/各 B/simulation X 业务库的表清单和行数；写者代数、升代原因和顺序必须相等。按启动前登记的时钟合同判定其余字节：

   - **固定逻辑读数。** 正式 simulation 按 `logical-bar/1`；直调域的组件夹具单独固定 E/B 的 `TestOnly` 读数及 X 的逻辑 bar 前沿。两臂读数相同，业务全表与原件逐字节相等，含 `meta.writer_epoch`、完整 `epochs`、提交图像、前根、原根和原回执。旧格式只换路径导致原根不同，仍是 FAIL。
   - **`System`（正式 experiment/production）。** 按 ADR 0056 保持正式时钟。`SystemTime::now` 的实际纳秒在首写同时进入 `epochs` 和创世 `commit_ns`，而 `commit_ns` 和前根都参与算根；不能从逻辑检查点相同推出原根相同。计划冻结读数位置、事件顺序、允许时间窗和时间门预期，验收方以独立于业务库与导出器的只读观察记录逐臂采集时钟返回值（包括经 vDSO 返回的读数），按域、稳定业务事件或写者转换、读取阶段和序号绑定；不替换时钟，不从待比较的行反推读数。缺测、越窗、顺序改变或期限/有效期/获知门结果与冻结预期不符即失败。
   - **`System` 的逐字段判据。** 版本化比较表在启动前列明允许随上述读数变化的类型和字段位置：本机时钟写出的接收、首次获知和提交时间，`epochs` 的 init/recover 时点，以及从这些读数传递得出的字段（含前根/原根、内嵌 proof、回执、摘要）。例如 `source.received_time` 只有经版本合同证明取自本机读数时才列入；场所原始报文与场所给出的事件时刻仍须原样相等。在每对对应行中，直接或复制的时点核到该臂实际读数及来源，派生字段按各自真实前根、图像、原件与因果边逐一复算。根输入相同必须原根逐字节相等；根输入不同时，须逐项证明差异只来自已核证的读数及其派生链，不能仅验两条链各自一致。其余字段一律逐字节相等，包括业务身份、epoch 数值、提交序号、账与责任、命令/回报/分配。无规则的差异或缺少独立证据即失败；不得丢字段、替代摘要、改写 `AsKnown` 或按字段名批量放行。

2. **标准 H2：恢复后与连续参照六面等价（R₁、R₂ 分别对 C）。** 对可证续接的标准窗，按 :81 和 #1539 在同一逻辑检查点列出六面、事件输入及业务键、原件、回执和因果链；对业务值与来源纪元、身份、顺序、因果关系逐字段硬判，并以独立 oracle 核账、责任/最大保留、外部调用、获知时点与恢复结果。不比两类轨迹的整库字节；标准窗不接受实质外效缺行或未达检查点。试验记录须证明 R₁、R₂ 各自在指定边界真实退出、原址正式恢复和接续，C 保持未中断。不能用同进程第二实例、跳过锁或给 C 补造恢复事件。
   - **写者履历是必验输出。** 依事件序验证获准域旧写者退出、原址锁交接及恢复回执。E 从首代正式恢复一次时，C 的 `meta.writer_epoch=1`、`epochs=[(1, init, init_ns)]`；R 必须为 `2`，保有原行并恰好追加 `(2, recover, recover_ns)`。每次恢复只升一代，时间按各臂时钟合同核证且不早于已提交事实；`Recovered.cut` 与该臂恢复前最后持久切面相同。新写须用获准纪元，旧代不得新写。跨域后续查询或授权按真实获准代和原合同核验；不把 E 的升代数套到别域。旧代在途、提交事实和已发或可能已发调用继续保有原身份及责任。
   - **升代后实读原交付。** 该用例有两项具名前置：#2129 的权威绑定接续，以及正式 E 精确交付（`logical-bar/1`，#1407 C2 第 4 项的时钟接入）。后者须能在正式 launcher 下用获准的正式财务输入持久提交 `ReleaseExact` 并应答新版查询；当前 `TestOnly` 财务输入及第五节 FIN `/6` 组件结果不能销项。前置齐备后，在正式 simulation 恢复臂真杀 E₁ 前，由 E₁ 持久交付两笔 `ReleasedExact`：一笔已被 X 接纳，一笔尚未接纳。E 按具名回执升到 E₂，X 完成第二节 3 的绑定接续。
   - **直接核 X 持久因果引用。** 旧接纳证据仍按 E₁ 核且字节不变。X 首次接纳第二笔时实际向 E₂ 发 `QueryReleasedExact`；从 X 持久接纳记录核查询绑定和规范应答指向 E₂，交付因果引用保存 E₁ 的原回执 ID、原交付代、原 cut、命令摘要和提交时刻，并与独立保存的 E₁ 原件逐项核等。重开后 `QueryCommand` 必须从 X 持久记录读回同一引用；引用缺项或写成 E₂ 即失败，不从 E 库事后补证。E 不新增交付，X 只新增一次接纳，不改两笔命令的身份、既有责任或已取得的 S 资格；重复接纳只查原结果。
   - **E 首次获知过早的负控。** 第一例冻结 E₁ 在 10 交付、E₂ 在 20 恢复并于 20 生效，X 本地前沿为 15；第二例冻结原交付 10、`recover_ns=20`、实际绑定生效 30、X 前沿 25。两用例的合法 E₂ 应答及 E₁ 原收据均不能使 X 接纳；同形持久记录也须被离线重验拒绝。后例不能用恢复时刻 20 代替生效时刻 30。不得改写 X 读数通过；只有真实前沿满足下限后，才可按原合同重试。
   - **S 已提交但回包丢失的接续。** 真实 S₁ 按原命令持久提交 `ExecuteCommitted` 后、发出回复前真杀；X 保留 `ExecutionRequested`，从未收到原回包。经 #2128/#2129 具名恢复并绑定 S₂ 后，X 首次只读查询原命令。核实际应答信封和外层应答代为 S₂，内层原收据与独立观测存下的 S₁ 提交字节一致；X 持久保存原提交纪元、回执身份、原交付引用、实际查询绑定和真实获知时点后才续接。不改变 E 代或 X 自身写者代，不重发资格申请、不新增 S 资格提交；原命令按原规则至多取得一次 X 调用权。此窗要求真实 S producer，不以已持有的 S₁ 历史回包充数；也不同于专项中 S 尚未提交、查询得到 `NoRecord` 的窗口。另对 `Denied` 与 `Aborted` 各做一次同样的丢回包／升代：S₂ 必须查回 S₁ 的原终态回执，独立核原代、原 cut、持久原因及回执字节，并核 S 无新终态、无重判，X 不重发。对 `Denied`、`Aborted` 命令，X 不得把它们转入 `MayHaveCalled`、取得占有或参与撮合；同批 `ExecuteCommitted` 命令仍按原门取得调用权至多一次。全拒批和混有 `ExecuteCommitted` 的批次均适用同一结案门，不能以无调用绕过。在线在写批结果、清除 `pending_batch`／`pending_epoch` 或推进 bar 前沿前，以及离线重验时，须逐个核影响结案的终态（含 `ExecuteCommitted`、`Denied`、`Aborted`）的实际首次获知时点、S 原提交和绑定生效下限，以及获知不晚于原批结案边界；任一迟到则只可归档原件，原批不得结案或推进。全部通过后，X 在同一事务记录原拒绝或中止终态及其回执引用，将被拒命令排除出待执行撮合集合，写全批结果，推进持久 bar 前沿并原子清除 `pending_batch` 与 `pending_epoch`。X 结案不代替 E 按原合同解责。结案事务提交前中断不留半结案；此前已提交的占有记录仍原样保留。验收对 `Denied` 和 `Aborted` 各覆盖全拒批及混合批，核实际推进至下一检查点并满足标准六面判据。该结案或推进前置未交付，不得判标准 H2 通过。与原申请从未入队的 `NoRecord` 对照，不得以任一者代替另一者。
   - **S₁ 已入队、S₂ 首次提交的接续。** 在原资格申请已被 S₁ 持久入队、稳定点尚未提交终态时真杀，独立记录原申请、S₁ 原入队确认、队列项和无终态的切面；固定条件使原项在恢复后仍可核验通过。S₂ 经具名恢复接续原队列，X 不重发申请：先在 S₂ 裁决前实际只读查到 `Undecided`，核原申请、`queue_id` 与 S₁ 入队确认相同，无终态回执、重判、提前占有或调用；与从未入队的 `NoRecord` 区分。两种非提交态分别在同一应答代的两个不同 S 切面实查，逐次核发出前持久记录的 `query_seq` 严格递增，回复绑定的序号与当次记录精确相等，归档的 `query_frontier` 与该次只读事务所见切面一致且可区分。保持原命令、应答代和状态不变，互换或省略前沿须无法核证；对 `Undecided`、`NoRecord` 各互换两次查询的整份合法回复，并将整份第一次合法回复重放给第二次查询，在线与离线均须拒绝，不改动任一回复字节。附加占位 `commit_ns` 或 `receipt_id` 也须拒绝。再让 S₂ 在合法稳定点首次提交 `ExecuteCommitted`，X 只读查到唯一终态。核原申请绑定代为 1、前后是同一个队列项且只有一次终态提交，原回执提交代为 2、S₂ 各次查询的外层应答代均为 2；X 持久引用须与这些原件核等，不重标回执。两种 S 接续正控均须预置实际获知可满足原批 `claimed_ns` 的轨迹；按时序门核过后才可推进，不能靠换批、补造回包或二次占有通过。
   - **代、时钟或根进入六面时仍要逐项核证。** 以相同业务身份和逻辑因果边配对，不把 writer epoch、真实时刻、根值或原回执配成改名。共同已提交前缀按第 1 项适用的时钟合同核等；若字段按合同承诺完整 profile 或故障轨迹，按本节输入规则逐臂复算。各恢复臂在重启前已持久的原件、原根、原回执逐字节不变。已提交重送返回该臂原回执，不追加原业务提交；未提交的按原合同续接。后续检查点按版本化类型穷举字段：相同业务值硬比；确由恢复导致的差异，用逐臂时钟及独立记录的事实、写权转换和具体因果边核出预期值。proof 的 `current_epoch`、`current_epoch_at_ns` 对应该臂取证点有效的 `epochs` 行；历史/当前 cut、图像、前根、时刻、回执必须指向该臂真实提交并按原根式复算。首次获知不能回填，cause 链逐边核对。只有已核证的故障配置及其轨迹、时钟、写权或实际外效差异传入根，才允许原根不同；未知差异即失败。

3. **专项安全验收：不重发，保留责任或 `pending`。** 下列窗口不参加第 2 项的 R/C 六面等价判定。R₁、R₂ 仍在同一恢复后切面按第 1 项核六面等价和持久证据；各自与 C 比较时，按专项期待核真实差异，不虚构恢复臂已经到达连续臂的下一检查点。

   - **`MayHaveCalled`：写意图已落库、实际场所调用前（experiment/production，SPEC C07.6）。** 外部监督器在 X 持久提交 `MayHaveCalled` 后、进入唯一调用边前停住并杀死 R 的旧进程，记录实际故障边界。验收方按臂、原命令 ID 和检查点核独立受控场所的完整请求、回报及持仓记录；不以 X 自报、超时或未见回报证明未发。

     | 臂 | 该命令的场所写调用 | 回报、应用与责任 |
     |---|---|---|
     | R₁、R₂ 各自 | **0** 次，杀前与恢复后合计，只读对账不计 | **0** 条场所回报或新增分配；X 保留原占有记录，E 保留原最大责任，B 无该命令的成交或费用，物理持仓不因该命令改变。 |
     | C | **1** 次 | 原始成交与费用按冻结脚本实际发出、记录、分配并应用。完整证据到达前 E 保留最大责任，之后按真实回报和独立责任 oracle 核应留余额，不假定成交即归零。 |

     核各臂六面、受影响行数、金额和因果链；除已核证的时钟及恢复履历外，只允许上述一次调用及其已核证后果造成的差异，并如实列出。这一栏的 PASS 是不重发且保留最大责任，不是 R/C 六面全等。

   - **`ExecutionRequested`：X 已持久记录 S 资格请求、尚未发送首字节（simulation）。** 具名前置是**获准新代对旧批的只读 S 查询路径**。同一 X 须按原址恢复合同确认旧写者退出，持锁核真实升代和原批，进入仅对账的受限启动；`pending_epoch` 与原命令 `x_epoch` 仍保留并核到实际旧代，不重标新代。查询信封用获准新 `producer_epoch`，由 S 核该新代的只读查询权限及其与原会话、原 X 的关系；查询内容保留旧命令原字节、摘要与原交付回执，只许可 `QueryExecuteCommitted`。这不允许以原代启动活体补查，也不放宽常规启动、新接纳、写入或调用的代际门。路径未交付时记待前置；启动拒绝不是已向 S 查询或已证安全留停。

     在上述前置齐备时真杀 X，独立核 S 侧请求与记录。C 发送一次 `RequestConditionalExecution`，核实际 `ExecuteCommitted` 后推进。每条恢复臂发送该申请 **0** 次，必须实际收到 S 的 `NoRecord`；原批仍 `pending`，原 `ExecutionRequested` 和责任不变，无 S 资格收据、X 新占有或撮合原件。R₁、R₂ 在同一等待切面核六面等价，报告保留 C 已推进、R 仍等待的差异。要继续推进原批，仍须交付此状态的可证续接：`NoRecord` 不授权重发，本地撮合事务幂等也不覆盖这条 X→S 边。安全留停不记作已恢复推进。

   - **S 终态查回晚于原批的负控（simulation）。** 原批为 bar 15；S₁ 在 15 提交后、X 收到回包前真杀；S₂ 的查询绑定在 20 生效。除 `ExecuteCommitted` 晚到外，对迟到的 `Denied`、`Aborted` 各验全拒批及混有按时获知的 `ExecuteCommitted` 的批次；混合批使其余命令均满足各自的门，以隔离迟到拒绝回执对结案的影响。
     - **在线：** 原批 15 仍为 `pending`，已提交 `last_bar=14`。X 从 S₂ 查回有效原回执时，必须从已提交前沿实读 `last_bar + 1 = 15`，不以夹具填入 20，也不换批推进时钟。读数低于绑定生效下限：迟到的合格命令不得取得占有、进入 `MayHaveCalled` 或调用；迟到的拒绝或中止仍不具调用资格。各负控只可另行归档原回执，不写批结果或该批的新撮合原件，不清 `pending_batch`／`pending_epoch`，不推进 bar 15，不改已有占有或责任。C 在 15 真实获知 S₁ 回执并按原批结案推进；R₁、R₂ 在同一等待切面核等，专项如实记录差异，不计作 H2 已推进。
     - **离线重验：** 另构声称已取得调用权的记录，原提交为 15、绑定生效为 20、`first_known_ns=20`、`claimed_ns=15`。虽满足首次获知的下限，调用占有早于首次获知，必须拒绝；另对 `Denied` 和 `Aborted` 的全拒及混合批，分别构造声称已结案并推进 bar 15 的记录，保留真实原回执及上述两个 S 时点：若称 `first_known_ns=15`，则获知早于绑定生效；若为 `first_known_ns=20`，则结案早于获知。两种记录均须拒绝；仅归档原件且原批、两项 pending 及 bar 前沿保持不变的记录可以核证。构造记录不作为在线读数证据。

   - **`Prepared` 已持久提交、E 尚未 `Reserve`（simulation）。** 预登记单申请 slot；真杀 B₁ 前在三臂核同一 `PreparedReceipt` 和本地私有锁，且 E 尚无该 slot 的 grant。其他授信条件固定为可通过。C 以仍有效的原 `applicant_epoch` 获得原申请的 grant，独立核 E 责任增加该 grant 全额。R₁、R₂ 原址恢复 B 至 B₂，保留原 `Prepared` 与私有锁，以 B₂ 的实际证明核 `current_epoch` 已不同于原 `applicant_epoch`；E 实际尝试 `Reserve`，必须以旧申请代拒绝，无新增 grant、`ReserveReceipt` 或该申请的 E 增责，既存责任不变。B 不可用、未到达授信判断或改写原 `applicant_epoch` 均不算通过。R₁ 与 R₂ 在相同切面核六面等价；对 C 单列 grant 与责任差异，不为凑齐六面重建原申请或授信。

报告分列同轨迹对拍、标准 H2 等价及专项安全结果。标准窗只有同轨迹、连续参照与履历核证均通过才判 H2 PASS；专项按自身判据给 PASS/FAIL，保留实际差异及未达的检查点，不写成空 diff，不替代标准窗。缺前置单列未验，未解释差异一律 FAIL，定位到检查点、域、行和字段。H3/H4、恢复不重发与尾责、原合同的恢复幂等、AT-14 及 #1411 的实际故障边界与独立 oracle 不变。

### 五、实施与验证边界

路径与根的正控分两层，各自新建两套隔离部署，固定完整业务输入，只换 `--out`、`state_dir`、库/锁/socket 和适用的证据位置。两层不得拼证：

1. **正式 launcher 验装配和续服。** 用正式准入的 simulation manifest，以 `logical-bar/1` 启动并实际产生已获准的非空业务提交，在相同检查点比较 E/B/simulation X 业务全表与 E/B 原根，独立核部署登记，并验原址正式续服。其中两笔 `ReleasedExact` 后真杀 E 的用例须先具备第四节的正式 E 交付能力。experiment/production 正控保持 `System`，双跑与真杀按第四节核验。正式 launcher 遇 `TestOnly` 或模式与时钟不符，须在拉起任何域前以 `InvalidDomain` 拒绝；experiment/production 不接纳会话 `fault_schedule`。本层不以组件的 BindVoice、FIN cap 或 TestOnly 原件证明正式准入。
2. **直调域组件验签署、用 cap 和精确交付。** 不经过 `production_session`。在两套测试部署分别直调真实域进程，E/B 使用 `TestOnly` 和同一 `tb03b-finance/6`，每套实际完成 `BindVoice`、跨域证明、从同一精确字节的签署原件激活 cap，并用激活后的版本对夹具的同一命令做 `Reserve`、实际 `ReleaseExact`、X 向该套 E 查 `QueryReleasedExact`、S 核验、受控撮合产成交/费用并应用到原重。按 :168 核实际读数，使 X 接纳不早于 E 交付、调用不早于 S 提交；不换权威端点、不注入合成回执。原责任加本单新增责任须高于创世 cap 而在新 cap 内；`Reserve` 与 `ReleaseExact` 均须用已激活版本。比 E/B/X 完整业务全表和 E/B 原根，核 cap 签署字节、摘要、消息、版本、原回执及原命令因果链，并验证原目录不可用时仍能按原件核证和查回。另做 `BindVoice` 提交前中断负控：在冻结的故障点杀停 B，此时完整闭包尚未持久可读，使原目录不可用。重开从持久库核该次零绑定提交、零新根、零回执。正控先核完整闭包可读，再实际提交并在原目录不可见时核证原绑定、根及回执。结果只作组件证据。
   启动前在验收计划冻结共同时间域标识、各读数的原时间域及证据来源、共同坐标（bar 边界及相位）和从原读数到该坐标的显式单调映射；已在共同域的读数可用经核证的恒等映射。在线和离线校验器须能独立按冻结映射核实际 E/B `TestOnly` 读数、S 提交／绑定生效和 X 本地逻辑读数的位置及先后。X 的 `*_ns` 实为 bar 索引（`rust/src/history_simulation/runtime.rs:273`），与 E/B 裸整数相等或让 X 走空 bar 追数（`rust/src/economic_session/exact_x_e2e_tests.rs:3`）均不证明可比。负控保持原始整数完全相等，分别使所证共同域标识不符、映射标识不符、缺冻结映射，均须在线拒绝排序及相关接纳／占有，离线重验也不通过。
   - **两条独立 cap 负控。** 不激活时，在 `Reserve` 断言无该 grant 或 `ReleasedExact`，既存责任不变。另起一用例：已激活的 cap 在 `Reserve` 和 `MakeDispatchable` 时均有效，已取得完整 grant 与 `Dispatchable`；冻结时钟使激活版在 `ReleaseExact` 的拟提交时刻已过期、创世版和其他交付条件仍有效。必须因当前 cap 过期拒绝，不能回退创世版；保留原 `Dispatchable` 和 grant 全量责任，无 `ReleasedExact` 提交或交付回执。X 用原命令向实际 E 查询 `QueryReleasedExact`，核 E 应答为 `NoRecord` 且 X 不接纳，超时不算通过。错摘要、缺件/换件、跨 profile、签署或量纲不符、旧请求写新版、cap 不足仍各有失败锁。另验 `ActivateCapPolicy` 的签署获知门：保持其他前件均有效，固定签署见证 `authorized_at_ns=20`、拟提交 `commit_ns=21`。E 的 `first_known_ns=15` 时在线拒绝，核零新 cap、零回执；用相同见证与时点构造激活记录，离线重验也拒绝。仅把实际获知读数改为 `first_known_ns=20` 的独立正控须在线提交新 cap 和原回执，离线按留存的原见证及时点核证通过。
   - **跨过创世期限的正控。** 创世版与激活版均有效时完成 `Reserve` 并取得完整 grant；创世版在授信后、B 本地提交前过期。激活版与独立能力在后续 `CommitDecision`、`MakeDispatchable`、`ReleaseExact` 均有效，且其他条件满足。三步须分别产生真实 `LocalCommitReceipt`、`DispatchableReceipt`、`ReleasedExactReceipt`；核原切面、cap 与能力证据的选择，X 向同一 E 发新版 `QueryReleasedExact` 可查并接纳，持久引用与该回执相符。不得预先取得 `Dispatchable` 来跳过两个中间期限门。另用一笔全新申请：在创世 `policy.valid_through_ns` 已过期、现行 v2 cap 与所需独立能力仍有效时才首次发起，实际贯通 `PrepareDecision` → `Reserve` → `CommitDecision` → `MakeDispatchable`，逐步核新状态、原回执及各自切面所用的 v2 期限证据；不预置 `Prepared` 或 grant。另以创世版仍有效、只让现行 v2 cap 在 `PrepareDecision` 时过期作负控：B 须因 v2 过期拒绝，不新增 `Prepared`、权利锁或回执；保留上项 `ReleaseExact` 的 v2 过期负控。再固定 E 在 20 激活 v2，证明的 `current_commit_ns` 为 20，B 的 `first_known_ns=15`、拟提交 `commit_ns=21`，v2 和其余门均有效。在线须因获知过早拒绝，保留零新增 `Prepared`、零本地私有锁和零回执；用相同读数与原证明构造所声称的准备记录，离线也须以同一 `knowledge_floor` 拒绝。
   - **中间期限门的四个独立负控。** 其他条件均有效，前序步骤均在各自期限内完成；每一步各跑一次仅现行 cap 过期、一次仅独立能力过期。
     - `CommitDecision` 的 cap 过期例：以 v2 完成 `Reserve` 并取得完整 grant；在 B 本地提交前激活覆盖现有责任的 v3。B 实际核到的 E 权威切面以 v3 为现行，拟提交时 v3 已过期，但 `Reserve` 留存的 v2 与独立能力均仍有效。
     - `MakeDispatchable` 的 cap 过期例：以 v2 完成 `Reserve` 并取得真实 `LocalCommitReceipt`；在 E 转 `Dispatchable` 前激活覆盖现有责任的 v3。E 的事务前切面以 v3 为现行，拟提交时 v3 已过期，但 `Reserve` 留存的 v2 与独立能力均仍有效。
     - 两个能力过期例各保持当步所用的现行 cap 有效，只让独立能力在该步拟提交时过期。四例均须由被测步骤因相应期限直接拒绝：B 不新增 `Committed` 或 `LocalCommitReceipt`；E 不新增 `Dispatchable` 或 `DispatchableReceipt`。已有持久状态不改，原 grant 责任不减；不得等到 `ReleaseExact` 才拒绝。
   - **能力期限负控。** 当 cap 和独立能力证据均有效时取得完整 grant 与 `Dispatchable`；随后仅能力证据在 `ReleaseExact` 拟提交时刻过期，现行 cap 和其余交付门仍有效。必须因能力过期拒绝 `ReleaseExact`，不生成交付回执，原 grant 责任不变；从实际 E 查询为 `NoRecord`，不以超时或其他门拒绝代替。
   - **`Reserve` 后切版正反对照（v2 → v3）。** 负控先用仍有效的 v2 取得 grant 与 `Dispatchable`，核 `Reserve` 原记录留存 v2。再实际激活覆盖全部现有责任（含该 grant）的 v3，并核 E 前切面已以 v3 为现行。冻结交付时点使 v3 已过期、v2 和其他交付条件仍有效。E 必须因现行 v3 过期拒绝 `ReleaseExact`，不按 `Reserve` 的 v2 放行；核无 `ReleasedExact` 或交付回执，X 向实际 E 查询得到 `NoRecord`，原 grant 责任与 `Reserve` 原记录不变。另跑正控：以有效 v2 完成 `Reserve` 并取得完整 grant，在 B 本地提交前实际激活覆盖全部现有责任且仍有效的 v3。时间跨过 v2 期限后，v3 与独立能力在三步均有效；依次执行 `CommitDecision`、`MakeDispatchable`、`ReleaseExact`，实际取得 `LocalCommitReceipt`、`DispatchableReceipt` 和 `ReleasedExactReceipt`。逐步核所用 E 切面的现行 v3 证据，`Reserve` 原记录仍为 v2；不预置任何后续回执，也不得因授信版 v2 过期拒绝。
   - **非普通签署原件负控。** 在仍获准的同一角色定位放入非普通文件，至少测无人打开写端的 FIFO；其余新激活条件均有效。实际 E 须在该操作期限内因文件类型拒绝，不新增消息绑定、激活回执、cap 或根。同一 E 不经重启仍须在响应期限内回答随后一条合法 `ReadView`；不得等写端出现或让测试进程代为解堵。
   - **普通文件的真实超时负控。** 使用摘要正确、内容与其余前件均合格的普通签署原件。独立夹具分两例控制实际读取结果交回、读取并校验完成后的提交准入，各跨过同一次操作的单调时钟截止点；记录实际越限，不用操作开始前已超时、文件类型或摘要拒绝冒充。E 须到期停止等待或拒绝提交；即使释放闸门、迟到结果已可用，仍无新 cap、新根、消息绑定或激活回执。同一 E 无须重启，后续合法请求仍按各自期限获答。
   - **真实 S 资格提交与查询前置（TB-04-D/E）。** S producer 必须经真实 `RequestConditionalExecution`，在本地按 :170 对照已核 E 证据验明原交付凭据，再对原命令核验条件并持久提交资格；`QueryExecuteCommitted` 以同一命令 ID、摘要及原交付凭据查回 S 原持久回执。X 只以它核 `eligibility_ref` 和调用时序。负控保持命令及 `release_receipt_id` 完全相同，只替换 E 原 `cut`；再分别只替换原提交代或原回执字节／承诺摘要。真实 S 必须因原交付绑定不符拒绝入队或查回，不产出新资格；不能用预计算 ID 命中已有队列项或终态。真实 producer 未交付时，此正控待前置；现有受控夹具直接构造的 `ExecuteCommitted` 不得销项。
   - **回报应用的具名前置。** 此正控依赖 [TB-04-F（#1425）](https://github.com/Newchanlun/NewChanlun/issues/1425) 单一明确归属闭环在受控撮合原件上的两项能力：E 按获准分配合同从真实 X 成交/费用原件核原命令、归属、完整经济分量及费用前件，持久化权威分配和对应解待证据；B 按首写冻结的 TB-03-C `book_revision` 走真实书账分派，核 E 原分配后应用到原重，返回实际 `Applied` 回执。验收逐笔连查 X 原件与 `fact_key`、E 分配身份与原提交切面、B 回执的分配身份与原重，核费用对原成交的因果引用、实际账项与独立 oracle；仅有原件接纳、`Recorded`、`Pending` 或 `Unmatched` 均不通过。FIN `/6` 不改变 `history-sim-unresolved/1` 的 E 解待及 B 应用门；上述能力未交付时本正控待前置，不得绕过门、伪造经济分量或把部分结果报通过。

**部署绑定负控。** 对已初始化的新 E/B 库，保持业务清单和 `manifest_hash` 不变，分别替换一个已绑定的库路径或 Unix socket 路径；提交自身合法且指纹自洽的新部署清单。库路径用例以有完整一致切面的原库副本在另一个有效路径重开，不能以文件不存在或布局冲突代替核证；socket 用例指向合法、未占用的不同路径。`recover` 和 `serve` 都须因首写部署登记不符而拒绝，不升代、不业务写、不监听；原部署仍能续服。离线只读核证不授予迁址续服权。另从正式 `production_session` 原址续服，路径、清单、其余域库及部署登记全部保持不变；分别只让一个此前已有业务提交的 E 库、一个 B 库或一个已有命令记录的 X 库缺失。第四例仅移走已有持久记录的 S 库（`s.db`），其余库、部署登记及配置原样保留。正式 launcher 在拉起域前，用 :158 的库外持久部署登记及同批其余存活域的部署证据核对预期库清单和实际状态，拒绝已登记域缺库；X 的首写登记随库消失不能当作未建档。`rust/src/bin/production_session.rs:280`、`rust/src/bin/production_session.rs:299` 与 `rust/src/bin/production_session.rs:307` 当前会走 `init`；`rust/src/bin/production_session.rs:440` 启动的 X `serve`（`rust/src/bin/x_execution_session.rs:202`、`rust/src/bin/x_execution_session.rs:206`）会经 `rust/src/economic_session/store.rs:532` 带 `SQLITE_OPEN_CREATE` 打开。续服只能打开既有库，不得走建库路径。四例均须由正式 launcher 因已登记域库缺失拒绝，且早于创建任何新库、写入任何创世记录或绑定任何监听端点，也早于调用任何域 `init`；不以已重建后拒绝代替。

**X 跨臂端点替换负控。** 保持同一 X 库、锁、本机监听地址和业务 `authority_profile`，只重开 X。分别只将 `e.socket` 或 `s.socket` 换成另一合法双跑臂正在服务的对应 socket；两臂的会话身份、域身份和应答代均相同，新清单自身合法且指纹自洽。X 必须因本库首写部署登记不符，在升代、监听及任何 E/S 交换前拒绝；不得等权威回复报错才拒绝。换回原部署清单后可重开。

**启动时序负控。** 用预知的有效计划摘要绕过放行，实际启动后再封存该计划、迟登记真实启动回执；即使追加记录看似按序、进程身份与产物全真，也须因缺少启动时的监督器绑定而失败。另验计划虽已封存，但进程进入被测流程前没有监督器启动绑定，事后补登记真实回执仍失败。

以真杀和原址重启跑同轨迹对拍、标准 H2 与专项安全验收。应能抓到 R 少升一代、C 多出恢复行、恢复改写原收据、旧代新写、错误 proof 纪元或根、错误获知时点、重复外发或少留责任，即使终值相同也失败。`System` 双跑须有实际读数不同、原根随之不同但业务轨迹通过的正控；单改时点后连带重算根，若不符独立读数仍必须失败。保留旧格式同路径正控、不同路径根不等负控和原目录不可见时按原根离线读取正控。篡改独评、artifact、身份/代、AsKnown、跨域引用、账项或根，或事后提交计划、未知字段/版本、缺臂或缺少该验收栏规定的检查点，均须失败。单一受控夹具不替代 Destination ④ 完整历史与 #1411 的全部恢复矩阵。

受影响代码（#2127 取证基线 `b9d898dccf46c2a716115eaa1215bc39c458a959`）：

- 正式启动及真实 S 条件入口：`rust/src/bin/production_session.rs:371–449`（逐域启动）、`rust/src/bin/s_session_v3/driver.rs:9–36`（现有 S3 分派只接 `ready`、`receipt`、`ingest`；待 TB-04-D/E 交付真实资格 producer，受控 S 夹具不能销项）。
- 路径、内容与跨域根：`rust/src/economic_session/evidence.rs:45,95–175,178–263,285–354`、`voice.rs:235–265,272–278,332–384`、`service.rs:915–948,1125–1137,1213–1263,1472–1474`、`finance.rs:816–867,890–952,1948–1989,2210–2247`、`store.rs:281–301,665–682,766–776,797–816,993–1019,1099–1114,1615–1642`、`rust/src/history_simulation/runtime.rs:28–95,487–517,790–864`。
- FIN cap 与精确交付：`rust/src/economic_session/finance.rs:45–121,124–174,194–232,335–348,765–790,1244–1374,1476–1521,1633–1712,1811–1849,1860–1931,1977–1981,2080–2085,2221–2247,2303–2407`；`service.rs:642–674`（消息原件）；`finance_tests.rs:1555–1565,1741–1772`（现有受控夹具）；`rust/src/history_simulation/runtime.rs:273–294,543–580,614–640,729–764`（X 权威应答、时钟与本地事务边界）。
- X 部署、恢复后的权威交换、原引用与安全等待：`rust/src/bin/x_execution_session.rs:115–163,202–212`、`rust/src/history_simulation/runtime.rs:189–199,273–320,420–448,466–478,490–517,543–580,595–640,677–715,735–786,790–863`、`rust/src/economic_session/exact_command.rs:411–433`、`rust/src/economic_session/finance.rs:1730–1736,2184–2189,2221–2247,2362–2407`（E/S 权威接续按 #2129）。
- 签署原件读取、操作期限、B 过时代申请与真实 S 资格前置：`rust/src/economic_session/finance.rs:214–232,335–349,350–419,1164–1183,1299–1372,1376–1447,1576–1630,1877–1886,1977–1981,2239–2247`、`rust/src/economic_session/store.rs:1703–1725`、`rust/src/economic_session/exact_x_e2e_tests.rs:1–4,153–191`。
- 模拟原件的解待、分配与书账分派：`rust/src/history_simulation/intake.rs:10–95`、`rust/src/economic_session/tb03c_e.rs:89–97,172–181,255–273`、`tb03c_allocation.rs:401–515`、`book.rs:39–50,398–416`、`service.rs:1150,1982–2072`。
- 恢复、时钟与 proof 核证：`rust/src/economic_session/store.rs:318–353,659–682,797–805,829–835,1075–1086,1694–1725`、`service.rs:679–695`、`finance.rs:829–855,890–952,2184–2207`。原址端点和锁见 #2079 已发布裁定；本修订只定合同，产品写入、正式恢复与差异报告由后续实施承担。
