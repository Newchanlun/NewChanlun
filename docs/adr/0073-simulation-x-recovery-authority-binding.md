# ADR 0073：simulation X 凭域恢复回执续接权威纪元

> 正本：本文件规定完整历史会话在 E/S 正式恢复后，simulation X 如何续接同一权威。
> 最后裁定：[#2129](https://github.com/Newchanlun/NewChanlun/issues/2129)（2026-11-21，T 类，依 #1323 Notes N-1 预授权判定；代理独审裁定，非 UserSigned）。
> 受影响代码清单：见文末。

## 问题

E/S 的写者换代不等于新建会话。主线 E/B 的 `recover` 在原域库审计成功后提升持久写者代，不改原业务 cut；E 的 `x-exact-authority/1` 拒绝旧目标代。simulation X 重开又要求整个 `authority_profile` 与持久值相等，手填新代不能续接旧 X 库。即使 E₂ 查得到 E₁ 的交付，旧查询返回的当前应答代、原收据 ID 和时刻也不能证明 E₁ 的原交付代和原 cut（源码见文末）。

因此 X 需要两份不同的证据：域在**原库、原切面**完成连续换代的具名回执，以及每次查询所引的原交付或原资格原件。下文规定目标合同；正式同址再服务归 #2079，具名 E/B 恢复由待合入的 #2082 承接，正式 launcher 全链由 #1411 验收。

## 权威依据

- [SPEC C07.1–7](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L297-L305)、[C09.1–11](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L320-L334) 和 [C10.1–6](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L336-L343)：本域单写、原命令与责任不可复活、真实外效不重发；完整历史验收走唯一入口。
- [INTERFACE-CONTRACTS：共同消息](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/INTERFACE-CONTRACTS.md#L7-L15)与[交付、接纳、S 申请及调用占有](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/INTERFACE-CONTRACTS.md#L31-L41)：首次申请、持久资格与调用是不同动作；只读查询不释放责任或铸造新写权。
- [ADR 0039：唯一正式 launcher](0039-production-entry-inventory-and-unique-launcher.md#L273-L292) 只授编排，不授域写权。[ADR 0038：六面与检查点](0038-dual-run-determinism-recovery-seek-asknown.md#L45-L56)、[验收判据](0038-dual-run-determinism-recovery-seek-asknown.md#L78-L84)及[按证据类恢复](0038-dual-run-determinism-recovery-seek-asknown.md#L134-L140)给出恢复和比较的基础；[ADR 0051：恢复幂等](0051-per-bar-domain-event-identity-lifecycle-contract.md#L271-L276)约束原事实和原根。
- [#799/#804](../agents/doctrine-rules.md)与 [ADR 0041：授权来源与生效边界](0041-degrees-of-freedom-configurable-not-excluded.md#L39-L49)：保持同一身份、代和因果判据，授权不靠通信失败后改值。
- 本 ADR 裁定 X 重绑所需的部署登记、具名凭据、查询、时钟与验收。姊妹票 #2127（PR #2155）与本文协调路径无关业务版本及双跑口径；#2128 承接 S 的介质再准入、升代及具名回执。本文不依赖两票的候选文档或实现才能核验。

## 候选

| 候选 | 判决与理由 |
|---|---|
| 按具名恢复原回执重绑同一 X | **采用。** 以同一域库可复核的原收据证明当前写权，把创世绑定及后续重绑分版持久化，沿用严格交换校验。不改变源身份、命令 ID、物理端点或业务根算法。 |
| 仅冻结 E/S 身份；每次交换从回复中按单调规则认代 | 裸整数只表示顺序，不能证明原库、当前写权、旧 cut 或受权的连续恢复。E₂ 会先拒以旧目标代构造的请求。收到拒绝后再用自报新代重判违反 #799；若先查同一域已核恢复记录并固定版本，就是采用方案，不再是逐回复跟随。 |
| E/S 一升代就提升整个会话及 X 的代 | 不能交付 #1411 的原会话续接：改变 X 写者/来源或会话代会解绑 E 的发布目标、来源授权、历史命令与挂起批次；一起升代也不能证明其他域确有恢复。真正的会话更替属于已另行授权的迁移，不能当作同身份续接的可选恢复模式。 |
| 换地址、改 manifest/profile JSON、跳过升代或重发旧请求 | 端点归属不是写权证明，主线 X 重开会拒绝与原库冻结值不同的 profile；跳过正式恢复或重发旧调用违反 C07/C09。 |

## 裁定

### 保留 X 和 E 的来源授权；只切换对端绑定的当前写者代

1. **四种身份分开。** 仅对端换代时，`session_id/session_generation`、simulation X 的 `x_id/writer_epoch`、X 的事实来源 `source_namespace/source_epoch` 保持原值；`e.authority_epoch` 和 `s.authority_epoch` 各只跟随自己域的持久 `writer_epoch`。X 的请求信封继续用原 `producer_id/producer_epoch` 和来源，目标权威代在 payload；E/S 用自己的当前代封答。只换 E 不动 S，反之亦然；普通有序关停不因重启升代。X 自己被杀且持有 `ExecutionRequested` 原批时，只有独立监督器证实原资格请求已落盘且首字节未发，才进入下文的 `NoRecord` 专项验收；其他情形按第 8 条查 S 的实际持久原件。跨代只读不是调用权。
2. **E 的 `authorized_sources` 不改。** 该项验证来讯的来源、生产者、其纪元与获准操作，不是 E 自身回复代，也不是 S 介质代的副本。已经冻结的 X 源 (namespace, source_epoch, producer_id, producer_epoch, allowed operations) 逐项不变。若其他用途确实需要改来源、X 的自身身份或权限，应走原版本化授权和迁移；E/S 恢复、X 和 launcher 均无权改 manifest、补配额或增删操作。原 `manifest_hash`、原 E/B 根与已入账消息按原字节核验。E 仍在自身持锁入口核自身代；B 的 E 目标代由 launcher 按同批装配中已核的 E 有效代传入，不从 X 的代向量取得。

### 先核原回执，再由 X 本地原子续接

3. **具名回执只由原域库出具。** 已授权的域运维确认旧写者退出后，以该域原 bin、原配置、首写登记所绑定的同一域库和独占锁正式恢复。E/B 的 `economic-recovery/1` 请求是封闭记录：`schema_revision`、`recovery_id`、`domain_id`、`session_id`、`session_generation`、`manifest_hash`、`from_epoch`、`cut`；`cut = {domain_id, commit_seq, root_hash}` 绑定原库恢复前最后持久提交。S 的 `s-recovery/1` 同样按具名身份核 S 域、会话及会话代、`from_epoch`、旧 `generation/structure_cut/index_frontier`、冻结的业务配置和 `clock_event_id`。回执为 `NamedRecoveryReceipt {request, writer_epoch, recover_ns}`，内嵌完整原请求；X 只消费 E 与 S 的原回执，B 的回执不授权 X。

   - **`recover-named` 提交。** 在持锁域事务中先核原库的配置、切面与当前 `from_epoch`，以域已核时钟取得不早于该切面已提交事实的 `recover_ns`，再同时提交 `writer_epoch = from_epoch + 1`、该代恢复履历和同一 `recovery_id` 的原回执。不改原业务 cut；同名同请求只读回原件，不二次升代，同名异请求拒绝。
   - **`current-recovery` 核证。** 仍持同一域库的独占锁，在同一只读切面核首写部署登记、持久域与业务身份、规范原请求和原回执逐项相符；以原库持久的提交或结构索引核原 cut，以持久恢复履历核该次 `from_epoch → writer_epoch` 和 `recover_ns`，并要求回执代仍等于持久当前写者代。原 cut 取恢复原件所绑定的历史切面，不能用当前末尾切面或计划值替代。缺库、跨库／跨域／跨会话、错误原切面、旧代、收据或履历不符均拒绝，不建库、不升代、不开放接客。
   - **装配取证。** 可信 launcher 在整会话停止后，按受检域的获准部署，用原域 bin 对原库及原请求直接执行 `current-recovery`。计划只定位请求；手写代、普通 `query-recovery` 历史回执、socket 应答和 launcher 日志均不授予当前资格。受检条目拒绝则停止装配，不回退到 manifest 自报代；未换代的域保留现有合法代。具名 E/B 入口与装配由 #2082／#1411 待实施验收，S 入口由 #2128 承接。
4. **launcher 转交证据，X 决定本地提交。** launcher 将通过当前核验的完整原回执、以原域标识绑定到已验证的生产装配，经其控制且不向接客端点暴露的启动输入交给 X；不写 X 库、不拼不同计划的回执，也不把私有通道当成对手工运行路径的授权。本轮指定的 E/S 必须通过各自原有准入、取得本域锁并按所核有效代完成启动，launcher 才交本次重绑输入，X 持久化后才发布可交换状态；X 失败不改 E/S 的持久代，E/S 不反向等待 X 提交，不持有跨域锁。其他域的启动门不由 X 替代。核验后对端退出、未按该代启动或又升代时，活体交换仍严格验证唯一当前绑定，失败不热重绑；在线单域重拉归 #2120。
5. **部署首写登记不随权威换代改写。** 新格式将获准部署清单与业务配置分开。X 初建时在同一持久事务登记业务 `authority_profile` 与独立的部署版本和指纹；部署指纹按该版本绑定获准清单的规范字节，至少覆盖 X 库、锁、X 的 `socket`、`e.socket`、`s.socket` 的规范路径和角色。E/S 的具名恢复也须按各自原库首写登记核本域库、锁、服务端点与角色。重开须先核当前获准部署与原库登记相等；清单自洽或对端身份相同不能替代原登记。缺项、未知版本或不符，在升代、监听和首次交换前拒绝，不补登、不重绑部署。业务 `authority_profile` 保留模型、会话及代、X 身份及来源、E/S 权威向量、消息协议、条件清单及资源界；部署路径、版本与指纹不进入业务档、业务原件、根或回执。

   正式 launcher 在首开服务前将会话及代、部署版本／指纹和各域库角色另行持久登记在域库之外。续服在拉起任何域前，用该登记与同批存活域证据核原库清单；已登记的域库缺失即拒绝，不能走 `init`。库外登记不替代各原库的本地校验，也不授权从归档迁址续服。

   保留创世业务档；每次重绑追加一条 `x-authority-binding/1`，包含会话及代、X 原身份、本次与父绑定序号、完整旧/新 E/S 权威向量及每项变更的精确规范业务原回执。回执按已登记业务版本核验；路径、PID、墙钟旁证与端点 owner 不进业务履历，也不能借摘要传入。有效档由有唯一前驱的最后一条记录导出；除目标权威代外的业务字段与创世档逐项相等。两域同次换代按固定 E、S 顺序形成一个向量。
6. **单步、幂等、无补造。** X 持自己的原 writer lock，在 SQLite 持久事务内核原业务档、部署绑定、历史和 pending，核回执域/会话、业务配置与创世绑定相符、域本地对原 cut 的核验成立、`from_epoch` 等于该项当前绑定、`writer_epoch=from_epoch+1` 后才原子追加并激活。启动输入指定恢复而 X 原库缺失、原回执缺项、回执被篡改、回退、跳代、跨库或跨会话，一律拒绝，不 init、不改历史、不接新业务。同一已提交的绑定与原回执重开只读回原记录，不重复追加；同一转换不同内容拒绝。提交前被杀则从先前尾部原样重试，提交后未报告则按重开规则。若域已再次升代而 X 没有接上前代，单份当前收据不足以证明连续链；保留旧库和责任并按 #2130 报告缺口，不补造中间记录或把陈旧收据当作当前。不在本合同引入多跳桥接。#1411 的新版正式实验从空会话首写绑定新格式；旧格式继续按原登记版本读取和同址续服，不靠 `serve` 或 `recover` 就地升版。离线验证按原版本和归档的原件、回执、依赖及部署记录核证，不接旧 socket、不从现态补件。

### 旧交换沿原链核证，新的网络交换只走新代

7. **当前应答与历史原件分开核证。** 活体请求、应答只走当前绑定，严格核会话、源/生产者/纪元、因果和命令原件。X 为接纳、S 请求、执行证据和本地占有持久保存各事件实际使用的绑定序号、相关规范请求/应答及命令、批次和收据的因果原件；S 资格请求须在发出首字节前持久化原请求和绑定。重开、`QueryCommand` 与离线重验按事件所指的实际绑定复核，不用当前值补旧因果，也不因旧代曾在链中出现就放行。

   请求与应答的共同 payload 字段是 `protocol`、`session_id`、`session_generation`、`authority_id`、`authority_epoch`、`command_id`、`command_hash`、`command` 和 `release_receipt_id`。请求另有 `op`；应答另有 `state`、`receipt_id`、`commit_ns`。E 查询的 `release_receipt_id` 为 `null`；S 往返携 E 原回执 ID。请求的 `authority_epoch` 是目标代，应答的是实际当前应答代；原交付和原资格的提交代只从内层原件取得。

   - **E 查询。** 新版会话首写冻结 E/S 各自查询版本。E 的 `QueryReleasedExact` 保留 `/1` 请求和应答的既有字段，将 `protocol` 改为 `x-exact-authority/2`；应答新增必有的 `release_origin` 和 `release_evidence`。外层信封与 `authority_epoch` 核本次查询所用的当前 E 绑定。`ReleasedExact` 时，E 在同一只读切面按原命令身份与内容核持久 `ReleaseExact` 和原 `ReleasedExactReceipt`，返回 `release_origin = {writer_epoch, cut}`（代取原提交请求，`cut = {domain_id, commit_seq, root_hash}` 取原回执），以及同一原提交的 `release_evidence`。该凭据绑定会话及代、E 身份、原命令及摘要、原回执 ID、原交付代、原 cut、原提交时刻和原回执规范字节或其承诺摘要，并提供可对 E 权威持久证据核证的原提交引用。外层 `receipt_id` 与 `commit_ns` 取原回执，不取查询时刻。`NoRecord` 和 `Unsupported` 的两新增字段均为 `null`，不接纳；有交付但缺原件是核证失败，不能答 `NoRecord`。

     X 核原交付代在同一 E 的已核绑定链内且不晚于应答代，并核原切面和凭据与原命令、原收据逐项相符。交付因果引用（原代、原 cut、命令摘要、原收据 ID、原提交时刻）与查询绑定及规范请求／应答同事务落库；`QueryCommand` 从原持久引用读回代与切面，不能从当前 profile 补值。主线的 [`query_command`](../../rust/src/history_simulation/runtime.rs#L595-L609) 从当前 profile 取代、不返回原 cut。
   - **时钟下限。** 启动前冻结共同时间域、各读数来源、逻辑坐标及相位；不同原时间域只有存在已核、预先冻结的显式单调映射时才可比较，裸数相等不构成证据。对每个绑定序号保存实际生效证据：创世用获准初始记录，重绑用受信调度器记录实际启用时点，不早于对应恢复回执的 `recover_ns`，后者不能代替启用时点。E 接纳、重开校验、离线重验均按**本次查询实际使用的绑定**核 `first_known_ns ≥ max(原交付 commit_ns, 本次查询绑定生效时刻)`，保留原读数并核 `received_ns ≤ first_known_ns ≤ commit_ns` 的本地接纳相位。缺证、共同域／映射不符或本地前沿过早即拒，不补值、不抬高读数。
   - **S 申请和查询。** `x-exact-authority/2` 的 `RequestConditionalExecution` 和 `QueryExecuteCommitted` 保留既有字段；请求新增必有的 `release_evidence`，应答新增必有的 `execution_origin`。X 两种请求都带同一 E 原交付凭据；S 对照已核的 E 权威证据逐项核原交付后才可入队或查回，不能信任 X 自报或仅凭 `release_receipt_id`。首次申请持久入队；S 在本地稳定点按原 FIFO 规则完成资格核验。同一申请不新增队列项；查询不入队、不裁决。应答信封与外层 `authority_epoch` 按本次交换的当前 S 绑定核验。持久终态 `ExecuteCommitted`、`Denied`、`Aborted` 的 `execution_origin = {request_ref, queue_id, writer_epoch, receipt}` 分别核验：
     - `request_ref` 核发送首字节前已持久保存的原资格申请消息 ID、规范请求摘要及原 S 目标代，须与原申请及当时的 S 绑定相符。
     - `queue_id` 核 S 为原命令及 E 原交付唯一持久接纳的同一队列项；恢复保留原项及其 FIFO 位置，不重新入队。
     - `receipt` 核该队列项实际首次写入的不可变终态回执，核原会话及代、S 身份、原命令及摘要、E 原交付、原队列项、实际终态、S 原提交切面和时刻；拒绝或终止还须核持久原原因。`writer_epoch` 须与原回执的实际终态提交代相等，并由 S 连续持久恢复履历证实该代是提交时的获准写者；外层 `receipt_id` 和 `commit_ns` 须与原回执相符。S₁ 入队、S₂ 接续原项并在合法稳定点首次提交、X 从 S₂ 查回时，申请代=1、提交代=2、应答代=2。申请代不必等于提交代，不把提交代改写为申请代或应答代。

     S 在同一只读切面核原申请、入队记录与终态回执相互引用，不重判或重签。已入队但未裁决为 `Undecided`，`execution_origin` 保留原 `request_ref` 和 `queue_id`，其中提交代、原回执及外层 `receipt_id`、`commit_ns` 均为 `null`。只有权威切面确证既无原入队记录也无结果才答 `NoRecord`，此时 `execution_origin`、`receipt_id`、`commit_ns` 均为 `null`。超时、传输错误或证据不可读不是 `NoRecord`；查询观察失败按 C07.7 保留 `last_known`、权威域和查询前沿。X 分开保存交换及其绑定、原申请及其绑定、队列引用和原收据。只有核过原命令、原交付与 `eligibility_ref` 的 `ExecuteCommitted` 才可用于执行。旧 `/1` 按原版本验，新版 `/2` 核证失败不降级到旧版。
   - **调用占有以实际获知 S 资格为下限。** X 按实际获知有效资格时的逻辑读数记 `first_known_ns`，保存该次交换的绑定序号及实际生效证据，后续重查不得重标或回填。在线占有和离线重验先核共同域或冻结映射，再核 `claimed_ns ≥ first_known_ns ≥ max(S 原提交时刻, 首次获知所用 S 绑定的实际生效时刻)`，其中 `claimed_ns` 取自原批。证据不足或原批时刻过早时保留原 `pending` 和责任；可以留存真实查回的资格证据，但不得推进到 `ExecutionReady`、取得调用占有或记为 H2 已推进，不换批或改写原时点。
8. **按持久状态续接，不按恢复动作重置。**

   | X 原状态 | 恢复后唯一动作 |
   |---|---|
   | 未接纳的新输入 | 在当前绑定下以同一原命令、精确条件及真实获知时间正常接纳；新绑定不是 S 执行资格。 |
   | `Accepted` 且持久确认尚未请求 S | X 核原命令、原 E 交付和未请求状态后，即可向当前 S 发起首次 `RequestConditionalExecution`；按第 7 条在发首字节前持久记录原请求和绑定。无需已有 S 资格。S 持久入队后才在本地稳定点独立判定；只有成功回执核验通过才可进入执行阶段。缺依赖不另造命令。 |
   | `ExecutionRequested`（可能已发） | 只向当前 S 查询原命令 ID、摘要、原交付凭据及原尝试。核到原 `ExecuteCommitted` 且满足第 7 条时序门，才将该命令推进至 `ExecutionReady`；确定拒绝／终止按原合同处理。`Undecided`、`NoRecord`、超时、缺档或不可核时保留原 pending 和最大责任，不重发资格申请，也不取得调用占有。 |
   | `ExecutionReady`（已持久保存 S 资格，尚无调用占有） | 保留原 S 资格，不再次申请。只有**同一原批的全部命令均为 `ExecutionReady`**、各自原件与时序门均可核，才以一个事务为原批首次且仅一次取得调用占有，整批转为 `MayHaveCalled`。同批 A 已就绪而 B 仍为 `ExecutionRequested`（包括查回 `NoRecord`）时，A 保持 `ExecutionReady`、B 保持原状态，全批新增占有为 **0**；不得部分取得占有或拆批。 |
   | `MayHaveCalled`（调用占有已持久提交） | 保留原资格与占有；不二次占有，不复制、重发或补发。simulation 只按同一原批和原提交锁走本地幂等事务，已提交则读回原结果。真实场所未知仍按 C07/C09 保留最大责任，真实 X 发送门与 #1401 不变。 |
   | `Observed` / 已完成 | 原命令、原应用、原时间、原收据可只读查询；相同内容重送读回原结果，异内容冲突。不重写责任、资格或原绑定。 |

   档案缺失、历史绑定不连续或原结果无法核验时，不以当前端点、其他代的同名记录、重算或仿真补齐。历史读取与活体写权是不同判断；活体仍只跑一套严格判据 #799/#804。

## 验收清单

由 #1411 随实施交付。故障窗由独立监督器在正式 launcher 拉起的域进程边界触发，验收以独立 oracle 和持久原件为准。

### 权威重绑与原件核证

- `authority_rebind_e_named_recovery`：真杀 E₁ 后仅 E 升 1→2，原库、原名、原 cut 不变；X 同库同纪元恢复，首个新交换收到真实 E₂ 的有效应答，B 权威读使用 E₂。核 E 的业务清单和来源授权、X 请求来源及源代、S 代、X 自身代、既有命令和收据原字节不变。
- `authority_rebind_e_release_origin`：真杀前由 E₁ 持久交付两笔，一笔 X 已接纳，一笔尚未接纳。重绑后，旧接纳保持 E₁ 绑定、字节不变；X 向 E₂ 查询第二笔且只新增一次接纳，E 不新增交付。重开后从 X 库核 E₂ 查询绑定和规范应答；从 `QueryCommand` 读回持久交付引用中的 E₁ 原代、原 cut、原收据 ID、命令摘要和原交付时刻。用预先独立保存的 E₁ 原件核等，不从 E 库事后补证。正式 launcher 须能用获准财务输入和 `logical-bar/1` 持久提交 `ReleaseExact` 并作新版应答；未具备则待 #1407 的时钟接入及相应新版接口，`TestOnly` 和 FIN `/6` 组件结果不销项。
- `authority_rebind_rejects_early_first_known`：E₁ 均在逻辑时点 10 交付：第一例 E₂ 在 20 恢复且绑定在 20 生效，X 前沿为 15；第二例 `recover_ns=20`、实际绑定在 30 生效，X 前沿为 25。即使两层原件都有效，在线接纳、重开校验和离线重验均须拒绝；不抬高 X 读数，也不以恢复时刻代替生效时刻。真实前沿满足下限后，才可按原合同再次尝试。
- `authority_rebind_s_named_recovery`：按 #2128 正式介质再准入和当前回执恢复 S₁，下一次到期业务交换只走真实 S₂；E 不升代、不改来源。另验 E/S 同次换代只追加一个双域向量，无部分提交。
- `authority_rebind_s_commit_before_reply`：真实 S₁ 持久提交 `ExecuteCommitted` 后、发出回复前真杀；独立证实 X 从未收到 S₁ 原包且仍为 `ExecutionRequested`。X 绑定 S₂ 后对原命令只读查回，不再次申请。核 `request_ref` 对应 X 发前持久保存的 S₁ 原申请，`queue_id` 对应原队列项，`execution_origin.writer_epoch` 为 S₁，信封与外层 `authority_epoch` 为 S₂。逐字节核 `execution_origin.receipt` 与独立封存的 S₁ 原收据相同，外层 `receipt_id`、`commit_ns` 与之相符。从 X 库核原申请及绑定、原命令、E 原交付、`eligibility_ref`、本次查询绑定和真实获知时点。
- `authority_rebind_s_enqueue_commit_after_recovery`：在 S₁ 已将原申请持久入队、尚未在稳定点提交终态时真杀，独立封存原申请、队列项和无终态的持久切面。S₂ 具名恢复后，先只读查回 `Undecided` 和原队列引用，无终态、无新增占有；再使同一队列项在合法稳定点首次提交 `ExecuteCommitted`。X 不重发申请，仅向 S₂ 只读查回；从两次查询及 X 持久引用核原申请与申请代=1、同一 `queue_id` 及原 FIFO 位置、最终提交代=2、两次应答代=2，终态收据字节与独立封存的 S₂ 原件相同。

  两个 S 正控都须预置真实获知能满足原批 `claimed_ns`、且同一原批最终全员就绪的轨迹。各窗断言目标命令恰一次原资格申请、一次 S 终态提交，原批**恰取得一次占有并原子提交为 `Observed`**；重开读回同一原批结果、命令状态及原收据，新增占有和业务提交均为零。不换批、不补造回包。首次获知落盘后，在同一 S 绑定下对同一原件做一次更晚的只读 `QueryExecuteCommitted`，留存两次观测，核回读的 `first_known_ns` 与首次获知绑定序号没有改写。两窗须有 TB-04-D/E 真实 S producer：按第 7 条核 E 原交付、持久入队、在稳定点首次提交并可按原件查回。未交付记待前置；[内存 S 夹具](../../rust/src/economic_session/exact_x_e2e_tests.rs#L153-L190) 和 `NoRecord` 安全留停不能销项。
- `authority_rebind_mixed_batch_no_record`：冻结同一 pending 批，A 已保存合法资格、状态为 `ExecutionReady`，B 持久为 `ExecutionRequested`；对端具名恢复并重绑后，B 的只读查询实得 `NoRecord`。断言 A 仍 `ExecutionReady` 且原资格不变，B 仍 `ExecutionRequested`，原批与最大责任不变；不重发 B、不拆批、全批新增占有和 `Observed` 提交均为 **0**。重开再核相同持久状态。此窗只判安全留停，不算标准 H2 推进。
- `authority_rebind_rejects_s_origin_downgrade`：在已完成重绑的新版会话中，对有效的 `/2` 查询应答 `ExecuteCommitted` 仅移除必填的 `execution_origin`，保留有效的外层应答信封、`authority_epoch` 和当前 S 绑定；预置若被调用即可成功的 `/1` 应答路径。断言 `/2` 直接拒绝，向 `/1` 发出的请求严格为 **0 次**；原 `pending` 与最大责任不变，无新增资格或调用占有。
- `authority_rebind_rejects_wrong_s_origin`：固定有效的 S₂ 外层应答信封和 `authority_epoch`、不可变原收据 `receipt` 及 S 连续持久履历，每例只改一项：把 `queue_id` 换为另一队列项的 ID；把真实提交代 2 错标为 1 或 3（3 为履历未达的越界代），或把真实提交代 1 错标为 2；保留原 `queue_id`，逐项分跑仅篡改内层 `request_ref` 的原申请消息 ID、规范请求摘要、原 S 目标代的三例。各例在线均不得从原 `pending` 取得资格或新增调用占有，不重发，保留原 `pending` 和责任；同形档案离线核证一律失败。
- `authority_rebind_rejects_early_s_claim`：分验在线留停与离线负控。在线：S₁ 在 15 提交后、回包前真杀，S₂ 查询绑定在 20 生效，X 从持久前沿 `last_bar=14` 实读原批 15；真实查回也须留停，不进 `ExecutionReady` 或 `MayHaveCalled`，无新占有或撮合，保留原批及责任。该留停单列专项，不计作 H2 已推进。离线分跑：① 原提交 15、绑定生效 20、`first_known_ns=20`、`claimed_ns=15`，仅因占有早于首次获知而拒绝；② 绑定生效 20、S 原提交 23、`first_known_ns=21`、`claimed_ns=25`，满足 `21 ≥ 20` 和 `25 ≥ 21`，仅因首次获知早于 S 原提交（`21 < 23`）而拒绝；③ 保留同一绑定下首次查回与更晚重查的两次观测证据，在两次观测均不晚于原批 `claimed_ns` 的档案中，仅将 `first_known_ns` 改为较晚重查时刻；即使时序不等式仍成立，也须因改写首次获知而拒绝。离线档案不充当在线读数。
- `authority_rebind_rejects_invalid_transition`：缺回执、过时的 `query-recovery`、跳代、跨域／库／会话、被替换的原件、错误原 cut 或配置、手填代、缺原 X 库、域未就绪或复核与使用间换主均拒绝；断言无新业务写或第二条路径。对原域库重复同名同请求取回原收据且不升代；保留同身份和有效代、只换部署库或篡改所引原切面，`current-recovery` 必须失败。旧端点或旧写者回复不得成为有效接纳。
- `authority_rebind_rejects_cross_arm_endpoint`：固定原 X 库、锁、本机监听地址和业务 `authority_profile`，分别只换 `e.socket` 或 `s.socket`，指向另一真实合法运行臂的对应 socket，两臂会话、域和应答代相同。即使新清单合法且指纹自洽，X 也须因**本库首写部署登记不符**在升代、监听和任何 E/S 交换前拒绝；换回原 socket 即可重开。另验离线负控：将事件绑定错指到另一条合法记录（例如仅 S 变代、E 应答代相同的两个绑定），原 socket 不可用时仍须用持久事件证据与绑定履历查出错绑，不向对端取证。
- `authority_rebind_reopens_at_commit_boundary`：在 X 绑定事务提交前、提交后报告前分别真杀；当次分别为零条和一条新增绑定，重开最终恰一条。旧行不变、旧业务不重复，无恢复的正常再启不追加。

### 原批的一次占有与恢复分类

`ExecutionReady` 落盘、`MayHaveCalled` 占有提交、同批 `Observed` 提交是三个边界，见文末源码锚点及 SPEC C07.5–6。以下两窗分别真杀；逐命令核杀前持久状态、原 S 资格、原批、占有转换和本地事务的提交数，不能只比最终外效计数。

- `recovery_execution_ready_before_own_attempt`：同一原批全员 `ExecutionReady` 已持久、`MayHaveCalled` 占有尚未提交时杀 X。核杀前有原 S 资格、零次占有；续接保留资格和原批，不再向 S 申请，按原批恰一次提交调用占有及 `Observed` 结果。
- `recovery_may_have_called_after_own_attempt`：占有已提交、本地模拟原子批尚未提交时杀 X。核原占有不变、恢复新增占有为零；只走原批幂等事务，成批提交恰一次，结果可读回。
- `recovery_accepted_requests_before_eligibility`：预置原命令已接纳、原 E 交付可核且 S 尚无队列项，重绑后实际观察到恰一次首次申请及持久入队。在 S 稳定点尚未提交有效成功回执前，X 不得进入 `ExecutionReady` 或取得占有；回执通过核证且满足时序时才推进原命令。同 ID 重读已持久请求不重发。
- `Observed` 按第 8 条核：同 ID 同内容只读回，异内容冲突。未知时保留最大责任。持久证据不得因换代而重标，也不得复活旧身份。

**专项安全留停：X 自己在 `ExecutionRequested` 后被杀。** 专项故障点是 X 已落盘原请求、尚未发出首字节，不是仅 E/S 换代且 X 保代。须先确认旧写者隔离并具备原址获准的新 `producer_epoch` 对旧批的只读路径；S 核新代对原会话、原 X 的查询权限，只允 `QueryExecuteCommitted`。保留原 `pending_epoch`、命令 `x_epoch`、原命令字节、摘要和原交付回执，不改旧批、不放宽写门或调用门。[主线待处理批次门](../../rust/src/history_simulation/runtime.rs#L767-L785) 拒绝带 pending 换代；只读路径未交付记待前置，启动拒绝不是安全留停通过。路径齐备后，R₁、R₂ 须各实得 S 的 `NoRecord`、资格申请零重发、无新占有或撮合，原批保持 pending 与原责任；在同一等待切面对拍六面，并如实记录 C 已获资格并推进的差异。这个结果只判专项安全通过。

### simulation H2：先核同轨迹，再验续跑和安全留停

1. **先冻结试验。** 在任何臂启动前，独立封存版本化计划：同一业务输入及修订、政策／模型、时钟及相位、随机种子、数值语义、调度、各臂部署、故障边界、比较规则和检查点。连续臂 C 不注入故障；独立恢复臂 R₁、R₂ 执行同一冻结故障轨迹。受信监督器按封存记录放行并在启动时绑定各臂实际进程与计划，记录真杀、旧写者退出、原址接续；不把已运行进程事后纳入。三臂逐一核实际完整输入和部署；只在比较副本剥离预登记的故障计划差异，不改原输入承诺、根或业务身份。
2. **同轨迹：R₁ 对 R₂。** 逐臂核持久原件、历史切面、根链、绑定、真实时钟和回执，再比六面：S 结构、各重 B 账及 latch、E 责任、订单／成交原件、物理持仓、外效历史。比较 E/B/X 业务表和行数，核相同写者履历和因果；固定逻辑读数下业务原件及六面逐字段相等，部署元数据各自核验，不作为业务差异。
3. **标准 H2：R₁、R₂ 分别对 C。** 每臂必须到达预登记的同一逻辑检查点。六面的业务值、来源纪元、身份、顺序和因果按稳定业务键逐字段比较；独立核业务原件、责任、外效与 AsKnown。恢复前已持久的原切面、回执与根在各自臂内保持原字节；写者履历须证明旧写者退出和原址交锁，恢复仅追加真实单步升代与对应回执，C 不得补造恢复记录。对写者代、绑定、实际获知或提交时点及其传递到的根等差异，按预先冻结的字段级规则，以独立事件／时钟观测逐臂核证并复算派生值；不把差异当改名或删字段。未达检查点、标准窗缺实际外效、差异不能归因或根与原件不符均失败。
4. **专项安全单列。** 对预先指定的留停窗，R₁、R₂ 在同一等待切面对拍六面和持久原件，各自对 C 如实列原批、责任、占有与外效差异，并记未到达的检查点。只按本专项的安全断言判定，不作为标准 H2 的通过条件。报告分别列同轨迹、标准 H2 和专项结果；缺具名前置记待验。H1、H3、H4 及各证据类恢复方法沿 ADR 0038。

## 受影响票与 blocking 边变化

| 票 | 承接或保持 |
|---|---|
| #2129、#1366、#1411、#1418 | #2129 为 #1366 子票，保持 #2129 → #1411；#1411 实装并验收，保持 #1411 → #1418，报告消费实际绑定与履历。 |
| #2127、#2128 | 各自保持 → #1411；分别提供路径无关业务版本及 S 当前回执合同。不把实现先后当作新增原生票边。 |
| #2079、#2077、#2082、#2130 | #2079 承接本域端点和原址再服务；有序关停和 E/B 具名回执沿相应 #1411 实施，#2082 为待合入的具名恢复交付项；#2130 接收不能证明连续性的运维诊断。 |
| #2120、#1401、#1407、#1422 | #2079 → #2120 保持，在线重拉另裁；真实发送者隔离不改；原精确交付与一次占有语义不改，#1411 消费该合同。 |
| #1323、#1340 | 不改 Destination ④、SPEC、资金或实际操作权限，无新增或删除原生边。 |

## 授权引用

本条依 #1323 Notes N-1 预授权判定。用户 2026-10-18 原话：「其实很多技术的东西 完全不需要我来做 我完全信任你的判断」。本票只为正式历史双跑选择有原件证明的恢复 seam，未开启真实场所调用、实盘权限或新资金政策；候选需非作者 R1–R8 独审通过才可落地。

## 受影响代码清单（主线基线）

- X：[持锁开库与模拟入口](../../rust/src/bin/x_execution_session.rs#L202-L212)、[X 的 epoch/profile 持久事务](../../rust/src/bin/x_execution_session.rs#L113-L162)、[既有冻结档验证与首写](../../rust/src/history_simulation/runtime.rs#L790-L864)、[逻辑前沿和接纳时序](../../rust/src/history_simulation/runtime.rs#L273-L295)、[请求信封与当前应答校验](../../rust/src/history_simulation/runtime.rs#L468-L528)、[接纳及 `QueryCommand`](../../rust/src/history_simulation/runtime.rs#L595-L640)。
- S 申请、批占有及夹具：[首次申请／已请求查询分派与写前状态](../../rust/src/history_simulation/runtime.rs#L682-L715)、[单命令就绪与全批占有事务](../../rust/src/history_simulation/runtime.rs#L729-L754)、[批结果与 `Observed` 同事务](../../rust/src/history_simulation/store.rs#L381-L396)、[同批混合状态及 `NoRecord` 夹具](../../rust/tests/history_simulation_entry.py#L296-L326)。夹具不是 TB-04-D/E 的真实 S producer。
- E/B：[域锁及现有 `init/recover/serve` CLI](../../rust/src/economic_session/service.rs#L1553-L1597)、[持久业务身份核对](../../rust/src/economic_session/store.rs#L993-L1004)、[原库恢复、升代与原 cut](../../rust/src/economic_session/store.rs#L1694-L1726)、[E 来源及操作授权](../../rust/src/economic_session/store.rs#L355-L395)、[E `/1` 查询核目标代并返回收据 ID 与时刻](../../rust/src/economic_session/finance.rs#L2347-L2407)。主线 CLI 尚无具名 `current-recovery`。
- launcher：[仅收 `--manifest` 与原有缺库初始化路径](../../rust/src/bin/production_session.rs#L251-L324)、[逐域启动、E/B 有效代传递与 X 装配接缝](../../rust/src/bin/production_session.rs#L371-L449)。原址续服的域库缺失门、具名恢复计划核验与 X 启动传证按本文交付，不能用现有初始化／启动成功替代。
