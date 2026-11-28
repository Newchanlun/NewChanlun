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
2. **来源授权不变，E/B 将当前 S 读取与历史核验分开。** E 的 `authorized_sources` 只管来讯来源、生产者、纪元与获准操作，不是 E 回复代或 S 写者代的副本。冻结的 X 源和操作集合逐项不变；变更须走既有版本化授权和迁移。E 仍在本域持锁入口核自己的代；B 的 E 目标代由 launcher 按同一获准装配传入，不从 X 的绑定取值。

   - **历史证据审计**：原库冻结 manifest、`manifest_hash`、E/B 业务根和已入账消息按原字节核验，绝不为换代改写。旧财务见证按各自落盘时保存的 S 写者代、原切面和依赖核验；从已归档的获准启动／恢复记录核对该代在当时属同一 S 权威，并用原 cut 和内容证据交叉核对；不能把见证自报的代直接当预期值，也不从当前 S 或静态 manifest 的首写代补值。S₂ 之后落盘的见证将来仍按 S₂ 核验。
   - **新财务读取**：#1411 的 E/B 财务读接线是正式 S 换代续跑的硬前置。launcher 按第 3 条核原 S 库和当前具名回执，确认 S 在原址以获准代就绪，再经受控启动输入向 E 和每个 B 传入有效代及其原库、会话及代、S 权威和恢复证据；未换代也须核获准部署及当前代。`PrepareDecision`、`Reserve`、`CommitDecision` 的当前 S 请求、应答验证和后续内容读取都用这一运行时绑定，实用代和原切面一并写入财务见证。缺绑定、错绑定或 S 未就绪即拒绝新财务写入；不取回包自报代、不回退首写代，不修改冻结 manifest 或历史见证。
   - **提交门**：每个 E/B 写者在接纳财务写操作时登记在途许可；涉及 S 读取的操作须在读取前取得许可，并锁定该次读取绑定，直到本域事务持久提交或明确中止才销记。许可覆盖读后尚未开事务、正在提交及结果待查明的窗口。换代封门后不发新许可，原许可只可在旧代下完成或中止。E/B 在本域最终提交门核自己的写者代、该操作仍持有效许可、读取见证与许可所钉 S 代相符；被撤销或无法核实就回滚。超时、发送停止指令或只读到一次当前代都不能证明排空。
   - **换代门**：任何 S 写者换主前，会话治理由可信 launcher 先封住 E 和所有 B 的财务写准入及旧装配再启动，再逐域确认在途财务操作全部持久提交或明确中止（进程失联时须先隔离旧写者，再从原库核清提交或回滚）。launcher 只在取得绑定本会话、原库、S 旧代与本次换代的完整排空证据后，才授权第 3 条提交新 S 代；任何域未清点完、证据缺失或未能维持封门，不得升代。旧许可在换代后不能提交；仅 S₂ 持久生效、原址就绪且各域核得新绑定后才重新开放。该门只用于会话换代编排，域事务仍各自提交，不共享事务或跨域持锁。

### 先核原回执，再由 X 本地原子续接

3. **具名回执只由原域库出具。** 已授权的域运维确认旧写者退出后，以该域原 bin、原配置、首写登记所绑定的同一域库和独占锁正式恢复。S 还须满足第 2 条换代门；旧 S 退出不能替代 E/B 排空，独立执行恢复入口也不能绕过。E/B 的 `economic-recovery/1` 请求是封闭记录：`schema_revision`、`recovery_id`、`domain_id`、`session_id`、`session_generation`、`manifest_hash`、`from_epoch`、`cut`；`cut = {domain_id, commit_seq, root_hash}` 绑定原库恢复前最后持久提交。S 的 `s-recovery/1` 同样按具名身份核 S 域、会话及会话代、`from_epoch`、旧 `generation/structure_cut/index_frontier`、冻结的业务配置和 `clock_event_id`。回执为 `NamedRecoveryReceipt {request, writer_epoch, recover_ns}`，内嵌完整原请求；X 只消费 E 与 S 的原回执，B 的回执不授权 X。

   - **`recover-named` 提交。** 在持锁域事务中先核原库的配置、切面与当前 `from_epoch`；S 还核本次换代授权确来自第 2 条持续封门的装配，缺授权不写。以域已核时钟取得不早于该切面已提交事实的 `recover_ns`，再同时提交 `writer_epoch = from_epoch + 1`、该代恢复履历和同一 `recovery_id` 的原回执。不改原业务 cut；同名同请求只读回原件，不二次升代，同名异请求拒绝。
   - **`current-recovery` 核证。** 仍持同一域库的独占锁，在同一只读切面核首写部署登记、持久域与业务身份、规范原请求和原回执逐项相符；以原库持久的提交或结构索引核原 cut，以持久恢复履历核该次 `from_epoch → writer_epoch` 和 `recover_ns`，并要求回执代仍等于持久当前写者代。原 cut 取恢复原件所绑定的历史切面，不能用当前末尾切面或计划值替代。缺库、跨库／跨域／跨会话、错误原切面、旧代、收据或履历不符均拒绝，不建库、不升代、不开放接客。
   - **装配取证。** S 升代的封门与排空在该升代提交前完成，不等到装配取证。正式 launcher 在整会话停止后，按受检域的获准部署，用原域 bin 对原库及原请求直接执行 `current-recovery`。计划只定位请求；手写代、普通 `query-recovery` 历史回执、socket 应答和 launcher 日志均不授予当前资格。受检条目拒绝则停止装配，不回退到 manifest 自报代；未换代的域保留现有合法代。具名 E/B 入口与装配由 #2082／#1411 待实施验收，S 入口由 #2128 承接。
4. **launcher 转交证据，X 决定本地提交。** launcher 将通过当前核验的完整原回执、以原域标识绑定到已验证的生产装配，经其控制且不向接客端点暴露的启动输入交给 X；不写 X 库、不拼不同计划的回执，也不把私有通道当成对手工运行路径的授权。本轮指定的 E/S 必须通过各自原有准入、取得本域锁并按所核有效代完成启动，launcher 才交本次重绑输入，X 持久化后才发布可交换状态；X 失败不改 E/S 的持久代，E/S 不反向等待 X 提交，不持有跨域锁。其他域的启动门不由 X 替代。核验后对端退出、未按该代启动或又升代时，活体交换仍严格验证唯一当前绑定，失败不热重绑；在线单域重拉归 #2120。
5. **部署首写登记不随权威换代改写。** 新格式将获准部署清单与业务配置分开。X 初建时在同一持久事务登记业务 `authority_profile` 与独立的部署版本和指纹；部署指纹按该版本绑定获准清单的规范字节，至少覆盖 X 库、锁、X 的 `socket`、`e.socket`、`s.socket` 的规范路径和角色。E/S 的具名恢复也须按各自原库首写登记核本域库、锁、服务端点与角色。重开须先核当前获准部署与原库登记相等；清单自洽或对端身份相同不能替代原登记。缺项、未知版本或不符，在升代、监听和首次交换前拒绝，不补登、不重绑部署。业务 `authority_profile` 保留模型、会话及代、X 身份及来源、E/S 权威向量、消息协议、条件清单及资源界；部署路径、版本与指纹不进入业务档、业务原件、根或回执。

   正式 launcher 在首开服务前将会话及代、部署版本／指纹和各域库角色另行持久登记在域库之外。续服在拉起任何域前，用该登记与同批存活域证据核原库清单；已登记的域库缺失即拒绝，不能走 `init`。库外登记不替代各原库的本地校验，也不授权从归档迁址续服。

   保留创世业务档；每次重绑追加一条 `x-authority-binding/1`，包含会话及代、X 原身份、本次与父绑定序号、完整旧/新 E/S 权威向量及每项变更的精确规范业务原回执。回执按已登记业务版本核验；路径、PID、墙钟旁证与端点 owner 不进业务履历，也不能借摘要传入。有效档由有唯一前驱的最后一条记录导出；除目标权威代外的业务字段与创世档逐项相等。两域同次换代按固定 E、S 顺序形成一个向量。
6. **单步、幂等、无补造。** X 持自己的原 writer lock，在 SQLite 持久事务内核原业务档、部署绑定、历史和 pending，核回执域/会话、业务配置与创世绑定相符、域本地对原 cut 的核验成立、`from_epoch` 等于该项当前绑定、`writer_epoch=from_epoch+1` 后才原子追加并激活。启动输入指定恢复而 X 原库缺失、原回执缺项、回执被篡改、回退、跳代、跨库或跨会话，一律拒绝，不 init、不改历史、不接新业务。同一已提交的绑定与原回执重开只读回原记录，不重复追加；同一转换不同内容拒绝。提交前被杀则从先前尾部原样重试，提交后未报告则按重开规则。若域已再次升代而 X 没有接上前代，单份当前收据不足以证明连续链；保留旧库和责任并按 #2130 报告缺口，不补造中间记录或把陈旧收据当作当前。不在本合同引入多跳桥接。#1411 的新版正式实验从空会话首写绑定新格式；旧格式继续按原登记版本读取和同址续服，不靠 `serve` 或 `recover` 就地升版。离线验证按原版本和归档的原件、回执、依赖及部署记录核证，不接旧 socket、不从现态补件。

### 旧交换沿原链核证，新的网络交换只走新代

7. **当前应答与历史原件分开核证。** 活体请求、应答只走当前绑定，严格核会话、源/生产者/纪元、因果和命令原件。X 为接纳、S 请求、执行证据和本地占有持久保存各事件实际使用的绑定序号、相关规范请求/应答及命令、批次和收据的因果原件；S 资格请求须在发出首字节前持久化原请求和绑定。重开、`QueryCommand` 与离线重验按事件所指的实际绑定复核，不用当前值补旧因果，也不因旧代曾在链中出现就放行。

   请求与应答的共同 payload 字段是 `protocol`、`session_id`、`session_generation`、`authority_id`、`authority_epoch`、`binding_seq`、`binding_digest`、`command_id`、`command_hash`、`command` 和 `release_receipt_id`。请求另有 `op`；应答另有 `state`、`receipt_id`、`commit_ns`。E 查询的 `release_receipt_id` 为 `null`；S 往返携 E 原回执 ID。请求的 `authority_epoch` 是目标代，应答的是实际当前应答代；原提交代只从内层原件取得。

   **交换承诺完整绑定。** 创世绑定序号为 `"0"`，此后每条恰增一，wire 用十进制字符串；按冻结的规范编码和带版本域隔离的摘要，`binding_digest` 承诺会话及代、X 原身份及来源、该序号、父绑定摘要（创世为 `null`）及完整 E/S 权威身份和代向量。每次新版 E/S 交换将序号与摘要纳入请求 payload 和应答 payload；应答须原样回显，并用信封因果引用承诺原请求 ID 和 payload 摘要。X 在线核两字段与当前绑定相等，离线从创世和连续履历重算绑定摘要，核事件所指记录和归档请求／应答的两字段相等，再重算双向信封及请求因果引用。任何单独改指另一合法记录的事件都必拒，包括同一逻辑时点、E 代不变而 S 升代的 E 查询。绑定承诺随查询走，不改原 E 交付、原 S 申请或已提交业务原件；同一原 S 请求的引用一直按其首次申请绑定验证。

   - **E 查询与独立签发。** 新版首写冻结 E/S 的 `x-exact-authority/2` 合同（含共同绑定字段）。`QueryReleasedExact` 应答新增必有的 `release_origin` 和 `release_evidence`。E 的写者在持锁 `ReleaseExact` 事务中，以仅 E 域持有的签名私钥为原交付签发凭证，与 `ReleasedExactReceipt` 一并持久化，提交前不外发。签名覆盖协议用途／版本、签发键 ID、会话及代、E 身份、原命令 ID 和规范摘要、`release_receipt_id`、原 `E_epoch`、原 `E_cut = {domain_id, commit_seq, root_hash}`、原 `commit_ns` 及完整原回执规范字节。签名和验签键登记作为核证旁证留存，不进入所签的原收据或原 cut 的根计算。查询在同一只读切面核原命令、原 `ReleaseExact`、原回执与签名原件相互引用；`ReleasedExact` 返回原签发凭证（含完整原回执和签名）及 `release_origin = {writer_epoch, cut}`，不重签或重标原代。外层 `receipt_id` 与 `commit_ns` 取原回执，外层信封与 `authority_epoch` 核本次绑定。`NoRecord` 和 `Unsupported` 的两新增字段均为 `null`，不接纳；交付存在而原件缺失是核证失败，不能答 `NoRecord`。

     **原交付信任锚。** 获准部署在接客前经独立于 X 请求的受控装配，向 X、S 配置 E 验签公钥、签名算法、键 ID 及其 E 身份／会话及代的绑定；各自将验签登记持久化在本域，重开先核原登记。X 请求不能新增或更换信任锚，E 私钥不出 E 域。本版不在恢复路径轮换签名键；E/S 换代不改变历史验签登记，缺原登记或不符则拒绝，不能向 E 在线补取信任锚。

     X 用原登记验签，核原交付代在同一 E 的已核绑定链内且不晚于应答代，并核原切面、原命令与原收据和签名内容逐项相符。原凭证、交付因果引用与查询绑定及规范请求／应答同事务落库；`QueryCommand` 从原持久引用读回代与切面，不能从当前 profile 补值。主线的 [`query_command`](../../rust/src/history_simulation/runtime.rs#L595-L609) 从当前 profile 取代、不返回原 cut。
   - **时钟下限。** 启动前冻结共同时间域、各读数来源、逻辑坐标及相位；不同原时间域只有存在已核、预先冻结的显式单调映射时才可比较，裸数相等不构成证据。对每个绑定序号保存实际生效证据：创世用获准初始记录，重绑用受信调度器记录实际启用时点，不早于对应恢复回执的 `recover_ns`，后者不能代替启用时点。E 接纳、重开校验、离线重验均按**本次查询实际使用的绑定**核 `first_known_ns ≥ max(原交付 commit_ns, 本次查询绑定生效时刻)`，保留原读数并核 `received_ns ≤ first_known_ns ≤ commit_ns` 的本地接纳相位。缺证、共同域／映射不符或本地前沿过早即拒，不补值、不抬高读数。
   - **S 申请和查询。** `RequestConditionalExecution` 和 `QueryExecuteCommitted` 都携同一 E 原签发凭证 `release_evidence`。S 在受理或查回前按本域原信任登记验签，并核会话及代、E 身份、原命令、原交付代、原切面、回执 ID／时刻及原回执规范字节；无签名、错键或任一字段不符即拒绝。首次受理在同一 S 事务落盘原申请、完整凭证、验真登记版本及键 ID、原 FIFO 队列项；中断不留半条。S 重开从原登记和完整原件重验，不信曾验真标记，不向 X 补件。稳定点按 [SPEC C09.5](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L328) 只取有限本地证书和 S 数据，照原 FIFO 判定，E/RPC／场所调用为零。重复申请不新增队列项；只读查询不入队、不裁决。
     - **业务身份与逐臂旁证**：`business_request_ref` 由版本化规范编码的固定字段派生：原会话及代、S 权威身份、原命令 ID 与完整规范内容、E 身份及原交付业务内容（原收据 ID、交付代、切面、实际提交时刻及完整原回执）。不输入传输消息 ID、查询序号、部署路径、验签登记、键 ID／公钥、完整签名凭证或其摘要。原命令身份相同而业务内容不符即冲突，不得形成第二个申请；原队列项、业务收据和跨臂终态因果引用只使用该业务身份及原业务字段。
     - **首次申请原链**：每臂另存 `request_ref = {message_id, payload_hash, target_epoch}`，指向 X 发出首字节前落盘的原始申请信封及其当时的 S 绑定；用原始规范字节重算。该引用仅在臂内对账，不能进入业务 ID、业务根或跨臂因果比较。原 `release_evidence` 仍原样传送，在旁证区登记为 `auth_attestation` 的 E 签发证据：从 E 已签原交付、本请求命令和业务字段重算 `business_request_ref`，逐臂核 E 原签名及部署键登记；S 签发旁证直接承诺 `business_request_ref`，也只在签发臂按原部署键核验。不得用业务摘要替代任何一次验签。
     - **应答引用**：S 应答外层信封与 `authority_epoch` 按当前 S 绑定核验。终态的 `execution_origin = {business_request_ref, request_ref, queue_id, writer_epoch, receipt}` 同时指向业务申请、臂内原申请及原队列项，保留原 FIFO 位置。S₁ 入队、S₂ 首次提交、X 从 S₂ 查回时，申请代=1、提交代=2、应答代=2；三者各核其证，不把提交代改标为申请代或应答代。

     **终态原件。** S 首次提交 `ExecuteCommitted`、`Denied` 或 `Aborted` 时，在同一本域事务落盘不可变业务回执、可复核的原提交切面和 S 的版本化签名原件；持久提交后才可对外提供，换代后只返回原件，不重签、不重新裁决。原提交切面须有可核的前驱证据，能从 S 持久索引及追加式队列历史证明该原项首次写入此终态，原提交代须与连续写者履历相符。签名用独立于 E/X 的本域权威密钥，覆盖用途／版本、键 ID、会话及代、S 身份、原命令及 E 交付、`business_request_ref`、原 `queue_id`、终态类别、原提交代、原提交切面和完整业务回执；`ExecuteCommitted` 必填原 `receipt_id/commit_ns`，外层同值。`Denied/Aborted` 必填持久原原因，内外的成功资格字段 `receipt_id/commit_ns` 必须为 `null`；原提交切面仍有持久队列提交位置。业务切面承诺不可变业务事实，不含签名旁证，避免签名与根相互派生。获准部署独立向 X 预置并持久保留绑定 S 身份及会话代的验签算法、键 ID 和公钥，换代不轮换本版原键，私钥不出 S 域。

     **每次 S 只读查询先登记观察。** X 从原库分配严格单调递增的 `obs_seq`，在发送每次 `QueryExecuteCommitted`（包括超时后重查）首字节前，原子落盘该序号、绑定及规范查询信封；重开从持久序列继续，不因绑定变化、未发出或查询失败复用序号。序号用规范十进制字符串，进入本次查询 payload 和 S 签名，但不改原申请、`business_request_ref` 或 FIFO；首次申请的直接应答不用观察序号（`null`），不得冒充查询应答。

     **本次观测签名与切面。** 依[接口的查询前沿合同](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/INTERFACE-CONTRACTS.md#L41)，S 从同一持久只读切面核原申请、入队记录及结果，返回 `query_frontier`（会话及代、S 身份及当前应答代、`structure_cut/index_frontier`、持久队列序位）及承诺该前沿和该序位不可变队列根的切面标识。已入队未裁决答 `Undecided`，`execution_origin` 保留业务及臂内申请引用和队列项，提交代与原回执为 `null`；同一切面确证原入队和结果都不存在才答 `NoRecord`，其 `execution_origin = null`。两种状态的 `receipt_id/commit_ns` 均为 `null`。S 对每次查询应答及首次申请的直接状态应答签署独立于终态原件的观测原件，覆盖本次查询摘要、`obs_seq`、当前绑定、应答状态、`execution_origin`、前沿和切面标识，终态还承诺所引原件。查询切面不是终态提交切面；后二者均须可核。

     **X 核证并归档。** 在线先核当前信封及请求因果。对查询应答，从发送前的持久查询读取预期序号，严格要求 S 观测签名内的 `obs_seq` 精确相等，不以回包自报值作为预期；对首次申请的直接应答，核其签名所承诺的原申请摘要和空序号。核观测签名、适用的终态签名、臂内原申请链接、原队列身份和相应切面后，同事务原样归档原件、相应切面证明、规范交换与业务走向。对终态核原提交切面中的首次终态及其身份；对非终态从观测切面核确实无原入队或同一原项尚无终态。S 必须保留可按两类切面复核的持久历史，X 正式归档须保有复核所需原证据；离线用发送前登记、原信任键和正式路径归档原件重算并重复这些检查，无须连接 S，也不以夹具单独封存的对照件或后来读数替代。只验证信封、写者履历或签名而无法核原切面，均不算核证。已验证原件与内层转述的队列项、提交代、原申请引用不一致时，分别报 `SOriginQueueMismatch`、`SOriginCommitEpochMismatch`、`SOriginRequestMismatch`。

     超时、传输错误或证据不可读不是 `NoRecord`；按 C07.7 报观察未知或不可用，保留 `last_known`、权威域与最近已核前沿，不伪造本次观测。X 分开保存交换及其绑定、原申请及其绑定、队列引用和原收据。只有核过原命令、原交付与 `eligibility_ref` 的 `ExecuteCommitted` 才可用于执行。旧 `/1` 按原版本验，新版 `/2` 核证失败不降级。
   - **调用占有以实际获知 S 资格为下限。** X 按实际获知有效资格时的逻辑读数记 `first_known_ns`，保存该次交换的绑定序号及实际生效证据，后续重查不得重标或回填。在线占有和离线重验先核共同域或冻结映射，再核 `claimed_ns ≥ first_known_ns ≥ max(S 原提交时刻, 首次获知所用 S 绑定的实际生效时刻)`，其中 `claimed_ns` 取自原批。证据不足或原批时刻过早时保留原 `pending` 和责任；可以留存真实查回的资格证据，但不得推进到 `ExecutionReady`、取得调用占有或记为 H2 已推进，不换批或改写原时点。
8. **按持久状态续接，不按恢复动作重置。**

   | X 原状态 | 恢复后唯一动作 |
   |---|---|
   | 未接纳的新输入 | 在当前绑定下以同一原命令、精确条件及真实获知时间正常接纳；新绑定不是 S 执行资格。 |
   | `Accepted` 且持久确认尚未请求 S | X 核原命令、原 E 交付和未请求状态后，即可向当前 S 发起首次 `RequestConditionalExecution`；按第 7 条在发首字节前持久记录原请求和绑定。无需已有 S 资格。S 持久入队后才在本地稳定点独立判定；只有成功回执核验通过才可进入执行阶段。缺依赖不另造命令。 |
   | `ExecutionRequested`（可能已发） | 只向当前 S 查询原命令、原交付及原申请。已核的 `ExecuteCommitted` 满足第 7 条时序门才写 `ExecutionReady`；已核的 `Denied/Aborted` 在同一 X 事务原样归档 S 终态原件及观测，并标记该命令为不可逆的终态拒绝，保留原类别、原因和批次，绝不转 `MayHaveCalled` 或作为撮合输入。`Undecided`、`NoRecord`、超时、缺档或不可核仍为未决，保留原 pending 和最大责任，不重发、不取得调用占有。 |
   | `ExecutionReady`（资格已落盘）或同批含已核终态拒绝 | 只有**原批全员都有确定结果**（合格的 `ExecutionReady` 或已核终态拒绝）才可推进。存在未决成员时，即使同批已有就绪或已拒，整批仍不新增占有，不拆批或换批。全拒批没有调用占有；混合批仅为就绪成员一次原子取得占有，保留原批和原顺序，拒绝成员不参与撮合。 |
   | 终态拒绝（已落盘） | 重开从原归档读回同一 S 终态及原原因；不得再次申请、改变终态或取得调用占有。只要原批尚未结案，该成员按已拒参与原批结案，不阻塞其余有确定结果的成员。 |
   | `MayHaveCalled`（调用占有已持久提交） | 保留原资格与占有；不二次占有，不复制、重发或补发。simulation 只按同一原批和原提交锁走本地幂等事务，已提交则读回原结果。真实场所未知仍按 C07/C09 保留最大责任，真实 X 发送门与 #1401 不变。 |
   | `Observed` / 已完成 | 原命令、原应用、原时间、原收据可只读查询；相同内容重送读回原结果，异内容冲突。不重写责任、资格或原绑定。 |

   **确定性结案。** 就绪成员依原批走既有本地模拟占有及幂等执行；全拒批跳过占有，不给撮合传入任何被拒命令。两种情形都推进同一个原批／bar，按原顺序写确定的逐命令结果（逐笔引用正式归档的原拒绝证据；仅执行成员转为 `Observed`），将批结果、模拟状态和时钟推进、`pending_batch` 与 `pending_epoch` 的同时清除放入同一 X 持久事务。已归档拒绝不重写；如全拒批最后一个终态入账即可结案，拒绝入账与批结案同事务提交。事务未提交则保留原 pending，重开按持久状态接续；已提交则从 `QueryCommand/QueryBatch` 读回同一拒绝与结果，同内容重送只读，后续批次及新接纳正常推进。X 结案不代 E 释放责任；经济责任只走既有核证处置。

   档案缺失、历史绑定不连续或原结果无法核验时，不以当前端点、其他代的同名记录、重算或仿真补齐。历史读取与活体写权是不同判断；活体仍只跑一套严格判据 #799/#804。

## 验收清单

由 #1411 随实施交付。故障窗由独立监督器在正式 launcher 拉起的域进程边界触发，验收以独立 oracle 和持久原件为准。

### 权威重绑与原件核证

- `authority_rebind_e_named_recovery`：真杀 E₁ 后仅 E 升 1→2，原库、原名、原 cut 不变；X 同库同纪元恢复，首个新交换收到真实 E₂ 的有效应答，B 权威读使用 E₂。核 E 的业务清单和来源授权、X 请求来源及源代、S 代、X 自身代、既有命令和收据原字节不变。
- `authority_rebind_e_release_origin`：真杀前由 E₁ 持久交付两笔，一笔 X 已接纳，一笔尚未接纳。重绑后，旧接纳保持 E₁ 绑定、字节不变；X 向 E₂ 查询第二笔且只新增一次接纳，E 不新增交付。重开后从 X 库核 E₂ 查询绑定和规范应答；从 `QueryCommand` 读回持久交付引用中的 E₁ 原代、原 cut、原收据 ID、命令摘要和原交付时刻。用预先独立保存的 E₁ 原件核等，不从 E 库事后补证。正式 launcher 须能用获准财务输入和 `logical-bar/1` 持久提交 `ReleaseExact` 并作新版应答；未具备则待 #1407 的时钟接入及相应新版接口，`TestOnly` 和 FIN `/6` 组件结果不销项。
- `authority_rebind_rejects_early_first_known`：E₁ 均在逻辑时点 10 交付：第一例 E₂ 在 20 恢复且绑定在 20 生效，X 前沿为 15；第二例 `recover_ns=20`、实际绑定在 30 生效，X 前沿为 25。即使两层原件都有效，在线接纳、重开校验和离线重验均须拒绝；不抬高 X 读数，也不以恢复时刻代替生效时刻。真实前沿满足下限后，才可按原合同再次尝试。
- `authority_rebind_s_named_recovery`：按 #2128 正式介质再准入和当前回执恢复 S₁，下一次到期业务交换只走真实 S₂；E 不升代、不改来源。用原 E/B 库、原冻结 manifest，在 S₂ 就绪后启动一笔全新的财务决策，实际推进 `PrepareDecision → Reserve → CommitDecision`，从三段持久收据与见证核当次 S 读取和证据均为 S₂；重开后再按 S₁ 和其原切面审计换代前的财务见证，并按 S₂ 核新见证，原库 `manifest_hash` 和旧证据仍逐字节不变。负控只换成陈旧代、错域绑定或缺核验输入，均不能提交新财务动作；也不能以 S₂ 代覆盖 S₁ 历史见证。另验 E/S 同次换代只追加一个双域向量，无部分提交。
- `authority_rebind_s_verifies_e_release_offline`：用独立封存的 E₁ 原签发凭证入队，关闭 E 通路后真杀并重开 S 原库至 S₂；从 S 库重验原签名与验真登记，在一个稳定点推进原项，E/RPC／场所调用计数均为零。分别只改原交付代、切面、收据字节或原签名，及用 X 自签键替换签名；每例拒绝、无新队列项，且不向网络查证。模拟在原件与队列项共同提交前中断，重开不能读到半条；只保留验真标记而损坏完整原件，不能取得资格。
- `authority_rebind_s_finance_drain_before_epoch`：在 E 与各受测 B 已读成功 S₁、尚未提交的窗口请求换代，分别卡在本域事务开启前及提交前。保持任一在途项未清时，断言新财务写不能获许可、S₂ 未持久生效；分跑让在途项在 S₁ 下提交和明确中止，排空后才允许 S₂ 生效。记录各本域持久提交／回滚结果及换代顺序；尝试恢复旧许可提交必由 E/B 提交门拒绝，缺任一域排空证明必由换代门拒绝。重开原库验证没有 S₂ 生效之后才落盘的 S₁ 财务提交，S₂ 新写可推进。
- `authority_rebind_s_observation_frontier`：在同一绑定下分别使同一命令在两个持久切面答 `NoRecord`、使同一入队未裁决命令在两个切面答 `Undecided`。各组前沿及切面标识可区分，断网从正式归档核回原状态，`commit_ns/receipt_id` 均为 `null`。错接合法切面标识或证据、缺前沿、填占位终态字段均拒绝。另在同一绑定和业务身份下，X 预登记两次查询 `obs_seq=1,2`；将第一次合法签发的完整 `NoRecord` 应答交给第二次，在线及离线均拒。再用第二次请求重封外层而保留第一次签名原件，须在外层验证通过后因签名内序号与发前登记不符而拒；重开继续分配下一序号，正常新应答通过。
- `authority_rebind_s_commit_before_reply`：真实 S₁ 持久提交 `ExecuteCommitted` 后、发出回复前真杀；独立证实 X 未收到 S₁ 原包且仍为 `ExecutionRequested`。X 绑定 S₂ 后只读查回，不再次申请。核 `request_ref` 指原 S₁ 申请，`business_request_ref` 按原业务内容重算，`queue_id` 指原队列项，内层提交代为 S₁、外层应答代为 S₂、收据及成功字段为原值。从 X 库核原申请、原绑定、命令、E 交付、`eligibility_ref`、本次观察及实际首次获知。
- `authority_rebind_s_terminal_archive`：对三种终态分别从正式 S 写入、查询、X 验签及落盘路径取证，断网重开 X，只用归档原字节和原登记核 S 签名、首次终态及原提交切面。成功验原 `receipt_id/commit_ns`；拒绝或中止验原原因且成功字段为空。正确原包在另一当前代查询仍可核；独立对照只用于确认归档字节等于 S 原件。分别破坏终态签名、改引真实但不含该终态的切面或移除切面原证，须拒绝，不能以合法观测签名或写者履历替代。
- `authority_rebind_s_enqueue_commit_after_recovery`：在 S₁ 已将原申请持久入队、尚未在稳定点提交终态时真杀，独立封存原申请、队列项和无终态的持久切面。S₂ 具名恢复后，先只读查回 `Undecided` 和原队列引用，无终态、无新增占有；再使同一队列项在合法稳定点首次提交 `ExecuteCommitted`。X 不重发申请，仅向 S₂ 只读查回；从两次查询及 X 持久引用核原申请与申请代=1、同一 `queue_id` 及原 FIFO 位置、最终提交代=2、两次应答代=2，终态收据字节与独立封存的 S₂ 原件相同。

  两个 S 正控都须预置真实获知能满足原批 `claimed_ns`、且同一原批最终全员就绪的轨迹。各窗断言目标命令恰一次原资格申请、一次 S 终态提交，原批**恰取得一次占有并原子提交为 `Observed`**；重开读回同一原批结果、命令状态及原收据，新增占有和业务提交均为零。不换批、不补造回包。首次获知落盘后，在同一 S 绑定下对同一原件做一次更晚的只读 `QueryExecuteCommitted`，留存两次观测，核回读的 `first_known_ns` 与首次获知绑定序号没有改写。两窗须有 TB-04-D/E 真实 S producer：按第 7 条核 E 原交付、持久入队、在稳定点首次提交并可按原件查回。未交付记待前置；[内存 S 夹具](../../rust/src/economic_session/exact_x_e2e_tests.rs#L153-L190) 和 `NoRecord` 安全留停不能销项。
- `authority_rebind_mixed_batch_no_record`：冻结同一 pending 批，A 已保存合法资格、状态为 `ExecutionReady`，B 持久为 `ExecutionRequested`；对端具名恢复并重绑后，B 的只读查询实得 `NoRecord`。断言 A 仍 `ExecutionReady` 且原资格不变，B 仍 `ExecutionRequested`，原批与最大责任不变；不重发 B、不拆批、全批新增占有和 `Observed` 提交均为 **0**。重开再核相同持久状态。此窗只判安全留停，不算标准 H2 推进。
- `authority_rebind_terminal_rejection_settles_original_batch`：分跑 `Denied` 与 `Aborted` 组成的全拒批、同含成功和两种拒绝的混合批。验原件和终态同事务落盘；注入结案事务中断，重开无部分批结果或单独清除一个 pending 字段。续跑按原批结案，拒绝命令从未被占有或作为撮合输入；全拒零占有，混合批只占有成功成员一次。重开读回原拒绝与同一批结果，新接纳及后续批次可推进；另验有一成员未决时保留整批及责任、占有仍为零。
- `authority_rebind_rejects_s_origin_downgrade`：在新版重绑会话中，从有效 `ExecuteCommitted` 移除必填的 `execution_origin`，按该坏载荷重封外层应答，保留当前 S 绑定，并预置若调用即可成功的 `/1` 应答路径。断言 `/2` 在外层通过后拒绝，`/1` 请求为零，原 pending 与责任不变，无新增资格或调用占有。
- `authority_rebind_rejects_wrong_s_origin`：固定当前 S₂ 绑定、原查询及其因果、真实签名原件和 S 连续履历。每例只改内层一项：`queue_id` 换另一项；提交代 2 错标为 1 或越界 3，或 1 错标为 2；`request_ref` 的原申请消息 ID、payload 摘要、原 S 目标代逐项篡改。**每例按修改后的 payload 重算外层 `payload_hash` 和应答 ID**，先显式断言外层及请求因果合法，再对照已核原件和发前原申请，断言精确命中 `SOriginQueueMismatch`、`SOriginCommitEpochMismatch` 或 `SOriginRequestMismatch`；不能以外层失败或笼统验签失败算通过。在线及离线都须命中目标拒因，保留 pending 和责任，不新增资格或占有，不重发。
- `authority_rebind_rejects_early_s_claim`：分验在线留停与离线负控。在线：S₁ 在 15 提交后、回包前真杀，S₂ 查询绑定在 20 生效，X 从持久前沿 `last_bar=14` 实读原批 15；真实查回也须留停，不进 `ExecutionReady` 或 `MayHaveCalled`，无新占有或撮合，保留原批及责任。该留停单列专项，不计作 H2 已推进。离线分跑：① 原提交 15、绑定生效 20、`first_known_ns=20`、`claimed_ns=15`，仅因占有早于首次获知而拒绝；② 绑定生效 20、S 原提交 23、`first_known_ns=21`、`claimed_ns=25`，满足 `21 ≥ 20` 和 `25 ≥ 21`，仅因首次获知早于 S 原提交（`21 < 23`）而拒绝；③ 保留同一绑定下首次查回与更晚重查的两次观测证据，在两次观测均不晚于原批 `claimed_ns` 的档案中，仅将 `first_known_ns` 改为较晚重查时刻；即使时序不等式仍成立，也须因改写首次获知而拒绝。离线档案不充当在线读数。
- `authority_rebind_rejects_invalid_transition`：缺回执、过时的 `query-recovery`、跳代、跨域／库／会话、被替换的原件、错误原 cut 或配置、手填代、缺原 X 库、域未就绪或复核与使用间换主均拒绝；断言无新业务写或第二条路径。对原域库重复同名同请求取回原收据且不升代；保留同身份和有效代、只换部署库或篡改所引原切面，`current-recovery` 必须失败。旧端点或旧写者回复不得成为有效接纳。
- `authority_rebind_rejects_cross_arm_endpoint`：固定原 X 库、锁、本机监听地址和业务 `authority_profile`，分别只换 `e.socket` 或 `s.socket`，指向另一真实合法运行臂的对应 socket，两臂会话、域和应答代相同。即使新清单合法且指纹自洽，X 也须因**本库首写部署登记不符**在升代、监听和任何 E/S 交换前拒绝；换回原 socket 即可重开。
- `authority_rebind_e_exchange_commits_to_s_epoch`：同一逻辑时点、同一命令和 E 原交付，只将 S 从 1 升到 2；两个绑定下的 E 请求与应答身份必须不同，按各自实际绑定归档后断网重验均通过。只将后一事件的 `binding_seq` 改指前一条合法记录，固定请求、应答、E 代与时钟，必须由绑定承诺拒绝；反向错指也拒绝。另验应答只替换绑定摘要即无法通过往返核证。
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
2. **同轨迹：R₁ 对 R₂。** 先逐臂核持久原件、切面、根链、绑定、真实时钟及回执，并按各自的获准 Ed25519 部署键独立验 E/S 的 `auth_attestation` 及臂内 `request_ref`。验收须使两臂部署键不同且各自在线和离线严格验签通过，交叉用键则拒绝；`business_request_ref`、原队列业务身份及终态业务因果引用须逐字节相等。比较 E/B/X 业务表、行数、写者履历和业务因果，并逐字段比六面：S 结构、各重 B 账及 latch、E 责任、订单／成交原件、物理持仓、外效历史。逐臂验真的传输／签名旁证不属于业务比较字段；不得借此剥离真实提交代、切面、时间或业务字段。
3. **标准 H2：R₁、R₂ 分别对 C，六面零差异。** 每臂必须到达预登记的同一逻辑检查点，按 [ADR 0038 的零差异判据](0038-dual-run-determinism-recovery-seek-asknown.md#L84)及[现行恢复修订](0038-dual-run-determinism-recovery-seek-asknown.md#L139)逐字段比六面；标准窗还须实际产生外效。原件、业务因果、根或 AsKnown 核证失败即判失败。任何非空六面差异或业务可知历史差异都判标准 H2 失败：实际获知、提交时点、来源纪元、业务根等业务证据不因可解释就删项、归一化或放行。仅属部署或恢复操作的元数据按各臂原件独立验真；一旦传播到比较中的业务字段，不能以元数据为名剔除。恢复前已持久的原切面、回执与根保持原字节；R₁、R₂ 的履历须证明原址交锁和实际单步升代，C 不得伪造相同恢复记录。
4. **专项恢复独立列报。** 真杀重启造成真实获知推迟时，保留原始时钟和各臂实际 AsKnown，以独立事件及时间读数归因并复算派生差异；例如 C 在 bar 20 获知而 R 在 bar 21 获知，即使专项解释成立，也绝不计为标准 H2 通过。预登记的安全留停窗仍在同一等待切面对拍 R₁、R₂，并各自对 C 如实列原批、责任、占有、外效差异和未到达的检查点。报告分列同轨迹、标准 H2、专项；缺具名前置记待验。H1、H3、H4 及各证据类恢复方法沿 ADR 0038。

## 受影响票与 blocking 边变化

| 票 | 承接或保持 |
|---|---|
| #2129、#1366、#1411、#1418 | #2129 为 #1366 子票，保持 #2129 → #1411；#1411 实装并验收，保持 #1411 → #1418，报告消费实际绑定与履历。 |
| #2127、#2128 | 各自保持 → #1411；分别提供路径无关业务版本及 S 当前回执。#1411 须验证第 2–3 条换代封门与排空、第 7 条 E/S 签发、查询序号及正式归档、第 8 条拒绝结案，以及双臂业务身份一致；缺任一前置记待验。不把实施顺序当作新增原生票边。 |
| #2079、#2077、#2082、#2130 | #2079 承接本域端点和原址再服务；有序关停和 E/B 具名回执沿相应 #1411 实施，#2082 为待合入的具名恢复交付项；#2130 接收不能证明连续性的运维诊断。 |
| #2120、#1401、#1407、#1422 | #2079 → #2120 保持，在线重拉另裁；真实发送者隔离不改；原精确交付与一次占有语义不改，#1411 消费该合同。 |
| #1323、#1340 | 不改 Destination ④、SPEC、资金或实际操作权限，无新增或删除原生边。 |

## 授权引用

本条依 #1323 Notes N-1 预授权判定。用户 2026-10-18 原话：「其实很多技术的东西 完全不需要我来做 我完全信任你的判断」。本票只为正式历史双跑选择有原件证明的恢复 seam，未开启真实场所调用、实盘权限或新资金政策；候选需非作者 R1–R8 独审通过才可落地。

## 受影响代码清单（主线基线）

- X：[持锁开库与模拟入口](../../rust/src/bin/x_execution_session.rs#L202-L212)、[X 的 epoch/profile 持久事务](../../rust/src/bin/x_execution_session.rs#L113-L162)、[既有冻结档验证与首写](../../rust/src/history_simulation/runtime.rs#L790-L864)、[逻辑前沿和接纳时序](../../rust/src/history_simulation/runtime.rs#L273-L295)、[请求信封与当前应答校验](../../rust/src/history_simulation/runtime.rs#L468-L528)、[接纳及 `QueryCommand`](../../rust/src/history_simulation/runtime.rs#L595-L640)。
- S 申请、批占有及结案：[主线只接受成功终态](../../rust/src/history_simulation/runtime.rs#L566-L578)导致[已知拒绝永久停批](../../rust/src/history_simulation/README.md#L162-L164)；实施需改[首次申请／已请求查询分派与写前状态](../../rust/src/history_simulation/runtime.rs#L682-L715)、[单命令就绪与全批占有事务](../../rust/src/history_simulation/runtime.rs#L729-L754)、[批结果与 `Observed` 同事务](../../rust/src/history_simulation/store.rs#L381-L396)。[同批混合状态及 `NoRecord` 夹具](../../rust/tests/history_simulation_entry.py#L296-L326)不是 TB-04-D/E 的真实 S producer。
- E/B：[域锁及现有 `init/recover/serve` CLI](../../rust/src/economic_session/service.rs#L1553-L1597)、[持久业务身份核对](../../rust/src/economic_session/store.rs#L993-L1004)、[原库恢复、升代与原 cut](../../rust/src/economic_session/store.rs#L1694-L1726)、[E 来源及操作授权](../../rust/src/economic_session/store.rs#L355-L395)、[E `/1` 查询核目标代并返回收据 ID 与时刻](../../rust/src/economic_session/finance.rs#L2347-L2407)。主线 CLI 尚无具名 `current-recovery`。
- E/B 财务结构读取：[既有固定代校验](../../rust/src/economic_session/finance.rs#L971-L982)、[三项财务操作的读取入口](../../rust/src/economic_session/finance.rs#L2123-L2135)早于[本域开事务](../../rust/src/economic_session/finance.rs#L2184-L2189)和[持久提交](../../rust/src/economic_session/finance.rs#L2244-L2248)；另见 [`financial-basis-ref` 请求与应答针](../../rust/src/economic_session/financial_content.rs#L538-L552)、[S 读侧拒旧代](../../rust/src/bin/s_session_v3/financial_reader.rs#L465-L474)、[审计入口也使用静态结构配置](../../rust/src/economic_session/finance.rs#L998-L1024)并[核持久见证头与内容的代](../../rust/src/economic_session/financial_content.rs#L759-L789)。
- launcher：[仅收 `--manifest` 与原有缺库初始化路径](../../rust/src/bin/production_session.rs#L251-L324)、[逐域启动、E/B 有效代传递与 X 装配接缝](../../rust/src/bin/production_session.rs#L371-L449)。原址续服的域库缺失门、具名计划核验、E/B 当前 S 读取绑定和 X 启动传证按本文交付；现有初始化／启动成功不能替代。
- 共用协议：[应答身份及原请求因果引用](../../rust/src/session_protocol.rs#L628-L642)。主线[按 payload 派生请求身份](../../rust/src/history_simulation/runtime.rs#L476-L478)，并[先验应答信封](../../rust/src/history_simulation/runtime.rs#L516-L519)；新版另核本次观测、签名及内层原件。
