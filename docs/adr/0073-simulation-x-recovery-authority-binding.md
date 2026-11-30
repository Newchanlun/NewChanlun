# ADR 0073：simulation X 按具名回执续接原会话

> 正本：本文件规定完整历史会话的 X 如何在域写者换代后续接原权威。
> 最后裁定：[#2129](https://github.com/Newchanlun/NewChanlun/issues/2129)（2026-11-21，T 类，依 #1323 Notes N-1 预授权判定；代理独审裁定，非 UserSigned）。
> 受影响代码清单：见验收表及源码锚点。

## 决定与范围

X 凭原库具名回执持久追加绑定；核原事实和当前权威，不认地址、自报代、手改 manifest 或全会话升代。

[ADR 0039 的正式 launcher](0039-production-entry-inventory-and-unique-launcher.md#L273-L292) 是唯一完整入口。
本裁定只管 simulation；Rust 为主线接缝。Destination ④、SPEC、资金政策和真实发送权限不变。

上游合同：
[SPEC C06–C07](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L286-L308)、
[C09–C10](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L320-L343)、
[共同信封](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/INTERFACE-CONTRACTS.md#L7-L15)及
[精确交付与财务接口](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/INTERFACE-CONTRACTS.md#L29-L41)。

## R1｜部署和存储准入

对端只换本域代，会话及代、X 身份/代和来源保持原值；普通有序重启不升代。E 的 `authorized_sources` 只管来讯来源、生产者和操作，
B 的 E 目标代走本域装配。X 自身退役见 R3/R4。

首写分存业务 `authority_profile` 和版本化部署指纹。部署钉原库、锁、端点角色及原址（含 X、E、S socket）、存储身份及获准读者。
每库不可复用的首写 ID 内外同登，重开先核原登记；缺、错库或端点替换不 init、不补登。域键、算法、用途、会话及键 ID 独立预置，
来讯不授信，本版换代不轮换历史验签登记，私钥不跨域。

新格式登记为持久库包目录，SQLite/WAL/SHM/回滚日志存受保护子目录。写者 UID 独占写入、创建、替换和改权限；
获准读者只可穿越和只读必需文件/证据，不列目录、不修旁文件。旧 bin 独立 OS 身份，不能穿越内层、获 fd 或替换上层路径；
外置旧锁预建不截断。包目录或内层权限在旧入口写前拒绝，旧库沿原版，新库不降级、不原地升版；新版 `serve` 不升 X 代。
每个写连接核 `SQLITE_FCNTL_PERSIST_WAL=1`；原域维持 WAL/SHM、有效索引和 ACL，干净退出后仍可用真实只读事务，不用 `immutable`。

开库、锚确认、最终回执签发共用非易失门：核实际文件及父目录 fd 的文件系统与挂载来源，含主库、WAL/SHM、锚和裁决归档；
未建叶先核父目录，打开复核，叠层核写层。Linux 用 `fstatfs`，拒 `tmpfs`、`ramfs`；Darwin 同样拒易失挂载。
下文物理屏障指 Linux 并核 `fsync` 成功、Darwin 并核 `F_FULLFSYNC` 成功，所需文件和目录均适用。失败或不支持不降级。
WAL、FULL、SQLite 修复版本沿 SPEC C09.2。

## R2｜连续性与首次可见

每域维持不能与本库 SQLite/WAL 同回滚的独立锚：首写 ID、完整序位高水位、切面/根、写者和恢复履历；X 另锚定有效绑定头。
R4 的切换待决位与经济提交前沿分离；落入 SQLite 的封门、安装仍计本域控制前沿。旧尾、同高异根、断前缀和缺锚不得补登。

1. 本域持锁先在锚上同步拟提交及原前驱，再写 SQLite，之后实际同步确认及尾证文件和目录，复验 `confirmed`。
   待决加旧尾不证明未提交；只有明确持久中止才可销记。精确后缀只补原确认；若持久性不明，原锁下同步实际主库、WAL 和父目录，
   或做同等级可核 checkpoint，再重读核原后缀、结果和前驱，失败留停。
2. 首次发布证按确认位置与原身份唯一索引。确认后私有暂存同步、改名、父目录同步并复验，才开放逐原件可见门；
   规范路径、读入口或缓存不能提前泄露。实读逻辑发布相位并保持至开门，不冻结无关域。未发布且缺原件可首次签发；
   存活原件只补屏障、核原字节和相位，不能证实则留停。已发布只读回原字节及时刻。
3. `anchor_publication` 签原库、会话及代、原写者及发布任期、前驱和完整确认位置、切面及确认/尾证摘要。
   摘要取完整规范 JSON UTF-8（含用途、版本及原签名）的 SHA-256 小写十六进制。新版 E/S 业务及 E/B/S/X 恢复应答外层
   必签 `anchor_publication_digest`；事后换证不补正。历史重试用原恢复提交，当前核证用本次实读。

跨域直读在同一短只读事务中核原库、代与实读切面匹配独立锚的确认和发布。冷读、在线和受控副本同判；
当前读还须同步核独立最新有效头完全相等且无该前沿待决后缀，历史证只证原位，不冒充当前。读者不代确认或跨域持锁。
适用财务 `current_image`、收据、S 供片、分配、转入扣账及模拟接纳。模拟接纳验原字节、结案成员关系及同链已确认发布前缀，
未验原件不记 `Recorded`；按 R8 记 `Pending`。

冻结共同时间域、取数、相位及显式单调映射。缺证、错绑、不可比或过早即拒。
原 `commit_ns` 排序，AsKnown 按原证的 `effective_known_ns <= t` 选片，保留依赖：

| 首发原证 | 绑定、时间 |
|---|---|
| `fact_publication` | 事实类别/身份/原字节摘要、原提交切面及序位，`fact_commit_ns <= fact_effective_known_ns`。 |
| 切面 `anchor_publication` | 完整序位及切面的 `cut_effective_known_ns`；纯控制提交和无记录也取证。 |
| 恢复首发证 | 请求、回执、原恢复位置/履历，`recover_ns <= recover_effective_known_ns`。 |
| `issue_publication` | X 发前登记、原库及代、确认切面和发布相位，签实际 `issue_effective_known_ns`；未发布不发首字节。 |

## R3｜具名恢复和当前证明

旧写者退出后，由原 bin、原配置及原锁 `recover-named`。S 不等 E/B 或经济切换即可恢复。
获准方签请求；持锁先核 `target_db_first_write_id` 等于内外登记，再对账完整前沿；失败零意图、封门、封口和升代。
仅新 ID 在一个事务追加 `from_epoch + 1`、履历及完整请求的签名回执（`writer_epoch/recover_ns`），原 cut 不变；恢复时钟不早于原切面。

| 请求 | 签入的主要字段（另含目标库） |
|---|---|
| `economic-recovery/1` | `schema_revision/recovery_id/domain_id/session_id/session_generation/manifest_hash/from_epoch/cut/control_frontier`。 |
| `s-recovery/1` | 恢复身份、S、会话及代、旧代、业务配置、`clock_event_id`、完整前沿、结构三元组、`queue_frontier/queue_root`。 |
| X 具名恢复 | 会话及代、恢复身份和旧代、原 cut、有效绑定摘要及 `control_frontier`；入口 `x_execution_session recover-named`。 |

E/B/X 的 `control_frontier = {version, commit_seq, state_digest, anchor_head}` 承诺完整单调序位、状态、历史及原锚确认/切面/发布摘要，
不以业务 cut 替代。E/B 计财务和交付门、开放区间；X 计 `obs_seq`、发前登记、原批、绑定、封门与履历。
S 的 `pre_recovery_state_digest` 承诺同位全部持久逻辑状态和历史：结构三元组、输入、索引/目录/投递/保留、协议时钟、
写者履历、队列含签名及终态、`last_advance_frontier`，及 Begin 状态、令牌、代、输入和恢复履历。
仅控制提交或 Begin 也推进完整前沿；S 锚定队列前沿及根。未闭合的 Begin 保留原状态、令牌及条件封门；
只有现任正式完成修订才能解门，旧令牌不授写权（C09.9）。

1. 同 ID 同请求只读回原回执，必要时补该提交的确认及发布，不重判现在的旧代；异内容拒。新请求按 R2 复算实读全前沿，
   与发起方签值逐项核对；在途核原签名前驱和连续封口链，不拿已推进的锚头重判。
2. 同步库外意图，钉原请求、`recovery_id/request_digest`、原库、两代及原 `pre_recovery_state_digest`（E/B/X 用签入 `state_digest`）。
   X 先过 R4 退役双门。签 `epoch_sealed` 钉原意图、完整旧尾及两代；旧代不再追加激活。
3. 封口文件和目录同步后才签 `seal_publication`，钉封口字节、任期、意图和旧尾。原证自身及目录也须实际过屏障，
   才登记 SQLite 待决承诺、升代。仅改名可见的存活证只做原屏障补证，不重签。
4. 完整尾证明无封口且确定未提交才可取消意图。封口未发布、无 SQLite 待决且仍原尾，只为同 ID/摘要沿同链补原发布；
   已有待决或后缀却缺封口发布留停。其他后缀按 R2，不换意图、不解封、不中途跳代。

`current-recovery` 由原 bin 同切面持锁核证：停服先取锁；在任用现有锁及独立管理通道，核 OS 对端/实例，不需停服或另起争锁者。
launcher 验一次性随机 `nonce`、域签名、当前代/任期、原 cut、首写 ID、原请求及回执摘要、原履历；
S 从恢复前历史切面复算完整前沿及队列根。按 R2 分别核当前发布和 `recovery_publication_digest` 所钉原恢复证。
换主或失锁重取；普通 socket、历史 `query-recovery` 或自报无效。launcher 仅转交获准受控启动证，不写域库；受检失败不发布装配。
X 消费 E/S 及自身回执，B 回执不授 X 权。

## R4｜激活、隔离与本地安装

空会话唯一 `genesis`（0、`live`、无父/恢复件）。部署方签 X/E/S 原库及初代、前像、部署及初始时钟/相位；
X 持锁先登记发布，E/S 各在无头时安装同一原件并发布。重复只补确认或读回，旧会话不补创世。

X 核原业务档、库、父头、原批及 R3 单步回执，按 R2 暂存候选，不动有效头；旧确认尾且无待决才可原样重试暂存。`peer_recovery` 保 X 代与父作用域，
双换按 E、S 为一向量；仅 X 单步升代记 `x_recovery_read_only`，`old_batch_read_only`，不改 E/S 向量或原批（权限见 R6）。
各受影响域在本地事务顺序停发许可、核排空（持久提交或明确中止）、封门并发布；仅 S 换代也封 E 的交付写入。
X 退役前须验 E 新交付及 S 首次入队的持锁发布封门证，绑定原 X 库、会话及代、原绑定及恢复意图；原 FIFO 项照办。
两门跨重启；原轮确定终止、原授权仍获准且未退役才可解旧门，不复活旧许可。

**轮次。** 封门和排空证实后、采样或冻结前，独立监督器发布预备记录，钉 `prepare_digest`、原 `CLOCK_MONOTONIC` 截止与
宿主启动纪元（Linux `boot_id`、Darwin `kern.bootsessionuuid`）。前像含用途/版本、会话及代、轮次、类型、完整候选、父头、
原库/代/任期、X 绑定任期、E/S/X 固定原锚代及必需回执和首发证摘要槽（不适用为 `null`）、挑战、相位和截止。
可信调度器签同轮次 `activation_clock_evidence`（预备原证、`nonce`、实际 `activation_logical_ns` 及相位），只冻结依赖 X 的操作。
`candidate_digest` 用 R2 编码钉 `prepare_digest` 及完整时钟原件。裁决、补记和离线核 `recover_effective_known_ns <= activation_logical_ns`，
逐份用原回执的 R2 首发证，不用后来切面或收件顺序替代。

每父头最多一个有资格意图。X 持锁先持久记原候选、父、两摘要、轮次、时钟、挑战和目标任期；
E/S 各持锁验原锚代及发布封门，持久签本域代/任期、会话、X 库、父头、序号、两摘要和挑战。
确认不是存活证明；同任期独立业务推进不废原确认。单换由该域裁决，双换或仅 X 升代由 S 裁决；两份确认均必需，不部分生效。

**提交顺序。** 裁决域持本域原锁重验同轮原件及 R1 介质后：

1. 同步私有暂存；过隔离门登记独立切换待决项（序位、前驱、摘要、X 任期）；改名不覆盖，实际同步父目录及归档尾证。
2. 上述均持久才签最终 `activation_commit`（域库、代/任期、日志/序位/前驱、父、意图、两确认、两摘要、轮次、挑战及时钟）。
   归档回执及目录屏障后，才签 `archive_confirmed` 钉日志、尾证位置和回执原字节，文件同步、改名不覆盖、同步父目录。
3. 独立持久条件追加门排序裁决、隔离、否决及适用任期关闭。核原启动纪元、时钟连续且未过截止、本轮有效及无先行隔离/封口才登记裁决。
   门内原证钉原轮、意图、父/候选、两摘要、代/任期、归档/回执和单调序位。门内裁决在先只读回，隔离在先永不生效。
   过门后持锁签 `archive_publication`，钉归档、门内原证摘要和实际发布任期才交付。门内不等待外部锁、事务、同步或网络。

| 接班核原锁及持久尾 | 处置 |
|---|---|
| 完整尾无待决且无规范记录 | 证实未提交，可清暂存和关闭 X 旧任期；确证未提交或否决才可换新挑战。 |
| 规范记录、尾证、回执及 `archive_confirmed` 齐配 | 实同步确认父目录、复验；原目录可见不免屏障。已有门内裁决只重返。 |
| 缺证、错配或落盘未明 | 保留意图/待决、旧头及责任；不补签、清理、重试或放行，隔离对账。 |

齐配但缺裁决，仅 S 同代接班可用同一归档、确认、意图，在原连续时钟和开放任期内走原门，原证记原回执及续办任期；
E 缺裁决不续办。时钟重启或不可证连续只隔离未决轮次，不重判已裁决。监督从预备记录生效覆盖意图前、待决前及同步中，
无需原锁或回包即可在超期/断钟时登记 `RebindPhaseQuarantined`（钉预备和已有原件），只关该轮及受影响 X 交换，不判物理结果。
生效点核当前隔离界；凭原证追加更高界才解除，不复活旧轮。健康 S 结构、E 独立 Capture、健康 B 财务及域恢复不等该门。

**安装。** X 核原尾、归档、发布和门内顺序，以父序号/摘要为条件在库外追加一次 `x-authority-binding/1`，SQLite 仅投影。
E/S 验原件、原确认和同父头安装；经 X/launcher 转交，裁决域重开即补装，不等返证。再升代只补连续已裁决父头，不开旧代、不桥接。
未发布本地安装或未明，受影响交换闭锁。创世和各恢复轮，E 开门与新交付、X 登记新首请前，均核三域 E/S/X
本轮同一当前目标头的 R2 安装发布原证（库、代、轮次）；缺一不开。在线、补记、离线同证，不以缓存代发布。

## R5｜财务与交付

E/B 用在途许可钉获准 S 读绑定，覆盖首读至持久提交或明确中止；提交复核本域代、许可、绑定及见证。S₂ 拒新读 S₁；
旧许可不能换证或跨本域切换。E 和参与 B 各自封新许可、核旧许可排空，确认 S₂ 原址就绪才换绑。排空不取超时或停机指令。
A 不可读则隔离原写者/许可/装配，不报排空；E 单独核并封存 A 最大敞口（含在途、未决），不复用容量。
健康 B 只核本域、E、实际依赖及共同约束；可核即须能切换并新提交，不等无关 A。不阻 S 恢复。

| 动作 | 本地提交门 |
|---|---|
| E.CloseApplicants / E.Reserve | E.db 单写事务串行。按 slot、owner、申请代及 generation 核 `closed_applicants`，实读 B 新代也拒旧申请。剩余完整集逐项核 Prepared、潜量、版本和共同证据，才原子写唯一 grant 和保守责任。 |
| B.CommitDecision | 首次提交门重取 E 最新已发布风险前沿。未覆盖阻塞 Pending、E 换代或关闭申请代，保留 Prepared、零新增 Committed；既有永久 Application/Commit 按原身份幂等读回。 |
| E.MakeDispatchable / E.ReleaseExact | E.db 与 CaptureExternal、Pending、CloseApplicants、封口及升代串行。按现态重验代、grant、原 B 收据、风险前沿、全责及冻结条件。Release 按 R7 整批过门。 |
| E.ReduceResponsibility | 恢复旧 grant 容量须同时有：① 同原库连续锚链证明旧代已封口、完整历史未消费 grant 且责任不可再执行；② 所有实际参与账的持久应用回执。缺任一保留原潜量。 |

Reserve 集合不符回滚，按完整健康集重取证，不拆 slot。grant 钉 E 原库/签发代 `e_epoch`、B 申请代/原 Prepared、S 代/cut、slot、计划及责任。
若授信先于关闭，B 新代拒旧 grant，E 不自动减保；超时或 NoRecord 不是证明。
B 同本地事务核本域代、原 Prepared、版本及 grant 原范围。E 最终读证后到 B COMMIT 可独立发生风险/升代：
B 本地收据仍是无外效资格的财务准备，E 放行门按现态拒旧证，零交付和外效。两库无共享锁、`ATTACH`、统一事务管理器或长持对端读事务。

财务 `knowledge_floor` 取原提交与恢复、每项依赖的 `fact_effective_known_ns`、每个实读当前切面的 `cut_effective_known_ns` 最大值。
写入的真实 `first_known_ns` 不得更早。Prepare/Reserve/Commit 的 S 证及其余实际依赖（B Prepared、E grant、B Committed、
分配、转入、X 结案等）逐项按 R2 取证、按 R9 归档。历史重验取原见证和归档履历所证当时代，冻结 manifest、已入账原件不改写；
不从现态、创世或自报代补证。

## R6｜交换、原件与观测

**线型。** 首写冻结 `x-exact-authority/2`。核 R4 当前安装、会话及代、来源、生产者、目标和作用域。
X 请求的 `producer_epoch == x_writer_epoch`；E/S 签答的 `producer_epoch` 等于该对端当前活动 `writer_epoch`，
并签入原请求 ID、摘要及原 `x_writer_epoch` 的因果绑定。请求目标代、应答代、原提交代分验。
`old_batch_read_only` 凭受控装配只查已证旧批的原命令（E `QueryReleasedExact`、S `QueryExecuteCommitted`），只归档；
不改原命令 `x_epoch` 或 `pending_epoch`，不接新业务、不首发、晋级、占有或推进。

封闭 `binding_preimage` 含 `session_id, session_generation, x_id, x_writer_epoch, binding_kind, binding_scope,
source_namespace, source_epoch, binding_seq, parent_binding_digest, E_authority_id, E_epoch, S_authority_id, S_epoch`。
`binding_digest` 是 `["x-authority-binding/1", binding_preimage]` 的 R2 摘要；序号逐一递增，创世父值 `null`。
数值代及序号用规范十进制串，`source_epoch` 逐字保留原字符串（如 `"epoch1"`）。请求和答复带前像、序号和摘要，
以及 `protocol/session_id/session_generation/authority_id/authority_epoch/command_id/command_hash/command/release_receipt_id`。
E 查询的交付回执字段为空；请求含 `op`，答复回显绑定并带 `state/receipt_id/commit_ns`。E 签答的 S 代取前像；旧事按原档复算。

`x-exact-transport/1` 封闭外层为 `{transport_revision, envelope, attachments}`，按操作、方向、状态冻结附件表。
先拆封、拒未知版/字段/重复键，再原样验封闭内信封和 payload hash，最后验附件用途与签入摘要。附件不改内层、ID 或因果；
裸旧信封拒额外字段，新版失败不降级。

**发起。** X 查询发首字节前落盘原请求及绑定、递增且不复用的 `obs_seq` 和临场 `query_challenge`（含在载荷）。
S 首请先过 R4，另钉原批时钟、E 交付首发证，登记与 `ExecutionRequested` 同事务。R2 发布后，X 发送入口用独立键签
`query_issue_attestation` 或 `request_issue_attestation`：原库、代、会话、绑定、目标及代、ID/摘要、序号、挑战，
`issue_publication` 及适用 E 交付发布证摘要。首请临场 `request_dispatch_challenge` 在附件，直接答回显挑战且序号为 `null`。
挑战用 CSPRNG 32 字节小写十六进制。发起凭证及原证只经 X 发送私档和实际发送交付，不提前泄露；登记不等于发送。

**E 交付原件。** R7 批事务（含空批）核 R4、未封未退役 `live`、冻结 X 目标及 `commit_ns >= activation_logical_ns`。
域键签 `release_evidence`，钉 R7 批承诺、原命令、回执、原切面/代/时刻、`authorizing_binding_id`、`authorizing_binding_activation_ns`、
控制序位 `e_commit_seq` 及开放区间 ID；同事务持久，按 R2 发布才交付。
开/封门同事务记 `open_seq/close_seq` 并推进控制前沿；重开另起区间。
X/S 各自验原签和原授权绑定同链且为匹配的 `live`，核原时钟及日志证明所签 `e_commit_seq` 对应原 E cut，
且 `open_seq <= e_commit_seq < close_seq`；无关闭记录须有完整开放尾证；不得用业务 `E_cut.commit_seq` 替代。

**S 入队与终态。** 首办同一写事务核 `live`、未封门、实际收包和 E 原凭证/发布/授权链，不向 E 补件。
存原申请、验签登记、原时钟、所有发起及发布证、实际入队证及唯一 FIFO 项；受理证钉请求、目标代、发起摘要、挑战。
`business_request_ref` 由会话及代、S 权威、原命令及 E 原交付业务内容派生；臂内 `request_ref = {message_id, payload_hash, target_epoch}` 另存。
同 ID 异内容冲突，查询携原 E 凭证，不入队。首办、写终态、S 恢复及 X 复核按各步适用边核原证：

```text
E_deliver_ns <= E_deliver_effective_known_ns <= x_request_ns
申请绑定.activation_logical_ns <= x_request_ns <= issue_effective_known_ns <= S_enqueue_ns
S_enqueue_ns <= S_terminal_commit_ns
S 实际提交代的恢复相位前沿 <= S_terminal_commit_ns
```

X 登记前先验两个申请下限；恢复相位据原控制事务/履历，创世取初始前沿，不取应答代或重开读数。
S 在 R8 稳定点依 R3 证实条件开门才写一次 `ExecuteCommitted/Denied/Aborted`，拒写留原队列。
本域事务保存原业务回执、提交切面及实际终态时钟，以 S 域键签完整原件，按 R2 发布。
`execution_origin` 指两种申请引用、`queue_id`、提交代、`terminal_commit_ns` 和原回执；入队、提交、应答三代分证。
成功 `receipt_id/commit_ns` 必填且时刻等于 `terminal_commit_ns`；拒绝和中止二字段为 `null`，原因为 1–64 字节 ASCII 大写字母、数字和下划线。

**实际观察。** E/S 在同一实读事务按 R2 取当前头。独立锚入口用隔离于答复键的专用键验真实发起及发布后才签
`query_current_head_attestation`：钉域库和会话代、任期、完整序位/切面、确认/发布、本次请求、序号/挑战及发起摘要。
S 直接答另钉已发布受理证，实读须含该次受理及 FIFO 项（不可答 NoRecord）。重复不取另一头。
同头且核至签答间不进前沿时，以域键独立签本次 `query_attestation`（E）或 S 观测：覆盖完整答复、原请求因果、本次绑定、
完整前沿及水位、`anchor_publication_digest/query_current_head_digest` 和适用的 `fact_publication_digest`。
S 状态摘要同 R3，含队列根。E `e_query_frontier_time_ns` 只计业务提交；S `query_frontier_time_ns` 取实读水位；空历史取初始水位。

| 状态 | 原件 |
|---|---|
| E ReleasedExact | 原回执、提交时刻、`release_origin = {writer_epoch, cut}`、原签发凭证及交付首发证。 |
| E Unsupported | 原持久原因、序位、回执及提交时刻和终态首发证；`release_origin/release_evidence` 为 `null`。 |
| E NoRecord | 同切面确证原 ID 无合格记录，忽略 Dispatchable；`release_origin/release_evidence`、`receipt_id/commit_ns`、事实证及摘要均显式 JSON `null`，不用 /1 占位。 |
| S Undecided | 原入队无终态，返申请/FIFO 和入队首发证；终态相关字段及 `receipt_id/commit_ns` 为 `null`。 |
| S 三终态 | 返回原件和自身首发证，不重签或重标。 |
| S NoRecord | 确证无入队和结果；`execution_origin/receipt_id/commit_ns`、事实证及摘要为 `null`。 |

在线、重开及离线同判：先验信封、因果、本次及原件签名，再核语义。同次私档、挑战/序号、签证与原证须匹配；
原事实必须是实读的同链可见前缀，同序位同切面/根。已归档头只证当次当前。E 核同 ID 的完整原字节和真实状态；
记录存在但缺原件不答无记录。S 仅签名合法后分报 `SOrigin*Mismatch`。超时或不可核为 Unknown/Unavailable，保留最近已核前沿及 `last_known`。

全部 E/S 状态与 S 直接答的实际 `x_read_ns` 不早于本次绑定生效、实读业务水位、`cut_effective_known_ns` 和适用的
`fact_effective_known_ns`；事实提交也须不晚于该水位。**E、S 只读查询在线、重开、离线均从本次发起凭证所钉
`issue_publication` 核 `issue_effective_known_ns <= x_read_ns`**，与其他下限取最大，不能用原申请证代替。
未过只留拒因旁证，不记已核观测、首次获知或推进原批。

X 同事务归档规范交换、绑定、原证及实际读数/相位。E 接纳核 `received_ns <= first_known_ns <= commit_ns`，获知取当次实读；
`QueryCommand` 读档中原代及 cut。S 按入档序首次合格终态记不可变标记、真实 `first_known_ns`、
`first_known_obs_seq`、绑定/观测摘要/切面/事实发布证及时钟；直接答空序号，用入档位置及原申请定位。
后查只添观测，只读代不补旧批标记；连续性锚承诺归档顺序。

## R7｜交付分支与编码帧界

**整批硬门。** `E.ReleaseExact` 在 `E.db` 单写事务先按 `model_coverage` 分流。域外按
[ADR 0052 裁定二](0052-history-input-profile-and-model-order-unspecified.md#L273-L281) 留存 `Unsupported`，不入 `close_changes`；
只核 E↔X 命令、查询及应答界，不核 S 帧、不以 `NoRecord` 代终态。

首签或登记交付待决前，同事务核全体拟交付成员的 R5/R6 资格、风险及六帧上界：E 查询/答复、S 首请/直接答、S 重查/答复。
按可达状态、获准后继绑定核双端较小冻结界，计完整命令及[条件证书](../../rust/src/economic_session/exact_command.rs#L343-L365)、
转义、签名、最大整数宽度、内外层、容器、附件及定界；仅合同允许联查者可用有界引用，不截断、不用 EOF、不放宽界。
同核规范 `AdvanceBar` 整帧和批承诺双端界。齐过原子写原帧、承诺及全员 `ReleasedExact` 原证；
交付门失败则不写承诺或任何 `ReleasedExact`，合格 `Unsupported` 照常提交发布。不拆批、不缩帧推进。

**批承诺。** E 域键签用途/版本、原库、会话及代、实签代 `producer_epoch`、R4 安装头、`batch_id = Batch.request_id`、bar、`member_count`、
`advance_bar_canonical_sha256`。摘要覆盖规范整帧（含 `close_changes`、`scenario_busts`、外层及定界）；
承诺和成员证另送，不入摘要。R2 全批发布齐才可见；重开只补原发布、读回原证原帧。
X 挂批或推进前（含空批）核 E 原签、R2 发布、R4 原安装/代，再验实收规范帧、双端界、ID、bar、成员数及摘要。
非空核全员 R6 原证的批 ID/摘要及各自变更；挂批及首发前复核六帧界。挂批同存承诺，恢复验原授权，不取新头。
同 ID 只认原帧；不符零挂批、零执行。

## R8｜同 bar 调度与原批结案

`launcher-sched/sequential/2` 以 [ADR 0052 的 /1](0052-history-input-profile-and-model-order-unspecified.md#L299-L302) 为前版。
新轨迹不得标 /1，运行中不换版。新顺序：

1. S 结构 → 操作 → B 财务 → E 门及交付。结构输入已尽后，S 可先服务旧队首以复核当 bar 配额。
2. X 打开原批 → 逐成员首请，与 S 持久受理交替，不等终态才发下一首请。
3. S 逐项裁决、提交并发布 → X 查回、占有、结案 → 事实 → B 应用 → 观察。

冻结版本、阶段、实际序位及故障轨迹，纳入 R9。C09.5：结构 Commit 后、下一 Begin 前队列非空恰核一项；
本 bar 结构输入已尽且无未闭合修订或待推进 Begin，才按原 FIFO 逐项有限服务，每项独立提交及发布。
不重入结构槽、不伪造窗口、查询不触发裁决。预算只计成员可入队后、原批结案前的合法未用窗口，扣前序及可先到的在途项。
瞬时不足则拟交付批留 `Dispatchable` 持久按序等待，零部分交付、零 X pending；S 服务前序，有限突发后在原 bar 续办，
不丢、不拆、不回填、无跨域预留。硬容量违规拒绝，已准入原批不重算配额。R4 隔离只阻受影响阶段。

| 持久状态 | 原写者的唯一动作（只读代见 R6） |
|---|---|
| Accepted 且确无发前登记 | 过 R6/R7 才首发。 |
| ExecutionRequested | 只重查，不重发；合格 ExecuteCommitted 及精确 `eligibility_ref` 才转 ExecutionReady；合格拒绝原样入档。未决保原批及最大责任。 |
| ExecutionReady / 已拒绝 | 全员门过才推进；混合批只为成功成员一次原子占有，拒绝不进撮合。 |
| MayHaveCalled | 不二次占有/外发；仅本地模拟可复原同批原子提交。真实未知保最大责任。 |
| Observed / 完成 | 同 ID 同内容读原应用、时刻及收据，异内容冲突。 |

非空批全员 R6 首次标记齐才取 `batch_known_ns = max(first_known_ns)`；成功成员 `claimed_ns` 及结案不得更早。
持久保存各成员 `member_evidence`。X 挂批实读 `last_bar+1`（空历史 0），不跳 bar、挪批或抬钟。
已占有却缺终态或首次标记是坏档，禁止查询补写。空批 `member_evidence = []`、`batch_known_ns = null`，零 S 往返，仍处理既有挂单。

先记 R2 待决，单事务保存原结果、模拟状态和时钟、执行成员 Observed，并清 `pending_batch/pending_epoch`。
全拒无占有；若最后拒绝使其可结案，拒绝及首次标记与结案同事务。发布后才可推进下批。

| 恢复窗 | 处置 |
|---|---|
| ① 无待决且为旧确认尾 | 按 R7 验原批（含空批），证齐续结案；缺成员证且确无占有才首发或重查。全拒无末项拒绝已持久而未记待决的窗口。 |
| ② 有待决只见旧尾 | 闭锁对账，保原批、待决及最大责任。 |
| ③ 精确后缀匹配 | 按 R2 补物理屏障、确认/发布，只读回原结果，不重执行或推进；其余不符拒。 |

`QueryBatch` 定位已确认发布的原切面；结案事务承诺原规范字节的长度/摘要。能装则单帧返回；否则首次 `AdvanceBar` 及同内容重送均返有界结果引用；
按 `batch_id` 和从 0 起的 `part_index` 短事务逐片读，片钉原库及会话代、批、原切面、总长/摘要、`part_count` 和序号。
首写冻结双端界，核请求、引用、错误和含元数据、Base64、证据/有效引用及定界的片答可装至少一字节载荷；
分片尺寸重开不变，坏索引/超界返有界错误。逐片核身份及帧界，按序汇齐验总长、摘要和原切面才交付。不重算或以 EOF 代结果。

模拟 `E.CaptureExternal` 用定宽引用替内联 `raw_utf8`：原库/结案定位摘要、原件槽、原字节 SHA-256。部署按 R7 核请求、无原文回执和错误双端界。
E 验 X 签报（R1 身份/范围、来源代/游标、token、引用、R2 结案发布证），短事务直读原库，不用分片缓存。
通知不可信或定位/摘要失配，零新增 `Recorded`、`Pending`，不清既有阻塞。
可信通知但字节暂不可读，E.db 持久记通知、实收时刻、保守范围 `Pending`，零 `Recorded`；重启仍挡 R5 受影响放行。
字节经 R2 验真才同事务写 `Recorded` 和保守 `Pending`；同通知幂等。缺件不得用旧覆盖解封，不减保。
验真后或授权对账，由 `ResolveEvidence` 销证据所覆 token，重算开放；减保仍过 R5。

## R9｜逐臂验真，再比较业务

按版本投影业务切面、输入、命令、FIFO 因果、结果及时钟；下列代际字段另列权威栏。
部署身份、路径、密钥、签名、任期、挑战及其余臂内引用/衍生摘要（含 S 恢复全摘要）只进完整性账，不进业务根、ID 或跨臂投影。
财务首发原证及摘要按提交序号与依赖槽同事务入旁证表，缺件或写失败回滚；离线逐槽验。
`witness` 只含业务字段；提交时从业务图像生成原 cut、`root_hash` 和收据，逐臂复算，不事后剥离。

#1411 冻结输入/修订、政策/模型、时钟、种子、数值语义、R8 调度、各臂部署、故障及检查点。C 不注故障；R₁/R₂ 同轨迹异键。
监督器开跑即绑进程，记录真杀、退出、原址交锁、升代。逐臂验原件、签名、时钟和根，再按
[ADR 0038 六面](0038-dual-run-determinism-recovery-seek-asknown.md#L45-L56)及[恢复验收](0038-dual-run-determinism-recovery-seek-asknown.md#L134-L140)比较：

- **同轨 R₁/R₂**：六面业务及权威栏逐位零差异，含 `writer_epoch` 和绑定履历。
- **H2 对 C**：到共同检查点且产生外效；六面业务逐位零差异，含财务、责任、资格、成交/拒绝、时序切面、AsKnown 及业务根。
  各臂先按本臂恢复履历、原安装逐字段验真；仅以下权威栏字段按已登记恢复事件映射：
  - R5：E/B 许可代、S 读绑定代、E/B/S 原证代、grant `e_epoch`（原 Reserve 提交代）、`applicant_epoch` 和 S 证据代。
  - R6/R7：`release_origin.writer_epoch`、S 入队/`execution_origin` 提交代、承诺/交换 `producer_epoch`、`authority_epoch`、
    `request_ref.target_epoch`、`x_writer_epoch`、`E_epoch/S_epoch`、R4 履历（类型/作用域、序号、父/安装头、`authorizing_binding_id`）。
  冻结命令、批及来源/会话代不改。晚获知、留停按原时序/责任/占有另验，不算 H2。H1/H3/H4 不变。

## 验收与实施接缝

由 #1411 验正式域进程及独立原证；真杀、掉电及屏障失败分测。

| 规则 | 正控 | 负控 | Rust 接缝 |
|---|---|---|---|
| R1 | 停服后只读 WAL 可用 | 跨臂端点、旧 bin 写新包、易失挂载 | [开库](../../rust/src/economic_session/store.rs#L519-L541) |
| R2 | 发布后可读，提交 10/发布 20 的 AsKnown(15) 不变 | 改名未同步、历史头冒充当前、回滚或未确认直读 | [对端原证/当前像](../../rust/src/economic_session/finance.rs#L819-L855) |
| R3 | S 原址在任取证；丢回包同请求只读回 | 重放 nonce、同 ID 异摘要、仅 Begin/入队后旧请求、封口原证失屏障 | [S 恢复事务](../../rust/src/bin/s_session_v3/audit_owner.rs#L1846-L1866) |
| R4 | 丢包补装；X₁ 首字节前真杀，X₂ 只读 NoRecord | S 延迟装：E/X 均等齐才开；在途冻结、隔离抢先、旧截止、退役迟到 | [启动](../../rust/src/bin/production_session.rs#L371-L449) |
| R5 | 健康 B 切代；双证减保 | 关申请或风险变化的前后竞态；旧代已封口且未消费、缺参与账回执仍不减保；晚发布切面 | [财务测试](../../rust/src/economic_session/finance_tests.rs#L812-L845) |
| R6 | X=1/E=2 合法签答；查询发布 20、读 ≥20 | 两查询及首请 10/20/15、错代/挑战、预受理头、晚发布、错拒答编码 | [信封](../../rust/src/session_protocol.rs#L279-L340) |
| R7 | 空批重开验原承诺；拒批仍留 Unsupported | 成员二资格失败或 S 答超界 → 零交付；整帧超界；换 bar/bust（含空批） → 零推进 | [输入](../../rust/src/history_simulation/model.rs#L210-L217) |
| R8 | bar 20、配额续批、大原件分片读全后按引用入账 | 内联超界；坏引用零新增；可信缺件重启仍 Pending、零放行/减保；混版、bar 15 晚到、错片、全拒假窗口 | [结案](../../rust/src/history_simulation/store.rs#L381-L402) |
| R9 | 同轨异键全等；E₁→E₂ 后 Reserve 再交付，核新 e_epoch、对 C 业务等 | 跨键证、旁证失败、业务差异、晚获知冒充 H2 | [财务提交](../../rust/src/economic_session/finance.rs#L2221-L2247) |

源码补锚：[Reserve 读关闭集及签发代](../../rust/src/economic_session/finance.rs#L1244-L1331)、
[CloseApplicants](../../rust/src/economic_session/finance.rs#L1523-L1554)、
[首次 Commit](../../rust/src/economic_session/finance.rs#L1376-L1449)、
[model_coverage 分流](../../rust/src/economic_session/finance.rs#L1668-L1681)、
[旧 E 查询](../../rust/src/economic_session/finance.rs#L2377-L2406)、
[应答代](../../rust/src/session_protocol.rs#L641)、[X 验对端](../../rust/src/history_simulation/runtime.rs#L505-L518)、
[X 挂批至结案](../../rust/src/history_simulation/runtime.rs#L648-L764)、[模拟原件](../../rust/src/history_simulation/store.rs#L274-L311)、
[E 接纳](../../rust/src/economic_session/service.rs#L697-L711)、[X 原件直读](../../rust/src/history_simulation/intake.rs#L124-L153)、
[X 逻辑钟](../../rust/src/history_simulation/runtime.rs#L273-L283)、[空批撮合](../../rust/src/history_simulation/model.rs#L325-L344)、
[帧门](../../rust/src/session_transport.rs#L580-L599)、
[S 恢复相位](../../rust/src/bin/s_session_v3/control.rs#L328-L332)。

#2129 属 #1366。#2127 业务版本、#2128 S 介质及回执、#2129 本裁定均 → #1411 实施 → #1418 报告；缺前置记待验。
#2079 同址再服务 → #2120 在线重拉；#2077 关停、#2082 E/B 具名恢复、#2130 连续性诊断。#1401/#1407/#1422 合同和原生边不改。
