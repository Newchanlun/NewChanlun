# ADR 0073：simulation X 凭域恢复回执续接权威纪元

> 正本：本文件规定完整历史会话在 E/S 正式恢复后，simulation X 如何续接同一权威。
> 最后裁定：[#2129](https://github.com/Newchanlun/NewChanlun/issues/2129)（2026-11-21，T 类，依 #1323 Notes N-1 预授权判定；代理独审裁定，非 UserSigned）。
> 受影响代码清单：见文末。

## 问题

E/S 的写者换代不等于新建会话。主线 E/B 的 `recover` 在原域库审计成功后提升持久写者代，不改原业务 cut；E 的 `x-exact-authority/1` 拒绝旧目标代。simulation X 重开又要求整个 `authority_profile` 与持久值相等，手填新代不能续接旧 X 库。即使 E₂ 查得到 E₁ 的交付，旧查询返回的当前应答代、原收据 ID 和时刻也不能证明 E₁ 的原交付代和原 cut（源码见文末）。

因此 X 先用域的具名回执证明**原库、原切面**的连续换代；随后每次查询分别核当前应答与所引的原交付或原资格原件。下文规定目标合同；正式同址再服务归 #2079，具名 E/B 恢复由 #2082 承接，正式 launcher 全链由 #1411 验收。

## 权威依据

- [SPEC C07.1–7](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L297-L305)、[C09.1–11](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L320-L334) 和 [C10.1–6](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L336-L343)：本域单写、原命令与责任不可复活、真实外效不重发；完整历史验收走唯一入口。
- [INTERFACE-CONTRACTS：共同消息](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/INTERFACE-CONTRACTS.md#L7-L15)与[交付、接纳、S 申请及调用占有](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/INTERFACE-CONTRACTS.md#L31-L41)：首次申请、持久资格与调用是不同动作；只读查询不释放责任或铸造新写权。
- [ADR 0039：唯一正式 launcher](0039-production-entry-inventory-and-unique-launcher.md#L273-L292) 只授编排，不授域写权。[ADR 0038：六面与检查点](0038-dual-run-determinism-recovery-seek-asknown.md#L45-L56)、[验收判据](0038-dual-run-determinism-recovery-seek-asknown.md#L78-L84)及[按证据类恢复](0038-dual-run-determinism-recovery-seek-asknown.md#L134-L140)给出恢复和比较的基础；[ADR 0051：恢复幂等](0051-per-bar-domain-event-identity-lifecycle-contract.md#L271-L276)约束原事实和原根。
- [#799/#804](../agents/doctrine-rules.md)与 [ADR 0041：授权来源与生效边界](0041-degrees-of-freedom-configurable-not-excluded.md#L39-L49)：保持同一身份、代和因果判据，授权不靠通信失败后改值。
- 本 ADR 裁定 X 重绑所需的部署登记、具名凭据、查询、时钟与验收。姊妹票 #2127 与本文协调路径无关的业务版本及双跑口径；#2128 承接 S 的介质再准入、升代及具名回执。本文不依赖两票的候选文档或实现才能核验。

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

   - **历史证据审计**：原库冻结 manifest、`manifest_hash`、E/B 业务根和已入账消息按原字节核验，绝不为换代改写。旧财务见证按各自落盘时保存的 S 写者代、原切面和依赖核验；从已归档的获准启动／恢复记录核对该代在当时属同一 S 权威，并用原 cut 和内容证据交叉核对；不能把见证自报的代直接当预期值，也不从当前 S 或静态 manifest 的首写代补值。经济域切至 S₂ 后新增的见证按 S₂ 核验。
   - **新财务读取**：#1411 的 E/B 财务读接线是正式 S 换代续跑的硬前置。launcher 按第 3 条核原 S 库和当前具名回执，确认 S 在原址以获准代就绪；换代时还须通过下述财务切换门，才经受控启动输入向 E 及通过该门的 B 装入有效代及其原库、会话及代、S 权威和恢复证据；未换代也须核获准部署及当前代。`PrepareDecision`、`Reserve`、`CommitDecision` 的当前 S 请求、应答验证和后续内容读取都用这一运行时绑定，实用代和原切面一并写入财务见证。S 冷读与在线读（含已审副本）使用同一放行判据：返回证据前按第 5 条同步核验本次实读切面与受保护的库外连续性锚，只返回锚已确认且与确认项一致的切面。SQLite 已提交、锚尚未确认的同代切面也须拒绝返回，不进入 E/B 财务见证，不推进财务读前沿。缺绑定、错绑定或 S 未就绪即拒绝新财务写入；不取回包自报代、不回退首写代，不修改冻结 manifest 或历史见证。
   - **财务提交门**：E 和每个 B 接纳财务写操作时先登记在途许可；涉及 S 的操作须在首读前锁定该次运行时读绑定，直至本域事务持久提交或明确中止才销记。许可覆盖读后尚未开事务、正在提交和结果待查明。封门后不发新许可；旧许可只可在经济域切换前按原绑定完成或中止，即使此时 S 已独立升代。S₂ 读侧拒绝以 S₁ 为目标的新读取；尚缺旧读证据的操作不能改读 S₂ 来完成旧许可。E/B 最终提交门核本域写者代、许可尚有效、许可所钉绑定仍是本域运行时绑定、见证与该绑定相符；无法核实则回滚。超时、发送停止指令或只看到 S₂ 启动都不是排空证明。
   - **S 独立恢复**：旧 S 退出后，S 只用自己的原库、域锁、持久证据与第 5 条的本域库外连续性锚，按第 3 条恢复并升代。S 不等待 E 或任何 B 上线、读库、封门、排空或出具证明。S₂ 可先就绪；不得为财务读兼容而接受目标代为 S₁ 的请求。见 [SPEC C09.3](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L326) 和 [C09.9](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L332)。
   - **经济域切换门按实际依赖封闭。** 按 [SPEC C06.3](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L290) 与[接口的恢复读集](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/INTERFACE-CONTRACTS.md#L62)，launcher 为拟切换的健康 B 核其本域、实际关联账、E 责任及所有适用共同约束，不把所有 B 一律纳入读集。先封住受影响域的新财务许可和旧装配再启动；E 及参与切换的健康账在各自写门核明旧许可已持久提交或明确中止，取得绑定本会话、原库、旧绑定及本次切换的排空证明。E 的实际共用写门也须完成自身切换；不把坏账缺少 Applied 或不能报排空当作 E 自己的在途许可。
   - **隔离坏账并封存敞口。** A 原库不可读或待恢复时，先隔离 A 且阻断其旧写者、旧许可及旧装配取得新写入；A 不开放、不报排空，不以推测结清旧许可。E 用自身独立持久责任证据核定 A 的最大可能责任（含未决操作、在途外效及其他可能增加责任的状态），在 E 持久单独预留封存，不减保留、不重复使用容量。此时健康 B 的正常恢复读集不读 A 原库；若某个动作确实需要 A 未具备的专属证据，该动作仍封闭。未隔离、上限不可核或未封存、共同约束不可核，均阻断实际受影响域，不扩大到无此依赖的域。
   - **换绑和放行。** 封门持续有效且核得当前 S₂ 仍在原址就绪后，E 与通过前两门的健康 B 在各自本域切换至 S₂，并在核到实际依赖方的新绑定与 E 封存／共同约束仍成立后才发新许可。条件成立时，健康 B 必须能完成切换并新增 `Committed`，不等待 A 恢复或排空；A 仍隔离。任何旧许可不得跨该域切换点提交，缺该域所需证明或中途换主则保持对应门关闭。此门只管经济域切换及新写准入，不参与 S 恢复，不引入跨域持锁或共享事务。

### 先核原回执，再由 X 本地原子续接

3. **具名回执只由原域库出具。** 已授权的域运维确认旧写者退出后，以该域原 bin、原配置、首写登记所绑定的同一域库和独占锁正式恢复。S 按第 2 条独立恢复，E/B 财务切换不是恢复入口的前置。E/B 的 `economic-recovery/1` 请求是封闭记录：`schema_revision`、`recovery_id`、`domain_id`、`session_id`、`session_generation`、`manifest_hash`、`from_epoch`、`cut`；`cut = {domain_id, commit_seq, root_hash}` 绑定原库恢复前最后持久提交。S 的 `s-recovery/1` 冻结请求同样含具名身份，显式绑定 S 域、会话及会话代、`from_epoch`、恢复前 `generation/structure_cut/index_frontier`、资格队列序位前沿 `queue_frontier` 及该位置的队列根摘要 `queue_root`、冻结的业务配置和 `clock_event_id`。回执为 `NamedRecoveryReceipt {request, writer_epoch, recover_ns}`，内嵌完整原请求，S 签发回执由此承诺队列前沿及队列根。对未见过的恢复 ID，在同一持锁恢复事务从实际恢复前切面核上述结构三元组和队列两项；任一不符即拒，不升代、不写履历或锚。X 只消费 E 与 S 的原回执，B 的回执不授权 X。

   - **`recover-named` 提交。** E/B/S/X 的具名恢复／连续性锚新格式库只允许经本域获准的 `recover-named` 升代；X 自身的具名升代命令是 `x_execution_session recover-named`，与第 6 条仅更新 E/S 绑定的操作分开，不授予旧批写权或调用资格。E/B/S 的旧版非具名 `recover` 必须在任何写入或升代之前，按锁内核得的原库持久格式硬拒（也不得进入恢复清理或写锚）。X 的旧升代入口是 [`x_execution_session serve --writer-epoch`](../../rust/src/bin/x_execution_session.rs#L202-L212)，不是 `recover`；该旧入口按同一规则拒绝 X 新格式库，即使没有 pending，也须在进入可写开库、恢复清理或锚准备之前硬拒。拒绝后写者代、恢复履历表和库外连续性锚逐字节不变。具名入口在持锁域事务中第一步按 `recovery_id` 查已提交恢复历史。命中且完整原请求逐字段相同，直接只读返回原回执，不比较当前 `from_epoch`；命中但任一参数不同，立即拒绝。只有未命中的新 ID 才核原库配置、当前 `from_epoch`、第 5 条的连续性锚与原库实际末尾切面。以域已核时钟取得不早于该切面已提交事实的 `recover_ns`，在本域事务中同时写入 `writer_epoch = from_epoch + 1`、该代恢复履历和该 ID 的原回执；不改原业务 cut。完成该代的库外连续性推进后才发布成功。历史回执能否用于当前装配，只由 `current-recovery` 判断。
   - **`current-recovery` 核证。** 仍持同一域库的独占锁，在同一只读切面核首写部署登记、第 5 条的本域库外连续性锚、持久域与业务身份、规范原请求和原回执逐项相符；以原库持久的提交或结构索引核原 cut；S 另从同一恢复前历史切面复算回执所载 `queue_frontier/queue_root`，不以当前队列替代。以持久恢复履历核该次 `from_epoch → writer_epoch` 和 `recover_ns`，并要求回执代仍等于持久当前写者代。原 cut 取恢复原件所绑定的历史切面，不能用当前末尾切面或计划值替代。缺库、跨库／跨域／跨会话、错误原切面、旧代、收据或履历不符均拒绝，不建库、不升代、不开放接客。
   - **装配取证。** 正式 launcher 在整会话续服的装配阶段，按受检域的获准部署，用原域 bin 对原库及原请求直接执行 `current-recovery`。计划只定位请求；手写代、普通 `query-recovery` 历史回执、socket 应答和 launcher 日志均不授予当前资格。本次 X 重绑所需的 E/S 受检条目拒绝则不发布这次 X 装配，不回退到 manifest 自报代；未换代的域保留现有合法代。不可读 B 不发布其本域装配、不计为整会话验收通过；不相关健康 B 的财务准入仍按第 2 条独立判断。E/B 放行新财务写入另走第 2 条经济域切换门；取证和装配不反向阻塞 S 独立恢复。具名 E/B 入口与装配由 #2082／#1411 待实施验收，S 入口由 #2128 承接。
4. **launcher 转交证据，X 决定本地提交。** launcher 将通过当前核验的完整原回执、以原域标识绑定到已验证的生产装配，经其控制且不向接客端点暴露的启动输入交给 X；不写 X 库、不拼不同计划的回执，也不把私有通道当成对手工运行路径的授权。本轮指定的 E/S 必须通过各自原有准入、取得本域锁并按所核有效代完成启动，launcher 才交本次重绑输入，X 持久化后才发布可交换状态；X 失败不改 E/S 的持久代，E/S 不反向等待 X 提交，不持有跨域锁。其他域的启动门不由 X 替代。核验后对端退出、未按该代启动或又升代时，活体交换仍严格验证唯一当前绑定，失败不热重绑；在线单域重拉归 #2120。
5. **部署首写登记不随权威换代改写。** 新格式将获准部署清单与业务配置分开。X 初建时在同一持久事务登记业务 `authority_profile` 与独立的部署版本和指纹；部署指纹按该版本绑定获准清单的规范字节，至少覆盖 X 库、锁、X 的 `socket`、`e.socket`、`s.socket` 的规范路径和角色。E/S 和各 B 的具名恢复也须按各自原库首写登记核本域库、锁、服务端点与角色。重开须先核当前获准部署与原库登记相等；清单自洽或对端身份相同不能替代原登记。缺项、未知版本或不符，在升代、监听和首次交换前拒绝，不补登、不重绑部署。业务 `authority_profile` 保留模型、会话及代、X 身份及来源、E/S 权威向量、消息协议、条件清单及资源界；部署路径、版本与指纹不进入业务档、业务原件、根或回执。

   正式 launcher 在首开服务前，将会话及代、部署版本／指纹、原库角色与首写身份另行持久登记在域库之外。整会话续服据此核应有的原库清单；已登记的域库缺失即拒绝该域再准入，不能走 `init`。域独立恢复只查自己的登记和库，库外登记不授权从归档迁址续服。

   **本域库外连续性锚。** 每个域各有受保护、可独立验证且不能与待恢复 SQLite/WAL 一并回滚的登记。首写锚定原库身份；其后保留已确认的最新持久提交前沿高水位、该位置的切面／根指纹、写者代及恢复履历头。S 用可证明追加连续的持久前沿覆盖结构、索引与资格队列；待决承诺、确认项及恢复履历头须绑定该切面的 `queue_frontier` 和 `queue_root`，具名恢复前核对和恢复后核证均须对照对应历史切面复算两项；不以仅一类未动的业务根代表全部持久事实。正常权威提交、封口和升代都推进本域锚，不从恢复候选的自报值重建。新具名升代及当前核证从原库真实持久历史取数：实读前沿必须不低于高水位，且在锚定位置复算的切面／根与相应写者履历一致；对超出的后缀还须逐步核证连续性及其库外确认或待决记录。缺锚、同址旧快照导致倒退、同高异根或断前缀皆拒，不降低或补登高水位。

   **跨持久边界的中断。** 写者在本域锁内、提交 SQLite 新事实前，先在本域库外锚持久登记承诺前驱与拟提交切面／履历的待决条目；提交 SQLite 后同步确认锚，才对外承认提交或发出恢复回执。S 财务响应（冷读与在线读同判）必须将实际供片的持久切面与同步读取的锚确认项配对核证原库身份、写者代、前沿及切面／根；待决承诺不能充当确认，缺证或发生竞态而无法证实配对即拒。即使写者仍在线、路径及目标代均未变，SQLite 已提交但锚未确认的切面也不得返回、写入 E/B 财务见证或推进财务读前沿；不得回退到旧切面冒充本次读取。读侧只核证、不代写者确认，不新增跨域锁。中断后，承接进程在准入前只凭与待决承诺精确相符且已持久的后缀确认该条目，再开放具名入口或服务；这一步不再次执行恢复事务。仅有原库旧尾、无法独立证明待决写未提交时，不得按回滚清除待决条目或升代。写者在锁内已明确中止并持久登记的撤销可销记，不能撤掉已提交的事实。X 绑定提交前按下列两窗验收：子窗 A：库外待决条目尚未落盘即被杀；重开核库外连续性锚与 SQLite 均为旧尾且无待决项，确定性原样重试，最终恰新增一条绑定。 子窗 B：库外待决条目已落盘、SQLite 提交前被杀，或重开只见旧尾和未结待决项；不能用旧尾区分未提交与旧快照回滚，严格安全关闭，零部分开放，不得凭旧尾销记待决项或重试，等待持独立外部／离线可验证证据的人工裁决和受控恢复。 此边界只在本域失效关闭，没有 S/E/B 共用的持久化闸。

   保留创世业务档；每次重绑追加一条 `x-authority-binding/1`，包含会话及代、X 原身份、本次与父绑定序号、完整旧/新 E/S 权威向量及每项变更的精确规范业务原回执。回执按已登记业务版本核验；路径、PID、墙钟旁证与端点 owner 不进业务履历，也不能借摘要传入。有效档由有唯一前驱的最后一条记录导出；除目标权威代外的业务字段与创世档逐项相等。两域同次换代按固定 E、S 顺序形成一个向量。
6. **单步、幂等、无补造。** X 持自己的原 writer lock，在 SQLite 持久事务内核原业务档、部署绑定、历史和 pending，核回执域/会话、业务配置与创世绑定相符、域本地对原 cut 的核验成立、`from_epoch` 等于该项当前绑定、`writer_epoch=from_epoch+1` 后才原子追加并激活。启动输入指定恢复而 X 原库缺失、原回执缺项、回执被篡改、回退、跳代、跨库或跨会话，一律拒绝，不 init、不改历史、不接新业务。同一已提交的绑定与原回执重开只读回原记录，不重复追加；同一转换不同内容拒绝。提交前按第 5 条的两窗处理。子窗 A：库外待决条目尚未落盘即被杀；重开核库外连续性锚与 SQLite 均为旧尾且无待决项，确定性原样重试，最终恰新增一条绑定。 子窗 B：库外待决条目已落盘、SQLite 提交前被杀，或重开只见旧尾和未结待决项；不能用旧尾区分未提交与旧快照回滚，严格安全关闭，零部分开放，不得凭旧尾销记待决项或重试，等待持独立外部／离线可验证证据的人工裁决和受控恢复。 SQLite 提交后、锚确认或报告前被杀，重开核精确相符的持久后缀，只完成尚欠的确认并读回原绑定，不再追加。若域已再次升代而 X 没有接上前代，单份当前收据不足以证明连续链；保留旧库和责任并按 #2130 报告缺口，不补造中间记录或把陈旧收据当作当前。不在本合同引入多跳桥接。#1411 的新版正式实验从空会话首写绑定新格式；旧格式继续按原登记版本读取和同址续服，不靠 `serve` 或 `recover` 就地升版。反向也不兼容：按第 3 条，新格式的 E/B/S 库硬拒旧版非具名 `recover`，新格式 X 库硬拒旧 `x_execution_session serve --writer-epoch`（含无 pending），在任何写入／升代前停止，写者代、恢复履历表和库外连续性锚逐字节不变。新版 X 服务只按已持久且核证的自身代启动，不以启动参数升代；需要升 X 自身代时只走 `x_execution_session recover-named`。离线验证按原版本和归档的原件、回执、依赖及部署记录核证，不接旧 socket、不从现态补件。

### 旧交换沿原链核证，新的网络交换只走新代

7. **当前应答与历史原件分开核证。** 活体请求、应答只走当前绑定，严格核会话、源/生产者/纪元、因果和命令原件。X 为接纳、S 请求、执行证据和本地占有持久保存各事件实际使用的绑定序号、相关规范请求/应答及命令、批次和收据的因果原件；S 资格请求须在发出首字节前持久化原请求和绑定。重开、`QueryCommand` 与离线重验按事件所指的实际绑定复核，不用当前值补旧因果，也不因旧代曾在链中出现就放行。

   请求与应答的共同 payload 字段是 `protocol`、`session_id`、`session_generation`、`authority_id`、`authority_epoch`、`binding_seq`、`binding_digest`、`command_id`、`command_hash`、`command` 和 `release_receipt_id`。请求另有 `op`；应答另有 `state`、`receipt_id`、`commit_ns`。E 查询的 `release_receipt_id` 为 `null`，其请求及应答均另带第 7 条定义的 `binding_preimage`；两类只读查询往返另带本次 `obs_seq`。S 往返携 E 原回执 ID。请求的 `authority_epoch` 是目标代，应答的是实际当前应答代；原提交代只从内层原件取得。

   **交换承诺完整绑定。** 创世绑定序号为 `"0"`，后继恰增一。每次新版 E/S 交换在请求和应答 payload 携带 `binding_seq` 和 `binding_digest`，应答原样回显，并用信封因果引用承诺原请求 ID 和 payload 摘要。摘要输入是封闭记录 `binding_preimage = {session_id, session_generation, x_id, x_writer_epoch, source_namespace, source_epoch, binding_seq, parent_binding_digest, E_authority_id, E_epoch, S_authority_id, S_epoch}`；代、会话代和序号用规范十进制字符串，创世的父摘要为 `null`，其余为父记录的实际摘要。`binding_digest` 是对 `["x-authority-binding/1", binding_preimage]` 的[规范 JSON](../../rust/src/session_protocol.rs#L135-L161) UTF-8 字节计算 SHA-256 后的小写十六进制。E 查询把完整 `binding_preimage` 放入请求 payload，应答原样回显；没有从 E 的环境、财务绑定或查询之外取值的隐含字段。

   X 发前从持久当前绑定构造原请求并按下文登记；在线验应答从持久当前绑定重算前像与摘要，离线从创世和连续履历重算事件原绑定的前像与摘要。核两向载荷的序号、摘要（E 查询另核整个前像）均与该持久记录相等，再复验规范信封及原请求因果引用。任何单独改指另一合法记录的事件都必拒，包括同一逻辑时点、E 代不变而 S 升代的 E 查询。绑定承诺不改原 E 交付、原 S 申请或已提交业务原件；同一原 S 请求的引用一直按其首次申请绑定验证。

   - **E 查询与独立签发。** 新版首写冻结 E/S 的 `x-exact-authority/2` 合同（含共同绑定字段）。`QueryReleasedExact` 应答新增必有的 `release_origin` 和 `release_evidence`。E 的写者在持锁 `ReleaseExact` 事务中，以仅 E 域持有的签名私钥为原交付签发凭证，与 `ReleasedExactReceipt` 一并持久化，提交前不外发。签名覆盖协议用途／版本、签发键 ID、会话及代、E 身份、原命令 ID 和规范摘要、`release_receipt_id`、原 `E_epoch`、原 `E_cut = {domain_id, commit_seq, root_hash}`、原 `commit_ns` 及完整原回执规范字节。签名和验签键登记作为核证旁证留存，不进入所签的原收据或原 cut 的根计算。当前 E（换代后为 E₂）在签发本次应答的同一持久只读事务核原命令、原 `ReleaseExact`、原回执与签名原件相互引用，并取得实际读取的 `e_query_frontier`（绑定本次 E 原库身份的持久提交前沿及切面承诺）与 `e_query_frontier_time_ns`（该切面覆盖的持久事实在冻结共同时间域及相位下的最大逻辑提交水位；空切面用获准创世水位）。两者都取自可复核的同一实读切面，不以 E₁ 原交付、签发、回包或恢复时刻代替；`ReleasedExact` 返回原签发凭证（含完整原回执和签名）及 `release_origin = {writer_epoch, cut}`，不重签或重标原代。外层 `receipt_id` 与 `commit_ns` 取原回执，外层信封与 `authority_epoch` 核本次绑定。`NoRecord` 和 `Unsupported` 的两新增字段均为 `null`，不接纳；交付存在而原件缺失是核证失败，不能答 `NoRecord`。

     **E 本次查询的应答签名。** E 对每个新版 `QueryReleasedExact` 在签发前校验封闭前像及其编码，从请求中的完整 `binding_preimage` 重算 `binding_digest`，比对载荷的序号、摘要、会话、目标 E 身份及代与前像相符，前像中的 X 身份、写者代和来源与共同信封及原来源授权相符，并在出具应答的同一持久只读切面核 E 自身确为获准当前代。缺字段、多字段或不符时拒绝，不签状态应答。签名里的 `S_epoch` 只能取该已核请求前像；E 不用自己的 S 财务读绑定代替，也不要求两者相等。E 签的是本次查询实际携带的值，X 的持久绑定仍由 X 的原履历核证。

     每份状态应答另附 `query_attestation`，由持有当前 E 写者资格的 E 进程用获准 E 权威私钥签发。签名输入为下列封闭对象的规范 JSON UTF-8 字节：`{purpose, key_id, session_id, session_generation, E_authority_id, request_message_id, request_payload_hash, obs_seq, binding_seq, E_epoch, S_epoch, binding_digest, state, reply_payload}`。`purpose = "x-exact-authority/2/e-query-attestation/1"`，`key_id` 来自原验签登记；请求 ID／摘要及 `obs_seq` 取已验证的规范原查询，绑定三元组和摘要只取同一已验证前像和请求，`state` 与 `reply_payload` 取本次应答（后者仅去掉 `query_attestation`，含前像、原交付凭证以及必签且非空的 `e_query_frontier` 与 `e_query_frontier_time_ns`；缺交付原件的状态仅其交付字段为 `null`）。旧交付签发凭证不动，也不替代本次签名。X 在线、断网重验均用原 E 信任登记和发前已持久化的原查询、实际绑定重建同一规范签名输入，逐字段核请求、回显、应答载荷和验签，并从实读切面原证独立核回 `e_query_frontier` 和 `e_query_frontier_time_ns`；缺失、不可比较或与签入值不符即拒，不信回包自报的绑定或仅由公开字段重算的信封。规范交换、发前登记引用、实读切面原证及适用的签名原件同事务归档；本次签名及其引用只作逐臂 `auth_attestation`，不进业务 ID、根或跨臂等同性输入。

     **E 信任锚。** 获准部署在接客前经独立于 X 请求的受控装配，向 X、S 配置 E 验签公钥、签名算法、键 ID 及其 E 身份／会话及代的绑定；各自将验签登记持久化在本域，重开先核原登记。X 请求不能新增或更换信任锚，E 私钥不出 E 域。E 本次应答也用获准的当前 E 权威键，本版不在恢复路径轮换签名键；E/S 换代不改变历史验签登记，缺原登记或不符则拒绝，不能向 E 在线补取信任锚。

     X 用原登记验签，核原交付代在同一 E 的已核绑定链内且不晚于应答代，并核原切面、原命令与原收据和签名内容逐项相符。原凭证、交付因果引用与查询绑定及规范请求／应答同事务落库；`QueryCommand` 从原持久引用读回代与切面，不能从当前 profile 补值。主线的 [`query_command`](../../rust/src/history_simulation/runtime.rs#L595-L609) 从当前 profile 取代、不返回原 cut。
   - **时钟下限。** 启动前冻结共同时间域、各读数来源、逻辑坐标及相位；不同原时间域只有存在已核、预先冻结的显式单调映射时才可比较，裸数相等不构成证据。对每个绑定序号保存实际生效证据：创世用获准初始记录，重绑用受信调度器记录实际启用时点，不早于对应恢复回执的 `recover_ns`，后者不能代替启用时点。X 在线接纳 E 交付、重开校验和离线重验均须核 `first_known_ns >= max(binding_activated_ns, delivery_time_ns, e_query_frontier_time_ns)`：三项分别取本次查询实际使用的绑定、已验证 E₁ 原交付的 `commit_ns`、已验签且与当前 E 实读切面相符的逻辑时点；以 X 本次实读记录 `first_known_ns`，保留原读数并核 `received_ns ≤ first_known_ns ≤ commit_ns` 的本地接纳相位。缺证、共同域／映射不符或本地前沿过早即拒，不补值、不抬高读数。
   - **S 申请和查询。** `RequestConditionalExecution` 和 `QueryExecuteCommitted` 都携同一 E 原签发凭证 `release_evidence`。S 在受理或查回前按本域原信任登记验签，并核会话及代、E 身份、原命令、原交付代、原切面、回执 ID／时刻及原回执规范字节；无签名、错键或任一字段不符即拒绝。S 在原入队与原终态提交各自的写事务中强制核验共同域因果下限 `E_deliver_ns <= S_enqueue_ns <= S_terminal_commit_ns`：入队前从已验签 E 原件取 `E_deliver_ns`，核不晚于 S 当次入队逻辑读数；裁决提交前从同一队列项已持久的入队证据取 `S_enqueue_ns`，连同 E 原件和 S 当次终态提交逻辑读数重验全链。任一倒置、缺证或不可比较即回滚：入队拒绝零新增队列项，裁决拒绝零新增终态。首次受理在同一 S 事务落盘原申请、完整凭证、验真登记版本及键 ID、原 FIFO 队列项和实际 `S_enqueue_ns` 及其时钟证据；中断不留半条。S 重开从原登记和完整原件重验，不信曾验真标记，不向 X 补件。稳定点按 [SPEC C09.5](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L328) 只取有限本地证书和 S 数据，照原 FIFO 判定，E/RPC／场所调用为零。重复申请不新增队列项；只读查询不入队、不裁决。
     - **业务身份与逐臂旁证**：`business_request_ref` 由版本化规范编码的固定字段派生：原会话及代、S 权威身份、原命令 ID 与完整规范内容、E 身份及原交付业务内容（原收据 ID、交付代、切面、实际提交时刻及完整原回执）。不输入传输消息 ID、查询序号、部署路径、验签登记、键 ID／公钥、完整签名凭证或其摘要。原命令身份相同而业务内容不符即冲突，不得形成第二个申请；原队列项、业务收据和跨臂终态因果引用只使用该业务身份及原业务字段。
     - **首次申请原链**：每臂另存 `request_ref = {message_id, payload_hash, target_epoch}`，指向 X 发出首字节前落盘的原始申请信封及其当时的 S 绑定；用原始规范字节重算。该引用仅在臂内对账，不能进入业务 ID、业务根或跨臂因果比较。原 `release_evidence` 仍原样传送，在旁证区登记为 `auth_attestation` 的 E 签发证据：从 E 已签原交付、本请求命令和业务字段重算 `business_request_ref`，逐臂核 E 原签名及部署键登记；S 签发旁证直接承诺 `business_request_ref`，也只在签发臂按原部署键核验。不得用业务摘要替代任何一次验签。
     - **应答引用**：S 应答外层信封与 `authority_epoch` 按当前 S 绑定核验。终态的 `execution_origin = {business_request_ref, request_ref, queue_id, writer_epoch, terminal_commit_ns, receipt}` 同时指向业务申请、臂内原申请及原队列项，保留原 FIFO 位置。S₁ 入队、S₂ 首次提交、X 从 S₂ 查回时，申请代=1、提交代=2、应答代=2；三者各核其证，不把提交代改标为申请代或应答代。

     **终态原件。** S 首次提交 `ExecuteCommitted`、`Denied` 或 `Aborted` 时，在同一本域事务落盘不可变业务回执、可复核的原提交切面和 S 的版本化签名原件；持久提交后才可提供，换代后只返回原件，不重签、不重新裁决。三种终态的原提交切面、业务回执及签名输入均必含独立于成功资格字段的 `terminal_commit_ns`：取 S 原事务首次持久提交该终态时的已核时钟读数，附原时间域及相位证据，不用查询或恢复时刻补值。原提交切面须有可核的前驱证据，能从 S 持久索引及追加式队列历史证明该原项首次写入此终态，原提交代须与连续写者履历相符。签名用独立于 E/X 的本域权威密钥，覆盖用途／版本、键 ID、会话及代、S 身份、原命令及 E 交付、`business_request_ref`、原 `queue_id`、终态类别、原提交代、原提交切面、`terminal_commit_ns` 和完整业务回执。响应的 `execution_origin.terminal_commit_ns` 必须等于已签原值。`ExecuteCommitted` 必填原成功资格 `receipt_id/commit_ns`，外层同值，原 `commit_ns` 与原 `terminal_commit_ns` 同一原读数。`Denied/Aborted` 必填持久原原因，内外的成功资格字段 `receipt_id/commit_ns` 必须为 `null`。业务切面承诺不可变业务事实，不含签名旁证，避免签名与根相互派生。获准部署独立向 X 预置并持久保留绑定 S 身份及会话代的验签算法、键 ID 和公钥，换代不轮换本版原键，私钥不出 S 域。

     **每次只读查询先登记观察。** X 从原库为 `QueryReleasedExact` 和 `QueryExecuteCommitted` 分配严格单调递增的 `obs_seq`，每次（包括超时后重查）发出首字节前原子落盘该序号、完整绑定及规范查询信封。重开从持久序列继续，不因换绑、未发出或查询失败复用序号。序号用规范十进制字符串，进入查询 payload 和该权威的本次应答签名，不改原交付、原申请、`business_request_ref` 或 FIFO；S 首次申请的直接应答序号为 `null`，按原申请引用核证，不得冒充查询应答。

     **本次观测签名与切面。** 依[接口的查询前沿合同](../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/INTERFACE-CONTRACTS.md#L41)，S 从同一持久只读切面核原申请、入队记录及结果，返回 `query_frontier`（会话及代、S 身份及当前应答代、`structure_cut/index_frontier`、持久队列序位）及承诺该前沿、该序位不可变队列根和 `query_frontier_time_ns` 的切面标识。`query_frontier_time_ns` 是实读切面的可核逻辑时点，即该切面覆盖持久事实在冻结共同时间域及相位下的最大提交水位，随同一只读事务从实读切面证据取得，不能用签发、回包、恢复或原终态时刻替代。已入队未裁决答 `Undecided`，`execution_origin` 保留业务及臂内申请引用和队列项，提交代、`terminal_commit_ns` 与原回执为 `null`；同一切面确证原入队和结果都不存在才答 `NoRecord`，其 `execution_origin = null`。两种状态的 `receipt_id/commit_ns` 均为 `null`。S 对每次查询应答及首次申请的直接状态应答签署独立于终态原件的观测原件，覆盖本次查询摘要、`obs_seq`、当前绑定、应答状态、`execution_origin`、前沿、切面标识及 `query_frontier_time_ns`；`ExecuteCommitted`、`Denied`、`Aborted`、`Undecided`、`NoRecord` 五种查询结果都必签该时点，终态还承诺所引原件。查询切面不是终态提交切面；后二者均须可核。

     **X 核证并归档。** 在线先核当前信封及请求因果。对查询应答，从发送前的持久查询读取预期序号，严格要求 S 观测签名内的 `obs_seq` 精确相等，不以回包自报值作为预期；对首次申请的直接应答，核其签名所承诺的原申请摘要和空序号。核观测签名、适用的终态签名、臂内原申请链接、原队列身份和相应切面，并从该观测的切面证据独立核回 `query_frontier_time_ns`（缺失、不可比较或不符均拒），同事务原样归档原件、相应切面证明、规范交换与时序核证结果；业务状态仅在通过下述时序门后按结果推进。对三种终态均核原提交切面中的首次终态、身份和实际 `terminal_commit_ns`，与 S 签名、业务回执和应答转述逐项比对；对非终态从观测切面核确实无原入队或同一原项尚无终态。S 必须保留可按两类切面复核的持久历史，X 正式归档须保有复核所需原证据；离线用发送前登记、原信任键和正式路径归档原件重算并重复这些检查，无须连接 S，也不以夹具单独封存的对照件或后来读数替代。只验证信封、写者履历或签名而无法核原切面，均不算核证。已验证原件与内层转述的队列项、提交代、原申请引用不一致时，分别报 `SOriginQueueMismatch`、`SOriginCommitEpochMismatch`、`SOriginRequestMismatch`。

     超时、传输错误或证据不可读不是 `NoRecord`；按 C07.7 报观察未知或不可用，保留 `last_known`、权威域与最近已核前沿，不伪造本次观测。X 分开保存交换及其绑定、原申请及其绑定、队列引用和原收据。只有核过原命令、原交付与 `eligibility_ref` 的 `ExecuteCommitted` 才可用于执行。旧 `/1` 按原版本验，新版 `/2` 核证失败不降级。
   - **首次获知与具体观测一并落盘。** X 每次验得某命令的 S 成功资格或拒绝／中止终态时，采集实际验得时的共用逻辑时钟读数；仅首次通过下述获知时间下限时，才在同一观测事务内以实读值作 `first_known_ns`，原子保存原件和不可变首次获知标记（每命令及原申请唯一、只追加）。标记承诺该命令和终态、实际绑定、`obs_seq`、规范应答的 `reply_digest`、`query_frontier`、`query_frontier_time_ns` 及所引原 `commit_cut`；直接应答用空序号并附已持久原申请引用。由预登记的本地可信逻辑钟对读数及其时钟事件、核证入档序位与同一观测引用出具可复核的认证旁证，随观测一并提交；X 的库外连续性锚承诺该追加归档的有序前沿；事务中断不得留下未配对的标记或读数。后续合法重查只追加新观测，不改首次标记、时钟事件或首次指针。按 X 核证入档顺序判首次，不拿发前分配的 `obs_seq` 当应答抵达或验得顺序。
   - **用原证据核时序。** 在线与离线先核共同时间域和相位或冻结映射。从实际观测使用的绑定取 `binding_activated_ns`（与本地获知读数同域或按同一冻结规则换算），从已验签且与原切面相符的 `terminal_commit_ns` 取 `S_terminal_commit_ns`（必要时按冻结映射换算）；从已验签且与本次实读切面相符的证据取 `query_frontier_time_ns`。对三种终态，在线与断网离线均用正式归档所需的 E 原签名交付、S 原入队时钟及队列项、S 原终态切面、本次实读切面和 X 本地时钟原件，核完整因果链 `E_deliver_ns <= S_enqueue_ns <= S_terminal_commit_ns <= query_frontier_time_ns <= first_known_ns`；不能由新签的查询倒填旧写时刻。已存在队列项但无终态时，仍核 `E_deliver_ns <= S_enqueue_ns <= query_frontier_time_ns`。五种 S 查询结果均用本次 X 实读获知时钟核下限；`ExecuteCommitted`、`Denied`、`Aborted` 均须满足 `first_known_ns >= max(binding_activated_ns, S_terminal_commit_ns, query_frontier_time_ns)`；`Undecided`、`NoRecord` 无终态提交时刻，只取绑定生效与实读切面时点的最大值，通过也只记非终态观测，不写终态首次获知标记。首次申请的直接状态应答同样核其已签实读切面时点。离线重验从连续的 X 归档中定位最早通过该下限的已核终态观测，复核唯一的首次标记及其原本地时钟证据；改读数、改指后次合法观测或缺可核时钟证据均拒。读数过早时，X 仍将原回复、实际读数和同一时钟旁证纳入连续归档，供离线重核该次为何未通过；不写首次标记、不计确定结果、不推进最近已核观测前沿，不补值或抬高时钟。后续只读重验须使用当次实读时钟，不能改填原批。对成功资格另核原批 `claimed_ns >= first_known_ns`，否则不进入 `ExecutionReady`。任一证据不足或原批时刻过早，保留原 `pending` 和责任；批级占有和结案还须通过第 8 条全员时序门。
8. **按持久状态续接，不按恢复动作重置。**

   | X 原状态 | 恢复后唯一动作 |
   |---|---|
   | 未接纳的新输入 | 在当前绑定下以同一原命令、精确条件及真实获知时间正常接纳；新绑定不是 S 执行资格。 |
   | `Accepted` 且持久确认尚未请求 S | X 核原命令、原 E 交付和未请求状态后，即可向当前 S 发起首次 `RequestConditionalExecution`；按第 7 条在发首字节前持久记录原请求和绑定。无需已有 S 资格。S 持久入队后才在本地稳定点独立判定；只有成功回执核验通过才可进入执行阶段。缺依赖不另造命令。 |
   | `ExecutionRequested`（可能已发） | 只向当前 S 查询原命令、原交付及原申请。已核的 `ExecuteCommitted` 满足第 7 条时序门才写 `ExecutionReady`；已核且通过首次获知时间下限的 `Denied/Aborted` 在同一 X 事务原样归档 S 终态原件及观测，并标记该命令为不可逆的终态拒绝，保留原类别、原因和批次，绝不转 `MayHaveCalled` 或作为撮合输入。`Undecided`、`NoRecord`、超时、缺档、不可核或首次获知读数过早仍为未决，保留原 pending 和最大责任，不重发、不取得调用占有。 |
   | `ExecutionReady`（资格已落盘）或同批含已核终态拒绝 | 只有**原批全员都有确定结果**（合格的 `ExecutionReady` 或已核终态拒绝）且通过下述全员时序门才可推进。存在未决成员时，即使同批已有就绪或已拒，整批仍不新增占有，不拆批或换批。全拒批没有调用占有；混合批仅为就绪成员一次原子取得占有，保留原批和原顺序，拒绝成员不参与撮合。 |
   | 终态拒绝（已落盘） | 重开从原归档读回同一 S 终态及原原因；不得再次申请、改变终态或取得调用占有。原批尚未结案时，该成员以已核拒绝及其首次获知证据参与批级时序门。 |
   | `MayHaveCalled`（调用占有已持久提交） | 保留原资格与占有；不二次占有，不复制、重发或补发。simulation 只按同一原批和原提交锁走本地幂等事务，已提交则读回原结果。真实场所未知仍按 C07/C09 保留最大责任，真实 X 发送门与 #1401 不变。 |
   | `Observed` / 已完成 | 原命令、原应用、原时间、原收据可只读查询；相同内容重送读回原结果，异内容冲突。不重写责任、资格或原绑定。 |

   **全员时序门。** 从原批成员清单逐一核证所有决定推进的 `ExecuteCommitted`、`Denied`、`Aborted` 首次获知证据；每一成员必须先满足 `first_known_ns >= max(binding_activated_ns, S_terminal_commit_ns, query_frontier_time_ns)`，再取 `batch_known_ns = max_{m in batch} first_known_ns(m)`。混合批每个成功成员的原批 `claimed_ns`、混合批及全拒批记入的结案时点均不得早于此下限；批结果保存该下限及各成员原证据引用，重开与离线按原批重算。simulation X 按[已提交前沿](../../rust/src/history_simulation/runtime.rs#L273-L283)实读 `last_bar+1`（空历史为 0）；[bar 必须连续](../../rust/src/history_simulation/model.rs#L296-L306)，[pending 不得换批推进](../../rust/src/history_simulation/runtime.rs#L648-L658)。例如原批停在 bar 15，`last_bar=14` 不变；即使 A 已就绪，B 的终态提交或本次实读切面在 20，X 仍只能实读 15。B 只可按第 7 条归档为不可用于 bar 15 结案的受限观测，不写 B 的 `first_known_ns` 或该批的 `batch_known_ns`，不回填时钟、占有、结案、推进 bar 或挪批另结。全拒批同样留停，不能因没有调用占有而放行；保留原 pending 和责任，不记 H2 推进。

   **确定性结案。** 通过全员时序门后，就绪成员依原批走既有本地模拟占有及幂等执行；全拒批跳过占有，不给撮合传入任何被拒命令。两种情形都推进同一个原批／bar，按原顺序写确定的逐命令结果（逐笔引用正式归档的原拒绝证据；仅执行成员转为 `Observed`），将批结果、模拟状态和时钟推进、`pending_batch` 与 `pending_epoch` 的同时清除放入同一 X 持久事务。已归档拒绝不重写；如全拒批最后一个终态入账即可结案，拒绝入账与批结案同事务提交。事务未提交则保留原 pending，重开按持久状态接续；已提交则从 `QueryCommand/QueryBatch` 读回同一拒绝与结果，同内容重送只读，后续批次及新接纳正常推进。X 结案不代 E 释放责任；经济责任只走既有核证处置。

   档案缺失、历史绑定不连续或原结果无法核验时，不以当前端点、其他代的同名记录、重算或仿真补齐。历史读取与活体写权是不同判断；活体仍只跑一套严格判据 #799/#804。

## 验收清单

由 #1411 随实施交付。故障窗由独立监督器在正式 launcher 拉起的域进程边界触发，验收以独立 oracle 和持久原件为准。

### 权威重绑与原件核证

- `authority_rebind_e_named_recovery`：真杀 E₁ 后仅 E 升 1→2，原库、原名、原 cut 不变；X 同库同纪元恢复，首个新交换收到真实 E₂ 的有效应答，B 权威读使用 E₂。核 E 的业务清单和来源授权、X 请求来源及源代、S 代、X 自身代、既有命令和收据原字节不变。
- `authority_rebind_e_release_origin`：真杀前由 E₁ 持久交付两笔，一笔 X 已接纳，一笔尚未接纳。重绑后，旧接纳保持 E₁ 绑定、字节不变；X 向 E₂ 查询第二笔且只新增一次接纳，E 不新增交付。重开后从 X 库核 E₂ 查询绑定和规范应答；从 `QueryCommand` 读回持久交付引用中的 E₁ 原代、原 cut、原收据 ID、命令摘要和原交付时刻。用预先独立保存的 E₁ 原件核等，不从 E 库事后补证。正式 launcher 须能用获准财务输入和 `logical-bar/1` 持久提交 `ReleaseExact` 并作新版应答；未具备则待 #1407 的时钟接入及相应新版接口，`TestOnly` 和 FIN `/6` 组件结果不销项。
- `authority_rebind_rejects_early_first_known`：E₁ 均在逻辑时点 10 交付：第一例 E₂ 在 20 恢复且绑定在 20 生效，X 前沿为 15；第二例 `recover_ns=20`、实际绑定在 30 生效，X 前沿为 25。即使两层原件都有效，在线接纳、重开校验和离线重验均须拒绝；不抬高 X 读数，也不以恢复时刻代替生效时刻。第三例固定绑定生效 10、E₁ 交付 10，E₂ 实读切面水位 20，X 按持久 `last_bar=14` 实读 15：合法双签也不得登记首次获知或接纳，重开与离线不得作为有效接纳。独立连续推进到 `last_bar=19` 的正控实读 20，核相同 E₁ 原件、E₂ 本次签名和实读切面原证后恰接纳一次；缺签／漏字段、篡改水位或签入与切面原证不符的水位，在线及离线均拒。
- `authority_rebind_s_named_recovery`：按 #2128 正式介质再准入和当前回执恢复 S₁，下一次到期业务交换只走真实 S₂；E 不升代、不改来源。用原 E/B 库、原冻结 manifest，在 S₂ 就绪后启动一笔全新的财务决策，实际推进 `PrepareDecision → Reserve → CommitDecision`，从三段持久收据与见证核当次 S 读取和证据均为 S₂；重开后再按 S₁ 和其原切面审计换代前的财务见证，并按 S₂ 核新见证，原库 `manifest_hash` 和旧证据仍逐字节不变。负控只换成陈旧代、错域绑定或缺核验输入，均不能提交新财务动作；也不能以 S₂ 代覆盖 S₁ 历史见证。另验 E/S 同次换代只追加一个双域向量，无部分提交。
- `authority_rebind_s_verifies_e_release_offline`：用独立封存的 E₁ 原签发凭证入队，关闭 E 通路后真杀并重开 S 原库至 S₂；从 S 库重验原签名与验真登记，在一个稳定点推进原项，E/RPC／场所调用计数均为零。分别只改原交付代、切面、收据字节或原签名，及用 X 自签键替换签名；每例拒绝、无新队列项，且不向网络查证。模拟在原件与队列项共同提交前中断，重开不能读到半条；只保留验真标记而损坏完整原件，不能取得资格。
- `authority_rebind_s_rejects_backdated_execution`：E 在 20 签发原交付，S 入队读数 15 必须硬拒、零入队；按合法读数 20 入队后另测 S 尝试在 15 提交终态，必须硬拒、零终态。断网负控用真实 E 原件和含 S 终态 15 的旧路径归档反例，X 在 25 查回仍须因跨域因果倒置拒绝，不以晚查回补救早提交。正控 E 交付 20、S 入队 20、S 终态 21、S 实读切面 23、X 实读 25，核原件及完整因果链，写事务、在线与离线均通过。
- `authority_rebind_s_independent_recovery_finance_cutover`：对 E 和各 B 分别在读到 S₁ 后、未开本域事务及已开未提交两窗挂起。经济域离线或 A 库不可读且无任何经济排空证明时，旧 S 退出后仍须用其原库和本域库外锚独立升至 S₂；S₂ 拒读目标 S₁。分跑旧许可提交和明确中止；参与切换的 E／健康 B 本域仍有未排空旧许可则不换绑，跨本域切换点强行提交旧许可也拒绝。正控不恢复 A 库、不读 A 库、不报 A 排空：A 保持隔离且 E 独立核定并持久封存 A 最大可能责任，健康 B 自身与 E 的切换、预留及适用共同约束可核，必须切到 S₂ 并新增一个 `Committed`；检查该决策各段见证均为 S₂、A 门仍关、封存不减。负控分别让 A 未隔离、E 未封存或不能核上限、共同约束不可核，或实际依赖要求 A 的专属证据却缺失；受影响切换／写入被阻断、无新 `Committed`，无该依赖的域不因之停写。
- `authority_rebind_rejects_same_address_rollback`：在 E、S、各 B 原址逐一保存旧而内部自洽的快照，再提交并同步确认新的本域库外前沿。保持路径、角色、会话、部署和库外锚不变，把旧快照放回原址，使用能与旧库自洽的请求尝试升代，须因前沿低于库外锚拒绝，且不改代、不补锚、不接客。同高异根也拒；换回真实连续的原库即通过。另注入 SQLite 提交前后、库外锚确认前的中断，验无后缀时待决条目不可由旧尾撤销、有匹配持久后缀时只恢复原提交，不二次升代。另在 S 写者仍在线且代、路径不变时暂停在 SQLite 已提交但库外锚尚未确认的窗口，并发发起冷读和在线财务读；实读该新切面均须拒绝返回，E/B 财务见证和财务读前沿保持原值。放行写者同步确认同一切面后重新读取，两条路径才可返回该切面并按原财务门写入新见证。
- `authority_rebind_e_current_reply_attestation`：独立封存 E₁ 的合法原交付凭证。E₂ 对已发前登记的查询签发当前应答，在线接纳和断网重验通过，E₁ 原件逐字节不变。拿同一原件和当前绑定重新派生外层应答 ID 与摘要，先断言外层／因果及 E₁ 验签通过；缺当前签名、复用另一合法观测的签名或签名绑定改指时，在线及离线均须由本次应答证据门拒绝，不新增接纳。分别改用错误查询序号和相同 E 代但不同 S 代的有效绑定重封，均不得通过。
- `authority_rebind_s_observation_frontier`：在同一绑定下分别使同一命令在两个持久切面答 `NoRecord`、使同一入队未裁决命令在两个切面答 `Undecided`。各组前沿及切面标识可区分，断网从正式归档核回原状态和已签的 `query_frontier_time_ns`，`commit_ns/receipt_id` 均为 `null`。错接合法切面标识或证据、缺前沿、填占位终态字段均拒绝。另在同一绑定和业务身份下，X 预登记两次查询 `obs_seq=1,2`；将第一次合法签发的完整 `NoRecord` 应答交给第二次，在线及离线均拒。再用第二次请求重封外层而保留第一次签名原件，须在外层验证通过后因签名内序号与发前登记不符而拒；重开继续分配下一序号，正常新应答通过。
- `authority_rebind_s_commit_before_reply`：真实 S₁ 持久提交 `ExecuteCommitted` 后、发出回复前真杀；独立证实 X 未收到 S₁ 原包且仍为 `ExecutionRequested`。X 绑定 S₂ 后只读查回，不再次申请。核 `request_ref` 指原 S₁ 申请，`business_request_ref` 按原业务内容重算，`queue_id` 指原队列项，内层提交代为 S₁、外层应答代为 S₂、收据及成功字段为原值。从 X 库核原申请、原绑定、命令、E 交付、`eligibility_ref`、本次观察及实际首次获知。
- `authority_rebind_s_terminal_archive`：对三种终态分别从正式 S 写入、查询、X 验签及落盘路径取证，断网重开 X，只用归档原字节和原登记核 S 签名、首次终态及原提交切面。三种终态均核原切面、原回执与已签 `terminal_commit_ns` 一致；成功验原 `receipt_id/commit_ns`；拒绝或中止验原原因且成功字段为空。分别去掉或改写该时刻、用成功字段代替，均拒。正确原包在另一当前代查询仍可核；独立对照只用于确认归档字节等于 S 原件。分别破坏终态签名、改引真实但不含该终态的切面或移除切面原证，须拒绝，不能以合法观测签名或写者履历替代。
- `authority_rebind_s_enqueue_commit_after_recovery`：在 S₁ 已将原申请持久入队、尚未在稳定点提交终态时真杀，独立封存原申请、队列项和无终态的持久切面。S₂ 具名恢复后，先只读查回 `Undecided` 和原队列引用，无终态、无新增占有；再使同一队列项在合法稳定点首次提交 `ExecuteCommitted`。X 不重发申请，仅向 S₂ 只读查回；从两次查询及 X 持久引用核原申请与申请代=1、同一 `queue_id` 及原 FIFO 位置、最终提交代=2、两次应答代=2，终态收据字节与独立封存的 S₂ 原件相同。

  两个 S 正控都须预置真实获知能满足原批 `claimed_ns`、且同一原批最终全员就绪的轨迹。各窗断言目标命令恰一次原资格申请、一次 S 终态提交，原批**恰取得一次占有并原子提交为 `Observed`**；重开读回同一原批结果、命令状态及原收据，新增占有和业务提交均为零。不换批、不补造回包。首次获知落盘后，在同一 S 绑定下对同一原件做一次更晚的只读 `QueryExecuteCommitted`，留存两次观测，核回读的 `first_known_ns` 与首次获知绑定序号没有改写。两窗须有 TB-04-D/E 真实 S producer：按第 7 条核 E 原交付、持久入队、在稳定点首次提交并可按原件查回。未交付记待前置；[内存 S 夹具](../../rust/src/economic_session/exact_x_e2e_tests.rs#L153-L190) 和 `NoRecord` 安全留停不能销项。
- `authority_rebind_mixed_batch_no_record`：冻结同一 pending 批，A 已保存合法资格、状态为 `ExecutionReady`，B 持久为 `ExecutionRequested`；对端具名恢复并重绑后，B 的只读查询实得 `NoRecord`。断言 A 仍 `ExecutionReady` 且原资格不变，B 仍 `ExecutionRequested`，原批与最大责任不变；不重发 B、不拆批、全批新增占有和 `Observed` 提交均为 **0**。重开再核相同持久状态。此窗只判安全留停，不算标准 H2 推进。
- `authority_rebind_terminal_rejection_settles_original_batch`：分跑 `Denied` 与 `Aborted` 组成的全拒批、同含成功和两种拒绝的混合批。验原件和终态同事务落盘；注入结案事务中断，重开无部分批结果或单独清除一个 pending 字段。续跑按原批结案，拒绝命令从未被占有或作为撮合输入；全拒零占有，混合批只占有成功成员一次。重开读回原拒绝与同一批结果，新接纳及后续批次可推进；另验有一成员未决时保留整批及责任、占有仍为零。
- `authority_rebind_late_terminal_halts_original_batch`：原批停在 bar 15（`last_bar=14`）。混合批 A 已就绪、全拒对照批 A 已拒；分跑 B 的三种终态在 20 提交（全拒对照只取 B 拒绝或中止），以及五种查询结果（有终态则原提交在 10、S 同一只读事务签实读切面时点为 20），绑定在 10 生效。X 初查、重开后只读重查均实读 15；过早观测只作不可用于 15 结案的受限记录，离线只核回该拒因，不得把它计为已核状态或首次获知。不生成 B 的 `first_known_ns` 或原批的 `batch_known_ns`（尤其不得填 20）；原 pending 和责任不变，零占有、零结案、零 bar 推进。漏签、篡改和签入与实际切面不符的时点，在线与离线均拒。
- `authority_rebind_all_members_known_at_reachable_bar`：独立轨迹先连续提交前置 bar 至 `last_bar=19`，再安排原批 bar 20，不在 bar 15 留挂批。A 的 S 终态于 15 提交、B 于 20 提交，S 本次实读切面水位 20；X 从持久前沿实读 20 并在同一原批按序核知两项。断网从该轨迹原件核回合法的 `first_known_ns=20`；全员时序门通过，同批恰结案一次、`batch_known_ns=20`，仅成功成员占有，全拒零占有。另用同一可达前沿分验五种合法观测；仅三种终态可计入首次获知和全员时序门。不得由夹具直接填写 X 的读数。
- `authority_rebind_rejects_s_origin_downgrade`：在新版重绑会话中，从有效 `ExecuteCommitted` 移除必填的 `execution_origin`，按该坏载荷重封外层应答，保留当前 S 绑定，并预置若调用即可成功的 `/1` 应答路径。断言 `/2` 在外层通过后拒绝，`/1` 请求为零，原 pending 与责任不变，无新增资格或调用占有。
- `authority_rebind_rejects_wrong_s_origin`：固定当前 S₂ 绑定、原查询及其因果、真实签名原件和 S 连续履历。每例只改内层一项：`queue_id` 换另一项；提交代 2 错标为 1 或越界 3，或 1 错标为 2；`request_ref` 的原申请消息 ID、payload 摘要、原 S 目标代逐项篡改。**每例按修改后的 payload 重算外层 `payload_hash` 和应答 ID**，先显式断言外层及请求因果合法，再对照已核原件和发前原申请，断言精确命中 `SOriginQueueMismatch`、`SOriginCommitEpochMismatch` 或 `SOriginRequestMismatch`；不能以外层失败或笼统验签失败算通过。在线及离线都须命中目标拒因，保留 pending 和责任，不新增资格或占有，不重发。
- `authority_rebind_rejects_early_s_claim`：分验在线留停与离线负控。在线：S₁ 在 15 提交后、回包前真杀，S₂ 查询绑定在 20 生效，X 从持久前沿 `last_bar=14` 实读原批 15；真实查回也须留停，不进 `ExecutionReady` 或 `MayHaveCalled`，无新占有或撮合，保留原批及责任。该留停单列专项，不计作 H2 已推进。离线分跑：① 原提交 15、绑定生效 20、实读切面水位 20、`first_known_ns=20`、`claimed_ns=15`，获知下限满足，只因占有早于首次获知而拒绝；② 绑定生效 20、S 原提交 23、真实归档切面水位 `query_frontier_time_ns >= 23`、`first_known_ns=21`、`claimed_ns=25`，首次获知同时早于终态提交和实读切面水位，两项下限均不满足。另以合成字段单测固定终态 23、伪填切面水位 20，独立验证 `S_terminal_commit_ns <= query_frontier_time_ns` 被破坏即拒；该对照不充当合法切面；③ 保留同一绑定下首次查回与更晚重查的两次观测证据，两次获知都不晚于原批 `claimed_ns`。先证两次观测合法且原档离线通过，再分跑只改 `first_known_ns` 为较晚读数、整条首次记录改指后一次合法观测；即使时序不等式仍成立，也须由首次标记／时钟旁证及核证入档次序拒绝。离线档案不充当在线读数。
- `authority_rebind_rejects_invalid_transition`：缺回执、过时的 `query-recovery`、跳代、跨域／库／会话、被替换的原件、错误原 cut 或配置、手填代、缺原 X 库、域未就绪或复核与使用间换主均拒绝；断言无新业务写或第二条路径。对原域库重复同名同请求取回原收据且不升代；保留同身份和有效代、只换部署库或篡改所引原切面，`current-recovery` 必须失败。旧端点或旧写者回复不得成为有效接纳。
- `authority_rebind_recover_named_retry_after_reply_loss`：原库 1→2 提交并确认库外锚后丢弃回包；重开携原 `from_epoch=1` 和完全相同请求同 ID 重试，逐字节返回原回执、不换代、不重复写履历／锚。逐字段变更请求同 ID 均拒，旧 `from_epoch=1` 换新 ID 也拒。另在 2→3 后证明旧 ID 仍可只读取回原件，但 `current-recovery` 不再认可该历史回执。
- `authority_rebind_rejects_legacy_recover_on_named_format`：E、各 B、S 的新格式库分跑旧版非具名 `recover`。X 固定原库和获准配置，分别在有 pending、无 pending 的新格式库调用主线实际旧升代路径 `x_execution_session serve --writer-epoch`，指定比持久代大一的值。四类域均须在任何写入（含清理、准备锚待决项）或升代前硬拒；逐字节核写者代、恢复履历表和库外连续性锚不变。随后在满足各域具名准入的原状态下从原代走 `recover-named`，X 在无 pending 原库用 `x_execution_session recover-named` 完成合法单步；对照 X 同样的旧入口在适用的已登记旧格式、无 pending 原库上按原合同可升代。
- `authority_rebind_s_named_recovery_binds_queue`：冻结 `s-recovery/1` 后只持久入队一条资格申请并确认锚；保持 `generation/structure_cut/index_frontier` 完全不变，仅推进资格队列序位和队列根。携旧两值的原请求及分别只旧一项的请求均须硬拒，S 写者代、恢复履历与入队后的锚保持不变。按新切面冻结请求可单步升代；从签发回执和相应库外承诺核回两项，`current-recovery` 复验同一历史切面。
- `authority_rebind_rejects_cross_arm_endpoint`：固定原 X 库、锁、本机监听地址和业务 `authority_profile`，分别只换 `e.socket` 或 `s.socket`，指向另一真实合法运行臂的对应 socket，两臂会话、域和应答代相同。即使新清单合法且指纹自洽，X 也须因**本库首写部署登记不符**在升代、监听和任何 E/S 交换前拒绝；换回原 socket 即可重开。
- `authority_rebind_e_exchange_commits_to_s_epoch`：同一逻辑时点、同一命令和 E 原交付，只将 S 从 1 升到 2；两个绑定下的 E 请求与应答身份必须不同，按各自实际绑定归档后断网重验均通过。只将后一事件的 `binding_seq` 改指前一条合法记录，固定请求、应答、E 代与时钟，必须由绑定承诺拒绝；反向错指也拒绝。冻结 E 自身财务读仍钉 S₁；X 已绑定 S₂ 时，E 必须从请求完整前像复算摘要、签入 S₂，X 在线与断网均重建签名输入通过。省略请求 `S_epoch`、仅换 S 代或摘要、以 E 自身 S₁ 替签 S₂，分别由 E 请求校验或 X 验签／绑定门拒绝，不接纳。
- `authority_rebind_reopens_at_commit_boundary`：按第 5、6 条分别真杀。子窗 A：库外待决条目尚未落盘即被杀；重开核库外连续性锚与 SQLite 均为旧尾且无待决项，确定性原样重试，最终恰新增一条绑定。 子窗 B：库外待决条目已落盘、SQLite 提交前被杀，或重开只见旧尾和未结待决项；不能用旧尾区分未提交与旧快照回滚，严格安全关闭，零部分开放，不得凭旧尾销记待决项或重试，等待持独立外部／离线可验证证据的人工裁决和受控恢复。 分跑 B 的真实未提交和已提交但放回旧快照，均须留停，核对锚待决项未动且无监听、权威交换或新业务写。正控在 SQLite 提交后、库外锚确认或报告前真杀，重开仅凭精确匹配的持久后缀确认／读回，仍恰一条。各窗旧行不变、旧业务不重复；无恢复的正常再启不追加。

### 原批的一次占有与恢复分类

`ExecutionReady` 落盘、`MayHaveCalled` 占有提交、同批 `Observed` 提交是三个边界，见文末源码锚点及 SPEC C07.5–6。以下两窗分别真杀；逐命令核杀前持久状态、原 S 资格、原批、占有转换和本地事务的提交数，不能只比最终外效计数。

- `recovery_execution_ready_before_own_attempt`：同一原批全员 `ExecutionReady` 已持久、`MayHaveCalled` 占有尚未提交时杀 X。核杀前有原 S 资格、零次占有；续接保留资格和原批，不再向 S 申请，按原批恰一次提交调用占有及 `Observed` 结果。
- `recovery_may_have_called_after_own_attempt`：占有已提交、本地模拟原子批尚未提交时杀 X。核原占有不变、恢复新增占有为零；只走原批幂等事务，成批提交恰一次，结果可读回。
- `recovery_accepted_requests_before_eligibility`：预置原命令已接纳、原 E 交付可核且 S 尚无队列项，重绑后实际观察到恰一次首次申请及持久入队。在 S 稳定点尚未提交有效成功回执前，X 不得进入 `ExecutionReady` 或取得占有；回执通过核证且满足时序时才推进原命令。同 ID 重读已持久请求不重发。
- `Observed` 按第 8 条核：同 ID 同内容只读回，异内容冲突。未知时保留最大责任。持久证据不得因换代而重标，也不得复活旧身份。

**专项安全留停：X 自己在 `ExecutionRequested` 后被杀。** 专项故障点是 X 已落盘原请求、尚未发出首字节，不是仅 E/S 换代且 X 保代。须先确认旧写者隔离并具备原址获准的新 `producer_epoch` 对旧批的只读路径；S 核新代对原会话、原 X 的查询权限，只允 `QueryExecuteCommitted`。保留原 `pending_epoch`、命令 `x_epoch`、原命令字节、摘要和原交付回执，不改旧批、不放宽写门或调用门。[主线待处理批次门](../../rust/src/history_simulation/runtime.rs#L767-L785) 拒绝带 pending 换代；只读路径未交付记待前置，启动拒绝不是安全留停通过。路径齐备后，R₁、R₂ 须各实得 S 的 `NoRecord`、资格申请零重发、无新占有或撮合，原批保持 pending 与原责任；在同一等待切面对拍六面，并如实记录 C 已获资格并推进的差异。这个结果只判专项安全通过。

### simulation H2：先核同轨迹，再验续跑和安全留停

1. **先冻结试验。** 在任何臂启动前，独立封存版本化计划：同一业务输入及修订、政策／模型、时钟及相位、随机种子、数值语义、调度、各臂部署、故障边界、比较规则和检查点。连续臂 C 不注入故障；独立恢复臂 R₁、R₂ 执行同一冻结故障轨迹。受信监督器按封存记录放行并在启动时绑定各臂实际进程与计划，记录真杀、旧写者退出、原址接续；不把已运行进程事后纳入。三臂逐一核实际完整输入和部署；只在比较副本剥离预登记的故障计划差异，不改原输入承诺、根或业务身份。
2. **同轨迹：R₁ 对 R₂。** 先逐臂核持久原件、切面、根链、绑定、真实时钟及回执，并按各自的获准 Ed25519 部署键独立验 E/S 的 `auth_attestation`（含 E 原交付、E 本次应答、S 终态及本次观测）及臂内 `request_ref`。验收须使两臂部署键不同且各自在线和离线严格验签通过，交叉用键则拒绝；`business_request_ref`、原队列业务身份及终态业务因果引用须逐字节相等。比较 E/B/X 业务表、行数、写者履历和业务因果，并逐字段比六面：S 结构、各重 B 账及 latch、E 责任、订单／成交原件、物理持仓、外效历史。逐臂验真的传输／签名旁证不属于业务比较字段；不得借此剥离真实提交代、切面、时间或业务字段。
3. **标准 H2：R₁、R₂ 分别对 C，六面零差异。** 每臂必须到达预登记的同一逻辑检查点，按 [ADR 0038 的零差异判据](0038-dual-run-determinism-recovery-seek-asknown.md#L84)及[现行恢复修订](0038-dual-run-determinism-recovery-seek-asknown.md#L139)逐字段比六面；标准窗还须实际产生外效。原件、业务因果、根或 AsKnown 核证失败即判失败。任何非空六面差异或业务可知历史差异都判标准 H2 失败：实际获知、提交时点、来源纪元、业务根等业务证据不因可解释就删项、归一化或放行。仅属部署或恢复操作的元数据按各臂原件独立验真；一旦传播到比较中的业务字段，不能以元数据为名剔除。恢复前已持久的原切面、回执与根保持原字节；R₁、R₂ 的履历须证明原址交锁和实际单步升代，C 不得伪造相同恢复记录。
4. **专项恢复独立列报。** 真杀重启造成真实获知推迟时，保留原始时钟和各臂实际 AsKnown，以独立事件及时间读数归因并复算派生差异；例如 C 在 bar 20 获知而 R 在 bar 21 获知，即使专项解释成立，也绝不计为标准 H2 通过。预登记的安全留停窗仍在同一等待切面对拍 R₁、R₂，并各自对 C 如实列原批、责任、占有、外效差异和未到达的检查点。报告分列同轨迹、标准 H2、专项；缺具名前置记待验。H1、H3、H4 及各证据类恢复方法沿 ADR 0038。

## 受影响票与 blocking 边变化

| 票 | 承接或保持 |
|---|---|
| #2129、#1366、#1411、#1418 | #2129 为 #1366 子票，保持 #2129 → #1411；#1411 实装并验收，保持 #1411 → #1418，报告消费实际绑定与履历。 |
| #2127、#2128 | 各自保持 → #1411；分别提供路径无关业务版本及 S 当前回执。#1411 须验证第 2 条 S 独立恢复及经济域切换门、第 3、5 条的具名恢复与本域库外锚、第 7 条 E/S 签发、查询序号及首次获知归档、第 8 条全员时序门和拒绝结案，以及双臂业务身份一致；缺任一前置记待验。不把实施顺序当作新增原生票边。 |
| #2079、#2077、#2082、#2130 | #2079 承接本域端点和原址再服务；有序关停和 E/B 具名回执沿相应 #1411 实施，#2082 承接具名恢复实施；#2130 接收不能证明连续性的运维诊断。 |
| #2120、#1401、#1407、#1422 | #2079 → #2120 保持，在线重拉另裁；真实发送者隔离不改；原精确交付与一次占有语义不改，#1411 消费该合同。 |
| #1323、#1340 | 不改 Destination ④、SPEC、资金或实际操作权限，无新增或删除原生边。 |

## 授权引用

本条依 #1323 Notes N-1 预授权判定。用户 2026-10-18 原话：「其实很多技术的东西 完全不需要我来做 我完全信任你的判断」。本票只为正式历史双跑选择有原件证明的恢复 seam，未开启真实场所调用、实盘权限或新资金政策；候选需非作者 R1–R8 独审通过才可落地。

## 受影响代码清单（主线基线）

- X：[持锁开库与模拟入口](../../rust/src/bin/x_execution_session.rs#L202-L212)、[X 的 epoch/profile 持久事务](../../rust/src/bin/x_execution_session.rs#L113-L162)、[既有冻结档验证与首写](../../rust/src/history_simulation/runtime.rs#L790-L864)、[逻辑前沿和接纳时序](../../rust/src/history_simulation/runtime.rs#L273-L295)、[主线请求信封仅组装目标权威身份与代，并核当前应答](../../rust/src/history_simulation/runtime.rs#L468-L528)、[接纳及 `QueryCommand`](../../rust/src/history_simulation/runtime.rs#L595-L640)。
- S 申请、批占有及结案：[主线只接受成功终态](../../rust/src/history_simulation/runtime.rs#L566-L578)导致[已知拒绝永久停批](../../rust/src/history_simulation/README.md#L162-L164)；实施需改[首次申请／已请求查询分派与写前状态](../../rust/src/history_simulation/runtime.rs#L682-L715)、[单命令就绪与全批占有事务](../../rust/src/history_simulation/runtime.rs#L729-L754)、[批结果与 `Observed` 同事务](../../rust/src/history_simulation/store.rs#L381-L396)。[同批混合状态及 `NoRecord` 夹具](../../rust/tests/history_simulation_entry.py#L296-L326)不是 TB-04-D/E 的真实 S producer。
- E/B：[域锁及现有 `init/recover/serve` CLI](../../rust/src/economic_session/service.rs#L1553-L1597)、[持久业务身份核对](../../rust/src/economic_session/store.rs#L993-L1004)、[原库恢复、升代与原 cut](../../rust/src/economic_session/store.rs#L1694-L1726)、[E 来源及操作授权](../../rust/src/economic_session/store.rs#L355-L395)、[E `/1` 查询核目标代并返回收据 ID 与时刻](../../rust/src/economic_session/finance.rs#L2347-L2407)。主线 CLI 尚无具名 `current-recovery`。
- S 恢复：[既有换代结果的结构可达根](../../rust/src/bin/s_session_v3/audit_owner.rs#L1863-L1866)仅含结构三元组；具名恢复需另核并承诺资格队列前沿和队列根。
- E/B 财务结构读取：[既有固定代校验](../../rust/src/economic_session/finance.rs#L971-L982)、[三项财务操作的读取入口](../../rust/src/economic_session/finance.rs#L2123-L2135)早于[本域开事务](../../rust/src/economic_session/finance.rs#L2184-L2189)和[持久提交](../../rust/src/economic_session/finance.rs#L2244-L2248)；另见 [`financial-basis-ref` 请求与应答针](../../rust/src/economic_session/financial_content.rs#L538-L552)、[S 冷读开只读事务](../../rust/src/bin/s_session_v3/financial_reader.rs#L147-L165)、[在线从已审副本供片](../../rust/src/bin/s_session_v3/financial_session.rs#L1137-L1157)、[S 读侧拒旧代](../../rust/src/bin/s_session_v3/financial_reader.rs#L465-L474)、[审计入口也使用静态结构配置](../../rust/src/economic_session/finance.rs#L998-L1024)并[核持久见证头与内容的代](../../rust/src/economic_session/financial_content.rs#L759-L789)。
- launcher：[仅收 `--manifest` 与原有缺库初始化路径](../../rust/src/bin/production_session.rs#L251-L324)、[逐域启动、E/B 有效代传递与 X 装配接缝](../../rust/src/bin/production_session.rs#L371-L449)。原址续服的域库缺失门、具名计划核验、E/B 当前 S 读取绑定和 X 启动传证按本文交付；现有初始化／启动成功不能替代。
- 共用协议：[应答身份及原请求因果引用](../../rust/src/session_protocol.rs#L628-L642)。主线[按 payload 派生请求身份](../../rust/src/history_simulation/runtime.rs#L476-L478)，并[先验应答信封](../../rust/src/history_simulation/runtime.rs#L516-L519)；共同信封只证明公开字段及因果引用一致；新版还核当前应答签名、观测原件及所引历史凭证。
