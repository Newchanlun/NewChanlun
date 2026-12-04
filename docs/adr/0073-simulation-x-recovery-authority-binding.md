# ADR 0073：simulation X 凭具名恢复回执续接权威绑定

> 正本：本文件裁定同一历史会话内，E 或 S 正式恢复升代后 simulation X 如何续接对端权威。
> 最后裁定：[#2129][decision]（2026-11-21，T 类，依 #1323 Notes N-1 预授权；沿用非作者独审）。
> 受影响代码清单：见 [§5](#5-受影响代码与关联票)。

## 1. 问题与复现背景

对端恢复升代后，要裁定 X 如何续接冻结的权威代、E 来源授权与 launcher 权限是否变化、旧交换与在途责任如何留存。
[真进程复现][probe]中，E 交付后被强杀，经 #2082 具名恢复升代 1→2。旧绑定 X 首次交换报 `IdentityConflict`。
直查 E₂，旧目标代收到 `StaleWriter`，当前目标代应答指向原交付及收据键。E 持久库中的原 `ReleasedExactReceipt` 保持完整。

## 2. 核心架构裁定

### 2.1 X 凭原回执重绑，launcher 不取得写权

E 按 #2082、S 按 #2128 正式恢复。X 只接受同域、同库、同会话的具名恢复原回执。
各恢复域在升代提交的同一事务内持久保存本次完整具名恢复回执。E 保存含 `cut` 的全部回执字段，S 保存完整换代返回对象。
回读接口按原域、原库、原会话和换代身份（`from_epoch → to_epoch`）只读返回原回执。
若升代已提交但回执未送达，重开后 launcher 只读回原回执。缺 `1→2` 就回读 `1→2`，不得再运行 `recover` 生成 `2→3`。

每个换代域的回执须从 X 已绑代起首尾相接，末代等于该域当前代。缺一环就拒绝，不认裸整数，不在交换被拒后改代重试（#799、#804）。
X 在本域一次原子提交版本化重绑，保留前后绑定与全链原回执，不向中间代开放交换。未换代的域不动。
仅当 E、S 均在 X 提交前完成恢复，且两域全链均纳入同一重绑输入时，才算双域同轮。X 在该事务只提交一条双域有效绑定。
单域重绑一旦原子提交，本轮即结束。X 不撤回或改写已提交的绑定。
会话与 X 的身份、各自的代及 X 的事实来源不变。恢复和重绑均不改 E 的来讯授权 `authorized_sources`。

按 [C09.3][spec-fault]、[C09.9][spec-recover]，E、S 恢复不等对方或 X。
升代域拒收发给旧代的请求（`StaleWriter` 或 `IdentityConflict`）。
X 单写本域库。launcher 按 [ADR 0039][launcher-adr]、[C09.8][spec-recover] 独占放行窗口，不写库，不加跨库锁。
各域按本地提交定序。旧 X 持锁且版本未推进时，凭 S 合法持久终态提交的占有或批次原样保留，按 §2.2 幂等续办或读回。
X 在[占有][x-resume]和[批次提交][x-finish]的本地写事务内各核有效绑定版本。不符则原子拒绝，原占有与在途责任照存。
各域 `recover`、`serve` 归 launcher 监督（[S 恢复][s-sup]），互斥持本域锁（E 的 [`process_lock`][e-lock]）。
launcher 启动 `recover` 前或观察到恢复时登记，与消费 X 放行许可串行。
旧 X 及子进程退出、X 锁释放才准重绑和放行。
消费许可须已提交绑定指两域当前代、无运行或挂起的恢复，两域活动 `serve` 仍按已核代持本域锁。
若恢复在许可消费前登记或启动，许可立即失效，X 不得启动。即使[新代未提交][e-recover]也不例外。
该域照常恢复。待该域再 `serve` 且 X 提交含该域全链的绑定后，launcher 才可放行 X。
若另一域是在单域重绑提交后登记或启动恢复，X 以上一轮已提交的绑定为起点，在下一轮原子提交第二条有效绑定。
第二条绑定提交后，launcher 才可消费新的放行许可。
消费在前则放行 X。对端故障则独立恢复：旧 `serve` 退出，新代拒旧请求，launcher 停旧 X 重绑。

### 2.2 原请求、持久裁决与当前答复分别验代

X 按发起时的绑定只读查证原请求，保留旧收据和在途责任。X 不复活旧身份，不改写历史代或因果引用。
尝试若无持久终态回执，也无持久证据证明未发，X 只读查当前对端权威，未决保最大责任，不重发。

在途请求跨代完成时，X 分别核验。以下以 S₁ 收到原请求、S₂ 持久裁决、S₃ 签答为例：

- **原请求。** 核对 X 持久保存的原命令身份和发起时绑定的 S₁ 原代。
- **持久裁决。** 核对 S 提供的 S₂ 持久裁决原证确属该原请求。S₂ 必须在 X 已验真并提交的 `S₁ → … → S₂ → … → S₃` 连续恢复链内。
  S₂ 无须曾是 X 的活动绑定。
- **当前答复。** 核对 S₃ 以当前活动写者代签答。答复的因果引用同时指向 S₁ 原请求和 S₂ 持久裁决原证。裁决代仍是 S₂。

X 不删改[原 `PendingBatch`][x-pending] 成员。有 `Undecided` 或 `NoRecord` 就挂起原批，不清批、不推进下一 bar。
[持久 `ExecuteCommitted`][x-eligibility] 沿用 S 原资格，不重签。X 核[批次][x-local-check]与
[`X.OwnAttemptAndCall`][cond-pairs] 的[调用条件][own-call]。两项均通过且命令尚未占有时，X 记一次 `MayHaveCalled` 并执行。
以下两种失败均保留 S 原裁决。X 不新增该命令的占有记录，也不产生该命令的模拟外效。

- 批次与存储完整可核、调用条件已判定不成立：按原命令身份另持久记 X 调用阶段最终拒绝。
  全员终态（获准执行、S 拒绝或 X 拒绝）后按下文结批。
- 批次校验失败，或本地存储、依赖暂不可核：不记最终拒绝、不落账、不清批、不推进。保留最大在途责任。
  排故或补全原证后重验续办。

`Denied` 或 `Aborted` 停查，按原身份记最终拒绝，零占有、零模拟外效。
X 按 [ADR 0033:12][bar-model] 先撮合[既有挂单][bar-working]，再处理[获准收盘变动][bar-close]；零占有、零外效仅限被拒命令。
即使收盘命令全拒，X 也一次原子提交原批全部结果（含既有挂单本 bar 的合法成交、费用等独立结果及各项拒绝记录）并清除 `PendingBatch`，才推进下一 bar。
占有后，X 查本域[持久批次结果][x-batch]及 [`Observed` 记录][x-observed]，不以对端回执证明本地终态。
原批未提交时，凭新绑定按 [ADR 0038:137][sim-replay] 和[受控模拟同批幂等合同][x-resume]续办原批；已落账只取原结果。
X 发起请求用自己的活动写者代作为生产者代，目标代取已提交的对端绑定。E 和 S 各用本域活动写者代签答，以因果引用绑定原 X 请求。
签答历史事实须附可核的原交付或原裁决代持久证据（承载归 #1411）。查询不授调用权。
恢复后，X [首次接纳][x-accept]或回读 E 交付时均核原交付代持久证据。据此记交付因果引用。

### 2.3 域各自持久提交，既有业务门禁不变

按 [SPEC C09.2–C09.3][spec-store]，交换两侧各用独立 SQLite 库、本域单写。不新增跨库锁，不用 `ATTACH`，不共用事务管理器。
E 按 [SPEC C07.1][spec-release] 在同一安全事务核交付条件，不以重绑代替。上位接口继续按原合同执行：

- [减保][reduce]：特定责任或已分配份额减保、整单剩余责任关闭，各核本范围不可再执行、累计完整证据和实际参与账的全部持久应用回执。
  沿用旧代未消费授信撤销、已消费但经 [E 持久 `Unsupported`][e-unsupported] 证实未交付场所的减保路径。
  份额减保只减已核部分，挂单余量、未结费用保原潜量。[Voice 退休][retire]另须场所确认订单全终态、零持仓、费用结清、E 无 `Pending`。
  缺前件保原潜量，重绑、`NoRecord`、超时无效。
- [INTERFACE-CONTRACTS.md:35][capture]：可信来源的事实原件暂不可读时，保持 `Pending` 并封闭受影响的风险范围，不得记为 `Recorded`。
- [ADR 0052:276][unsupported]：域外命令持久记为 `Unsupported`，不交付、不执行。
- [ADR 0052:301][scheduler]：若 #1411 改变 bar 内提交顺序，须升调度版本，不得沿用 `launcher-sched/sequential/1`。

### 2.4 首次获知不倒写，H2 只容许经对账的恢复差异

对端状态与恢复观测的记录不得早于所据事实首次持久可见。按 [SPEC C08.6][spec-known]，经查询首次获知时，
`AsKnown` 取 X 本域首次持久记录已核有效应答的可见时刻，不早于查询发起首次持久可见。
不得倒填为对端提交或查询发起时刻，后续查询也不改写。

按 ADR 0038 [六面][six]和 [H2][h2]，先验真，再在共同检查点对拍：

1. 各臂从不可变原始输入重算并核对全部派生摘要与根，含 E [责任图像][e-image]的 [`root_hash`][e-root]、
   B 收据的 [`commit_hash`][b-commit] 和含 [`witness`][grant-history] 的历史业务根。各臂独立验真完整原件、
   完整恢复回执及[故障计划与触发轨迹][fault-trace]。同轨 R₁、R₂ 的确定性六面、业务原件与根、
   故障计划与触发轨迹、确定性恢复转移记录须逐位相同。
2. 对无故障臂 C，追溯原始输入。六面业务输入和结果逐位相同，包括订单、资格、成交、拒绝、资金和责任变动、业务提交及 `AsKnown` 首次获知时刻。
   差异仅限已登记恢复事件必然产生的两类元数据及派生摘要。逐项与具名恢复原回执及故障记录对账：
   - 故障与恢复记录：注入计划、触发轨迹、绑定履历及丢响应后的只读追查，如 `QueryExecuteCommitted`。
     在恢复臂验真追查请求及答复（含传输引用与 `causal_refs`）。对 C 比原命令身份和 S、E 原终态，追查引用可不同。
   - 绑定、信封、授信与证明中的权威代和恢复时刻，如 `writer_epoch`、`producer_epoch`、`authority_epoch`、[`e_epoch`][e-grant]、
     [授信证明][grant-proof]所含的 [`grant_proof.current_epoch` 和 `grant_proof.current_epoch_at_ns`][grant-epoch]。

[进程运行态][e-runtime]（如 PID、`control_instance_id`）与部署身份、密钥签名旁证仅在臂内验真，不进业务 `root_hash`，不跨臂对拍。

### 2.5 实现机制归 #1411

本 ADR 裁定 simulation 的权威归属与上述不变量，不改 Destination ④、资金政策或真实发送权限。
传输封装、编码、帧界、原子批落账、批及空批签名、分片读回、原件存储引用、时钟封装和 SQLite 表结构均留给 [#1411][implementation]。
#1411 含切片 [#2181][slice]，以 Rust 类型实现并用真进程集成测试验收这些机制的边界。

## 3. 候选方案裁决

| 候选 | 裁决 | 理由 |
|---|---|---|
| 凭具名恢复原回执重绑同一 X | 采用 | 不改原会话的归属，重绑有原证。 |
| 只认应答中单调递增的代 | 否决 | 顺序不能证明当前写权或恢复连续。 |
| 随 E 或 S 一并升会话代与 X 代 | 否决 | 改变了须沿用的身份，仍不能证明其他域已恢复。 |
| 手改配置或跳过正式升代 | 否决 | 配置和地址不是旧写者退出或新写权生效的证明。 |

## 4. #1411 行为验收

由正式 launcher 拉起各域进程，按持久提交边界注入故障，不手改库或配置模拟恢复。

1. **E 恢复。** 真杀 E₁，凭具名回执以 E₂ 续原库。X 身份和授权依 §2.1 不变，首笔合规交换成功，目标 E₂。
   [`QueryReleasedExact`][e-read] 返回原命令状态和收据键。按键直读[完整 `ReleasedExactReceipt`][e-receipt]，
   恢复前后逐字节比对（含 `record`、`first_known_ns`、原提交 `cut`）。
   重绑前后用 X 的 [`QueryCommand`][x-query] 查同一已接纳命令，交付因果引用仍指 E₁ 原收据与原代。
   另测 E₁ 持久交付 `ReleasedExact` 后、X 接纳前真杀。重绑后首次接纳，`QueryReleasedExact` 由 E₂ 签答，
   X 验原代持久证据，交付因果引用指 E₁ 原收据与原代。
2. **S 恢复及双域恢复。** 真杀 S₁，按 #2128 再准入并续接 S₂，原入队和结果可查。
   E、S 均在 X 提交重绑前完成恢复。X 在同一重绑事务纳入两域全链，核只生成一条双域有效绑定。

   以下三例均在 S₁ 持久提交 `ExecuteCommitted` 后重绑 S₂。

   - **本地核验通过。** X 复用 S₁ 原回执，[核资格][x-qual]不因[代不同][x-qual-epoch]拒绝，且不向 S 重申原命令。
     命令尚未占有、批次完整且调用条件成立时，核 X 恰好持久占有一次（`MayHaveCalled`）。
     X 原子提交原批并清除 `PendingBatch`，再推进下一 bar。
   - **调用条件不成立。** 批次与存储完整可核。核该命令零新占有、零模拟外效。X 保留 S 原裁决，另持久记 X 最终拒绝。
     X 原子提交含既有挂单合法结果的原批并清除 `PendingBatch`，再推进下一 bar。
   - **批次校验失败或存储暂不可核。** 核该命令零新占有、零模拟外效。X 不记最终拒绝、不落账、不清批、不推进下一 bar。
3. **连续换代。** 缺 1→2 时拒绝 2→3；全链齐备只重绑至 E₃，不开放 E₂。拒绝伪造、过时、跨库、跨会话及倒退回执。
   S 合法单步 `1→3`（[`RecoverHandoff`][s-handoff]），X 接受首尾相接的原回执。
   E 已恢复。S 恢复在开窗前未结、核验中启动或提交，均不放行 X。S 照常恢复，纳入 S 新代全链才放行。
   E 单域重绑已提交，S 在放行许可消费前登记恢复。核许可立即失效，X 未启动。
   S 恢复并再 `serve` 后，X 从已提交的 E 新代绑定出发，纳入 S 新代全链并提交第二条有效绑定，才放行。
   核本场景恰好新增两条有效绑定，第一条未改写。
   末次读代后、消费许可前，E 退出旧 `serve`，取锁 `recover`，停在新代提交前。
   许可即失效，X 不放行。E 照常升代、再 `serve`，纳入新代全链重绑才放行。
   末次事务外绑定及许可核验后暂停旧 X，并发恢复对端。分测 `MayHaveCalled` 前、占有已持久但批次未提交。
   旧 X 未退出不放行。停机后无旧写；绑定变更后写事务原子拒绝旧路径，对端新代拒旧请求。零新占有、零批次提交。
   既有占有与在途责任可续办。另测旧 X 凭 S 合法持久终态停机前先占有或落账，原样保留，重绑后读回或续办一次。
4. **提交边界。** 在 X 提交前及提交后未回报时分别真杀。重开见旧绑定或已提交绑定，按原证续办后仅新增一条。
   分别在 E、S 的升代事务已提交、回执送达 launcher 前真杀该域。
   重开后 launcher 按原身份只读回 `1→2` 的完整回执。核回读结果与升代事务保存的原回执一致。
   launcher 不再运行 `recover`，该域没有 `2→3` 记录。
   该域再 `serve` 后，X 凭原回执补齐全链并完成重绑。
5. **旧尝试。** S₁ 提交后丢响应，重绑只读查 S₂，应答指 S₁ 原终态，零重发、零重复占有或执行。`Denied`、`Aborted` 各测读回结案、零占有、零外效、停查。
   另测 S₁ 持久入队后真杀。S₂ 独立恢复，续办并持久裁决。X 全程不绑定 S₂。
   真杀 S₂，恢复 S₃。X 凭 `1→2` 和 `2→3` 全链一次直绑 S₃，再向 S₃ 只读查询原命令。
   按 §2.2 验真 S₁ 原请求、S₂ 持久裁决原证和 S₃ 签答。核原批零重发并正常结案。
   [`PendingBatch` 持久后、成员记 `ExecutionRequested` 前][x-unsent]杀停。重绑凭 `Accepted` 未发原证向当前 S 首请原命令一次，完成原批；同批可能已发的只查。
   混合批 A 已获 `ExecuteCommitted`、B 丢响应后查得 `Denied`。原批不改，一次落账：A 执行，B 零占有、零外效记拒。
   清除 `PendingBatch`，下一 bar 正常推进。`Undecided`、`NoRecord` 各测整批挂起、保最大责任、旧请求零重发。
   X 持久记录有效应答前，`AsKnown` 仍未知。
   上一 bar 已生效的限价买单因本 bar 价格严格穿越而成交，唯一收盘新单被 S 拒绝。
   核新单零占有、零外效，既有买单的成交、费用和新单拒绝记录在同一批内原子落账且各仅一次，再推进下一 bar。
   在 `MayHaveCalled` 后、批次提交前后分别真杀，只查 X：未提交则续办同批一次，已提交则取原结果。核占有及外效次数。
6. **H2 对拍。** 真杀恢复至共同检查点。按 §2.4 各臂验真完整回执，同轨逐位比确定性内容，进程和部署旁证可不同。
   丢响应后验真追查及答复；与 C 的因果引用可不同，原命令身份和 S、E 原终态须一致。
   验 E 在授信与 B 提交之间升代仅产生已对账差异时通过。原摘要无效、差异无法对账或业务值与时刻不等，均失败。

## 5. 受影响代码与关联票

行号取自 `origin/main` 的 `bee4b0af9d915abb16bd181a11e078836e7691ab`。具名回执合同见关联票。

| 现有入口 | #1411 承接点 |
|---|---|
| [X 配置冻结][x-profile]、[请求生产者代][x-request]、[应答核验][x-reply] | 分开历史与当前绑定。 |
| [首请与重查][x-attempt]、[发起与回读][x-observe]、[S 结果门][x-s-result] | 按原身份查证在途状态。 |
| [共用应答身份与因果引用][envelope]、[X 历史命令查询][x-query] | 分开核原请求、持久裁决原证和当前答复。 |
| [E 授权][e-auth]、[签答][e-reply] | 区分签答代与原交付代。X 首次接纳保存原代持久证据。 |
| [E 本域恢复][e-recover]、[S 本域恢复履历][s-recover] | 恢复域在升代事务内保存完整具名回执，支持按原身份只读回读。 |
| [launcher 域装配][launcher] | 核验并转交回执。响应丢失时只读取原回执。按有效代启动各域。 |

| 关联票 | 关系 |
|---|---|
| #1366、#2129、#1411、#1418 | 本裁定属 #1366。#2129 阻塞 #1411 实施，#1411 阻塞 #1418 报告。 |
| #2127、#2128、#2082 | 路径无关业务根；S 再准入和具名恢复；E/B 具名恢复。 |
| #2077、#2079、#2120、#2130 | 有序关停和同址再服务沿既有裁定；在线重拉归 #2120，连续性证据缺口归 #2130 诊断。 |

[decision]: https://github.com/Newchanlun/NewChanlun/issues/2129
[probe]: https://github.com/Newchanlun/NewChanlun/issues/2129#issuecomment-7061254919
[implementation]: https://github.com/Newchanlun/NewChanlun/issues/1411
[slice]: https://github.com/Newchanlun/NewChanlun/pull/2181
[launcher-adr]: 0039-production-entry-inventory-and-unique-launcher.md#L283-L286
[spec-store]: ../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L325-L326
[spec-fault]: ../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L326
[spec-recover]: ../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L331-L332
[spec-release]: ../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L299
[spec-known]: ../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L317
[reduce]: ../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/INTERFACE-CONTRACTS.md#L38
[retire]: 0030-exit-authorization-and-liability-retirement.md#L40
[capture]: ../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/INTERFACE-CONTRACTS.md#L35
[own-call]: ../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/INTERFACE-CONTRACTS.md#L34
[unsupported]: 0052-history-input-profile-and-model-order-unspecified.md#L276
[scheduler]: 0052-history-input-profile-and-model-order-unspecified.md#L301
[fault-trace]: 0052-history-input-profile-and-model-order-unspecified.md#L302
[six]: 0038-dual-run-determinism-recovery-seek-asknown.md#L45-L54
[h2]: 0038-dual-run-determinism-recovery-seek-asknown.md#L78-L84
[sim-replay]: 0038-dual-run-determinism-recovery-seek-asknown.md#L137
[bar-model]: 0033-history-simulation-bar-batch-model.md#L12
[bar-working]: ../../rust/src/history_simulation/model.rs#L327
[bar-close]: ../../rust/src/history_simulation/model.rs#L445
[x-profile]: ../../rust/src/history_simulation/runtime.rs#L790-L832
[x-request]: ../../rust/src/history_simulation/runtime.rs#L468-L478
[x-reply]: ../../rust/src/history_simulation/runtime.rs#L505-L518
[x-query]: ../../rust/src/history_simulation/runtime.rs#L609
[x-accept]: ../../rust/src/history_simulation/runtime.rs#L631-L639
[x-local-check]: ../../rust/src/history_simulation/runtime.rs#L658
[x-qual]: ../../rust/src/history_simulation/runtime.rs#L420-L449
[x-qual-epoch]: ../../rust/src/history_simulation/runtime.rs#L555
[x-unsent]: ../../rust/src/history_simulation/runtime.rs#L698-L708
[x-pending]: ../../rust/src/history_simulation/runtime.rs#L651
[x-s-result]: ../../rust/src/history_simulation/runtime.rs#L563-L575
[x-attempt]: ../../rust/src/history_simulation/runtime.rs#L666-L695
[x-observe]: ../../rust/src/history_simulation/runtime.rs#L702-L727
[x-eligibility]: ../../rust/src/history_simulation/runtime.rs#L742-L743
[x-resume]: ../../rust/src/history_simulation/runtime.rs#L746-L764
[x-batch]: ../../rust/src/history_simulation/store.rs#L341-L353
[x-observed]: ../../rust/src/history_simulation/store.rs#L387
[x-finish]: ../../rust/src/history_simulation/store.rs#L392-L402
[envelope]: ../../rust/src/session_protocol.rs#L618-L642
[e-auth]: ../../rust/src/economic_session/store.rs#L355-L394
[e-read]: ../../rust/src/economic_session/finance.rs#L2365-L2407
[e-reply]: ../../rust/src/economic_session/exact_command.rs#L412-L433
[cond-pairs]: ../../rust/src/economic_session/exact_command.rs#L41-L42
[e-receipt]: ../../rust/src/economic_session/finance.rs#L1731-L1735
[e-grant]: ../../rust/src/economic_session/finance.rs#L1325-L1331
[e-image]: ../../rust/src/economic_session/finance.rs#L1363-L1369
[e-root]: ../../rust/src/economic_session/store.rs#L668-L680
[b-commit]: ../../rust/src/economic_session/finance.rs#L1447
[e-unsupported]: ../../rust/src/economic_session/finance.rs#L1672-L1676
[grant-epoch]: ../../rust/src/economic_session/finance.rs#L855
[grant-proof]: ../../rust/src/economic_session/finance.rs#L1970
[grant-history]: ../../rust/src/economic_session/finance.rs#L2221-L2239
[e-lock]: ../../rust/src/economic_session/service.rs#L1584-L1588
[e-recover]: ../../rust/src/economic_session/store.rs#L1694-L1726
[e-runtime]: ../../rust/src/economic_session/store.rs#L554
[s-sup]: ../../rust/src/bin/s_session_v3/audit_owner.rs#L1370
[s-recover]: ../../rust/src/bin/s_session_v3/audit_owner.rs#L1846-L1875
[s-handoff]: ../../rust/src/bin/s_session_v3/construction_state.rs#L89-L93
[launcher]: ../../rust/src/bin/production_session.rs#L370-L448
