# ADR 0073：simulation X 凭具名恢复回执续接权威绑定

> 正本：本文件裁定同一历史会话内，E 或 S 正式恢复升代后 simulation X 如何续接对端权威。
> 最后裁定：[#2129][decision]（2026-11-21，T 类，依 #1323 Notes N-1 预授权；沿用非作者独审）。
> 受影响代码清单：见 [§5](#5-受影响代码与关联票)。

## 1. 问题与复现背景

对端恢复升代后，要裁定 X 如何续接冻结的权威代、E 来源授权与 launcher 权限是否变化、旧交换与在途责任如何留存。
[真进程复现][probe]中，E 交付后被强杀，经 #2082 具名恢复升代 1→2。旧绑定 X 首次交换报 `IdentityConflict`。
直查 E₂，旧目标代收到 `StaleWriter`，当前目标代完整读回原 `ReleasedExact`。正式全域双跑归 #1411 验收。

## 2. 核心架构裁定

### 2.1 X 凭原回执重绑，launcher 不取得写权

E 按 #2082、S 按 #2128 正式恢复。X 只接受同域、同库、同会话的具名恢复原回执。
每个换代域的回执须从 X 已绑代起逐代相接，末代等于该域当前代。缺一环就拒绝，不认裸整数，不在交换被拒后改代重试（#799、#804）。
X 在本域一次原子提交版本化重绑，保留前后绑定与全链原回执，不向中间代开放交换。双域同轮换代一并生效，未换代的域不动。
会话与 X 的身份、各自的代及 X 的事实来源不变。恢复和重绑均不改 E 的来讯授权 `authorized_sources`。

launcher 按 [ADR 0039][launcher-adr] 独占编排重绑。窗口覆盖本轮换代的 E、S 或两域，launcher 保证目标域不并发启动新一轮恢复。
launcher 先核各域回执是否续到当前代，再转交原回执并驱动 X 本地提交，不写域库。核验发现再升代，拒绝过时候选。
X 提交后仅在窗口有效且绑定仍指向当前代时启用新绑定。若窗口外升代或窗口中断使提交时的绑定过时，
X 须凭最新完整链重绑至当前代才开放交换。

### 2.2 历史按发生时的绑定查证，当前消息按发送方向验代

旧收据、原命令和在途责任按发生时的绑定只读查证，不复活旧身份，不改写历史代或因果引用。
对端请求已发送或记为 `MayHaveCalled`，且结果未知时，X 只读查询当前对端权威以确认原尝试终态。未决保最大责任，不重发请求。
既有对端尝试须只读查证结清；本域持久证据证明从未发出的命令无需查证。此后，X 凭新绑定按 [ADR 0038:137][sim-replay] 和
[受控模拟同批幂等合同][x-resume] 完成同一个未完成 bar 或批次，不跳过该批，不重复触发已发外效。
X 发起请求用自己的活动写者代作为生产者代，目标代取已提交的对端绑定。E 和 S 各用本域活动写者代签答，以因果引用绑定原 X 请求。
当前签答代不替代旧事实的原代，查询不授予调用权。

### 2.3 域各自持久提交，既有业务门禁不变

按 [SPEC C09.2–C09.3][spec-store]，交换两侧各用独立 SQLite 库、本域单写。不新增跨库锁，不用 `ATTACH`，不共用事务管理器。
E 按 [SPEC C07.1][spec-release] 在同一安全事务核交付条件，不以重绑代替。上位接口继续按原合同执行：

- [INTERFACE-CONTRACTS.md:38][reduce]：对旧代授信减保，须同时证明旧代已封口、授信未消费且责任不可再执行，并取得所有实际参与账的持久应用回执。缺证保留原潜量。
- [INTERFACE-CONTRACTS.md:35][capture]：可信来源的事实原件暂不可读时，保持 `Pending` 并封闭受影响的风险范围，不得记为 `Recorded`。
- [ADR 0052:276][unsupported]：域外命令持久记为 `Unsupported`，不交付、不执行。
- [ADR 0052:301][scheduler]：若 #1411 改变 bar 内提交顺序，须升调度版本，不得沿用 `launcher-sched/sequential/1`。

### 2.4 首次获知不倒写，H2 只容许经对账的权威代差异

对端状态与恢复观测的记录不得早于所据事实首次持久可见。按 [SPEC C08.6][spec-known]，经查询首次获知时，
`AsKnown` 取 X 本域首次持久记录已核有效应答的可见时刻，不早于查询发起首次持久可见。
不得倒填为对端提交或查询发起时刻，后续查询也不改写。

按 ADR 0038 [六面][six]和 [H2][h2]，先验真，再在共同检查点对拍：

1. 各臂用本臂不可变原始输入重算权威承诺摘要，逐一与原摘要验等，例如 E [责任图像][e-image]的 [`root_hash`][e-root] 和
   B 收据的 [`commit_hash`][b-commit]。同故障轨迹的两恢复臂，六面和全部原始摘要须逐位一致。
2. 对无故障臂 C，仅由获准代差派生的摘要可不等。比较六面全部业务、经济、资格、成交与时序输入，嵌套摘要追到原始输入。
   仅以下权威代际元数据可按已登记的恢复事件逐项对账后剥离，余项逐位零差异：
   恢复域写者代 `writer_epoch`、E 或 S 的 `producer_epoch` 与 `authority_epoch`、[授信代 `e_epoch`][e-grant]、恢复绑定履历。

部署身份与签名旁证独立核验，不进入业务 `root_hash`。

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

1. **E 恢复。** 真杀 E₁，按具名回执续接原库 E₂。原 X 首笔合规新交换成功，能读回原交付收据；身份和授权符合 §2.1。
2. **S 恢复及双域恢复。** 真杀 S₁，按 #2128 再准入并续接 S₂，原入队和结果可查。E 和 S 同轮升代时，X 只产生一条涵盖两域的有效绑定。
3. **连续换代。** X 仍绑 E₁ 时，缺 1→2 的 2→3 不得提交；全链齐备则只重绑一次到 E₃，E₂ 不开放交换。
   回执伪造、过时、跨库、跨会话或倒退时拒绝提交。注入再升代：核验发现则拒绝，提交时已过时则不放行。
4. **提交边界。** 在 X 提交前及提交后未回报时分别真杀。重开见旧绑定或已提交绑定，按原证续办后仅新增一条。
5. **旧尝试。** 覆盖丢响应、S 已提交但 X 未获知、可能已调用和已完成。核请求、占有及外效次数；未决保最大责任，旧外效零重发。
   真杀于 X 记 `MayHaveCalled` 后、批次提交前，验同批续办一次。延迟应答时，查询发起至 X 首次持久获知之间的 `AsKnown` 仍为未知。
6. **H2 对拍。** 真杀恢复至共同检查点，按 §2.4 核各臂原摘要；同轨两臂比六面与原摘要，对 C 比对账后全量输入。
   验仅有获准代差时通过，改动原摘要或业务输入时失败。

## 5. 受影响代码与关联票

行号取自 `origin/main` 的 `e6d9d3087d918fe978d1b9414b869e4493758c3c`。具名回执合同见关联票。

| 现有入口 | #1411 承接点 |
|---|---|
| [X 配置冻结][x-profile]、[请求生产者代][x-request]、[应答核验][x-reply] | 分开历史与当前绑定。 |
| [X 首请、重查分流][x-attempt]、[发起登记与旧证据回读][x-observe] | 恢复时按原身份查证在途状态。 |
| [共用应答身份与因果引用][envelope] | 保留答复生产者代和原请求因果关系。 |
| [E 来讯授权][e-auth]、[E 核目标代及回原结果][e-read] | 核当前代，保留原交付。 |
| [E 本域恢复][e-recover]、[S 本域恢复履历][s-recover] | 由恢复域核原状态、升代并提供证据。 |
| [launcher 域装配][launcher] | 核验并转交回执，按有效代启动各域。 |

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
[spec-release]: ../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L299
[spec-known]: ../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/SPEC.md#L317
[reduce]: ../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/INTERFACE-CONTRACTS.md#L38
[capture]: ../../.chanlun/review-results/issue1339-r2-spec-20260909/view/spec/INTERFACE-CONTRACTS.md#L35
[unsupported]: 0052-history-input-profile-and-model-order-unspecified.md#L276
[scheduler]: 0052-history-input-profile-and-model-order-unspecified.md#L301
[six]: 0038-dual-run-determinism-recovery-seek-asknown.md#L45-L54
[h2]: 0038-dual-run-determinism-recovery-seek-asknown.md#L78-L84
[sim-replay]: 0038-dual-run-determinism-recovery-seek-asknown.md#L137
[x-profile]: ../../rust/src/history_simulation/runtime.rs#L790-L832
[x-request]: ../../rust/src/history_simulation/runtime.rs#L468-L478
[x-reply]: ../../rust/src/history_simulation/runtime.rs#L505-L518
[x-attempt]: ../../rust/src/history_simulation/runtime.rs#L666-L695
[x-observe]: ../../rust/src/history_simulation/runtime.rs#L702-L727
[x-resume]: ../../rust/src/history_simulation/runtime.rs#L749-L764
[envelope]: ../../rust/src/session_protocol.rs#L618-L642
[e-auth]: ../../rust/src/economic_session/store.rs#L355-L394
[e-read]: ../../rust/src/economic_session/finance.rs#L2365-L2407
[e-grant]: ../../rust/src/economic_session/finance.rs#L1325-L1331
[e-image]: ../../rust/src/economic_session/finance.rs#L1363-L1369
[e-root]: ../../rust/src/economic_session/store.rs#L668-L680
[b-commit]: ../../rust/src/economic_session/finance.rs#L1447
[e-recover]: ../../rust/src/economic_session/store.rs#L1694-L1726
[s-recover]: ../../rust/src/bin/s_session_v3/audit_owner.rs#L1846-L1866
[launcher]: ../../rust/src/bin/production_session.rs#L370-L448
