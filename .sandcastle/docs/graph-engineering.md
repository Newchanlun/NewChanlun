# Graph engineering 流程（wayfinder → 裁决 → Sandcastle → 合入）

本文定义 #1323 这类大图从决策票到合入 main 的自动化流程。wayfinder 规则以 `docs/agents/wayfinder-workflow.md` 为准；本文只补它 v1 明写未覆盖的一层：**决策票与 SPEC 的代理裁决**（该文「v2 观察项」的落地；#1909 起不再有影子待批）。

## 五个面

| 面 | 组件 | 节奏 | 管什么 |
|---|---|---|---|
| 控制面 | `scripts/wayfinder_engine.mts`（已有） | 4 分钟 | 扫图、给合格实施票挂 `sandcastle` |
| 裁决面 | `.sandcastle/decision-claimer.mts`（新） | 10 分钟 | grilling 票：每票 MAIN 会话分级+考古并续接起草 → 异家族独审 → PASS 落地，否则 held |
| 执行面 | `claim-loop.mts` + `main.mts`（已有） | 60 秒 | 实施票：实装工蜂 + 独审工蜂 |
| 验收面 | `harvest.sh`（#1660 PR 模式） | 15 分钟 | 评审完成的分支推远端、基于 main 开 PR、票面登记；不合入（合入见下文「main 的合入」） |
| 观测面 | `health-monitor` + 进度页（新） | 5 分钟 / 1 分钟 | 停摆即 _red_、自愈、进度 |

**main 的合入**：不另设人工批准。**阶段 A：#2131 接入触发时不可变 PR 归属原件之前（含 #2131 先导 PR 自身）**。仓库须在服务端设置 `allow_auto_merge=false`；sweep 的设置、清单、详情、状态与撤销均绑定 `github.com` 同一仓库，先查设置，再枚举并撤除开放 PR 的已知或未知挂载；每页即登记已观察到的挂载，任一非末页不足 100 条、链尾空页（单页空清单除外）、后续页读失败或清单不稳定时，仍尽力撤销已见挂载；单笔撤销超时或失败记未确认，继续逐个尝试撤销余下挂载。清单未证完整稳定、必要 PR 详情不可读或枚举前后未确认设置关闭，整轮不派审、不续发；最终设置复核失败时对本轮全部已见 main PR 尝试撤销；沿用 PASS 的来源旧 head 状态暂不可读，或补发所需的部署准入、GitHub 服务端时间尚未证实时，只暂缓对应 PR；保留未发送的 PASS，按原 UUID 补发，其他 PR 照常检查挂载、就绪与派发；终态读回前先核完整发送意图，损坏即对账；已发布基线旧轮仅凭旧汇总、done 日志与正式远端状态一致作只读对账；旧版在途封存后重审；sweep 不写封存目录。success 写后 GitHub 暂态读失败按原 UUID 和状态 ID 只读重验；设置开启、字段缺失或证据矛盾仍隔离。补发复验明确缺当前 base/head 对象时才自动同步，复读远端坐标并重验后续发；其他原件暂不可读仍只暂缓对应 PR；只要见到任一已知或未知挂载，即使撤销请求已成功、本轮也整仓停派审和续发；等下一轮完整稳定清单确认全仓零挂载才恢复。沿用优先级探测读旧 head 历史超时时，只按非沿用排序该 PR 并单独记录，正式发布不放宽复核。sweep 另做覆盖对账：本地最新轮已有发布收据、远端仍只见旧轮时须对账；旧参数 `--review-sweep-auto-merge` 只增加三门及分类诊断，关闭时不查改动文件清单；敏感文件分类不当作原生挂载，核实无挂载不发撤销；不合入、不追平，零合入或追平 PUT（`.sandcastle/deepagents-pilot/pilot1742/review_sweep.py:915-919`）。工蜂、执行器派票 run 与 Sandcastle 实施者只开 PR；执行器交付保留 draft，验收后由主控或代理标 ready for review，再进入正式派审；App 交接后须复核非 draft 才准登记、发布或派模型。新派发只创建登记，并把已核验的完整 base/head 交给 App；冻结时任一 SHA 已变则不登记、不写状态。登记后仅 base 变化，若发送协议已持久证明尚无 pending，且无本地或远端冲突痕迹，sweep 为新 base 重新双审；发过 pending 则仍须对账。PR 锁内发现同轮已登记，交下一轮按原 UUID 认领。按审查手册，仓库 auto-merge 设置、全仓原生挂载及目标 PR 就绪状态的维护与正式 success 发布互斥：先暂停并排空发布，再维护与复核；不能证明互斥或写后失配则暂停合入并对账，不由审查器写仓库设置。标 ready 后执行器下一轮对账按交付合同把本次持有转 halted（`not_draft`），不再写这个 PR；合入后由主控释放持有。切换前所有合入由获准人工合入者执行。先从 GitHub 查仓库 `allow_auto_merge=false` 和 `main` 生效保护：开 `strict`、`enforce_admins`，三项必检 `deepagents/review` 绑定审查 App `5664795`，`ci-ok`、`DevSkim` 绑定 Actions App `15368`。PR 先追平 main，按精确改动全清单核下文两类人工确认及适用授权。核同一 PR、精确 head 三项原始 `success`：按 R09 归组定序，查正式状态的 bot、任何已返回的 `app_id`／`app.id`、`status_id` 和描述，对照本地发送意图及已有写入响应的 App 身份、登记回执的完整 PR、base 和 head；矛盾则对账。用 GitHub Actions API 分页查询 `.github/workflows/ci.yml` 与 `.github/workflows/devskim.yml` 各自精确 head 的 `pull_request` 运行，选最新适用 run/attempt 并核对应 job/Check Run；须为本仓 Actions App `15368`、精确 head、`status=completed` 且原始 `conclusion=="success"`（拒绝 `skipped`、`neutral`），`run.created_at >= pr.created_at`，以全分页 PR 时间线确认无 `base_ref_changed`、`automatic_base_change_succeeded`、`automatic_base_change_failed` 等改投事件，且 `run.pull_requests` 唯一指向本仓、本 PR 和 `main`。用 GitHub PR 列表（含已关闭 PR）核是否有同 head 的歧义 PR；有歧义、缺唯一归属或原件不全即拒合。如复用原双审 PASS，除核对两轮补丁摘要外，须核原 `base_sha` 在当前 `base_sha` 的第一父链上，逐笔确认中间主线提交未触碰任何补丁路径（改后回退也不放行）；缺对象或任一不符须重新双审。不用 sweep 的诊断绿灯代替人工核验。GitHub 服务端 UTC 秒须严格晚于正式状态创建／更新秒及两项 CI 适用完成秒。写入前按 R09 同源口径盘点仓库和组织的全部并发写入／触发入口：包括正式审查登记入口、具备 `pull_requests:write` 或等效改投能力的主体（含 PR 作者）、CI／DevSkim 重跑入口及能为同 PR 同 head 创建新运行的 PR 事件触发源、全部 Commit Status 发布主体（含其他 PR 对同 head 的发布）。盘点须覆盖自动化工蜂、远端协作者、App 及其令牌、直接与继承授权。排空在途写入与已受理但尚未列出的触发，书面确认各入口已冻结、合入由单主控独占；无法证明有效覆盖全部入口即拒合。在冻结下紧前重验同一 PR 与精确 head 的三项原始 `success`（含服务端跨秒）、同一 (PR, head) 的最新登记轮已完结并已正式发布 PASS（所选 `status_id` 须属于该轮；在锁内按完整登记原件的 `registration_seq` 与独立水位的提交数及有序前缀摘要核对；缺全序即拒合，不按墙钟或 GitHub 可见状态倒推；最新轮在额度门前未发 `pending` 也不得采信旧 PASS）、`main` 禁止删除、`base.ref == "main"`，并从 GitHub 核 `refs/heads/main` 的完整 SHA 严格等于本轮正式审查的 `base_sha`，再在普通 merge 命令中显式绑定仓库、已核验的 PR 号和完整 head：`gh pr merge <PR> --repo Newchanlun/NewChanlun --merge --match-head-commit <head>`；head 或 main 漂移即中止并从头核验。合入后立即从 GitHub 回读，确认落地提交在 `refs/heads/main`、恰有两父且实际第一父的完整 SHA 严格等于该 `base_sha`、第二父为 `<head>`、落地树与第二父同树，并重查全分页 PR 时间线仍无 `base_ref_changed`、`automatic_base_change_succeeded` 或 `automatic_base_change_failed`，并重核精确 head 的三项仍为原始 `success`；任一不符或缺证不得报通过，立即对账。连续保持冻结，直到合入终态与写后回读明确，且整图验收所需的同一截止原件已封存并读回。以实际合入为截止，保存精确 head 的全作者 Commit Status 与 Check Runs 的完整原始页链、GitHub 服务端时间、两项 Actions 工作流的完整 runs／attempts（含对应 job）和所选正式评审状态的 App 发布及登记原件；将其绑定实际合入提交、PR、base 和 head，核实实际落盘和完整性后才解冻，不等 #2131 清查补录。请求结果不明或截止缺证须保持冻结并先对账。阶段 A 仍依赖服务端三门、`strict` 和 `enforce_admins`；阶段 B 新增触发时不可变归属原件与 R09 的 `merge_intent`／`send_grant` 受控入口。由 #2131 先导 PR 把 GitHub 服务端触发时不可变的 `(pr_number, base_ref, head_sha)` 归属原件接入上述两个工作流，独立验收通过后才启用 R09 统一受控自动入口。**阶段 B：#2131 上线切换后**，所有面向 `main` 的合入（包括 review_sweep 与人工合入）只走 [ADR 0064](../../docs/adr/0064-at18-whole-graph-acceptance-and-closeout.md) R09 的同一受控入口。签发前，入口独立核验并归档当时生效的 `main` 分支保护／规则集（三项必检 `deepagents/review`、`ci-ok`、`DevSkim` 均绑定预期 App，仅受控发送身份可写入和合入，普通写入者及管理员不得绕过；规则缺项或漂移即拒），以及先独立枚举的目标 PR／精确 head 两项 CI 工作流的全量 `workflow_runs` 与全部 `attempts`；确认没有在途或非成功的更新，才核 `ci-ok`、`DevSkim` 的原始 GitHub Check Run（绑定 App、`head_sha` 等于该 head、有 `check_run.id`、`status=completed` 且原始 `conclusion=success`，拒绝 `skipped`、`neutral` 和其他非 `success`）。两项 CI 均须按 R09 唯一归属到指定 workflow、`run_id`、`run_attempt`、job 及目标 PR 的 `pull_request` 事件和精确 head；#2131 切换前须在 CI／DevSkim 工作流接入独立的服务端运行身份原件；GitHub 服务端在触发时直接从可信 `pull_request` 事件上下文渲染并固化 `(pr_number, base_ref=="main", head_sha==H)`，其中 H 取事件的 PR head SHA，不取测试合并提交 SHA。原件留在对应 run 的服务端 job／run 元数据（如独立身份作业名），合入后即使 `run.pull_requests == []` 仍保持原值。只借用 `.github/scripts/ci-rust-reuse.py:7-11` 的服务端渲染信任模型，不借用 `:12-20` 的分支历史推断 PR 身份。#2131 切换验收以切换前已独立验收并钉死的工作流提交 SHA 与文件摘要为启动依据，须证明受控入口采用该版本及其可信事件字段。切换后每笔受控运行须不可变地绑定其实际执行时已批准、独立验收并钉死的工作流版本（提交 SHA 与文件摘要），且该版本在该笔合入时仍须生效；工作流升级须先获批准并完成独立验收、钉死新版本才可生效，按生效顺序保留版本链。最终整图验收头 F 形成后，先核 F 的工作流文件及其摘要等于链中最新已验收版本，再从 #2131 切换基线到 F 逐笔独立复验：每笔纳入验收的受控运行只认其合入时生效且实际执行的已验收版本，不收未验收的漂移版本。既有运行的原始绑定持续有效，不得改写归属、拿新版本倒证旧运行或放宽 R09 的不可变绑定。PR 代码不能通过修改工作流、作业输出或令牌冒充该原件，制品、日志、调用方传值及当前 `run.pull_requests` 均不能替代。缺可信原件或不能证明不可伪造，不得切换。签发前独立核该绑定、`run.created_at >= pr.created_at` 和本 PR 的全分页无改投历史，不用当前 `run.pull_requests` 或同分支历史替代；同 head 的 `workflow_dispatch` 不计。全部重跑入口、能为同 PR 同 head 创建新 run 的 PR 事件源，能改投目标分支的 `pull_requests:write` 及等效主体，以及全部 Commit Status 写入主体（均含远端人工）须按 R09 在签发前完成权限盘点、冻结与排空；已受理但尚未出现在运行列表的触发也须排空。冻结须连续覆盖至终态原子封存，不能证明签发前条件则不签发 `send_grant`。受控发送端在同一锁内自行取得完整精确改动清单、分类两项硬门，并验证和归档每个命中类别适用的、绑定当前 PR 及精确 base/head 的用户授权原件；缺证不签发。持锁等 GitHub 服务端秒严格跨过正式状态及两项 CI 的适用时间戳，再重读确认未变且仍合法。先持久留存并读回 `merge_intent` 与 `send_grant`，再发合入请求；代理不得只凭分支保护直接合入。按 R09 留预检、截止快照及终态；完整截止复核、终态目标读回与连续冻结签章均先于 PASS 原子追加，实际落盘核对后才解冻。合入后按 R09 先独立查询归档两项工作流的全量 run 及全部尝试，以实际合入为截止证明无在途更新（即使还没有汇总 Check Run）；再归档精确 head 的全量原始 Check Run，独立回读服务端 job／run 上仍保留的触发绑定并与签发前原件对账（即使 `run.pull_requests == []`），并核合入后的 run／attempt／job／Check Run 与 PR 历史，核两项 CI 不变的归属、原始 `conclusion=success` 及严格时序，不沿用被取代的旧结果。G0（含）后的主线集成都须是普通 merge commit，恰有两父，第二父是实际获审的 PR head，落地树与第二父同树；旧入口期间的历史证据按 R09 基线／过渡规则核验。

**人工确认只保留两类**：实盘下单与资金（含账户/交易激活，按 ADR 0041「授权来源与生效边界」交还用户签署，见「1. 分级」的资金与权限硬门）、密钥与凭证。CI 与分支保护配置由代理决定、事后报告，不需要人工确认（2026-11-08 用户裁定，原话与范围见 [#1742 裁定留痕](https://github.com/Newchanlun/NewChanlun/issues/1742#issuecomment-6719202631)）。授权范围的边界：代理可以改 CI 与分支保护的配置，但不得借此关闭或放宽「main 的合入」规定的三项门禁（`deepagents/review`、`ci-ok`、`DevSkim`），不得取消 strict、绕过分支保护或跳过切换后的 R09 受控入口。其余普通研发流程不设等人批准的门。spec 与 P 类决策同 T 类一样，起草后经非作者独审 PASS 由代理裁定并记账（#1909，用户直接授权）；BLOCK 返修，缺有效独审不放行。

### #1742 执行面依赖（PR #1915）

保留 DeepAgents。PR #1915 改了控制面写前重验、decision-claimer 的 T/P 代理裁定与资金硬门，以及执行器的释放（本机先记 `released`，排空后摘镜像）和队列的已合入不重派。PR #1921 把 `deepagents-pilot/pilot1742/executor.py` / `approval.py` 的 SPEC 准入从 SPEC_AUTHORIZATION 用户签署门改为认编排账号发布、绑定当前正文的非作者 SPEC 裁定，不再请求人工 SPEC 签名。宿主从 `origin/main` 自动更新（见「宿主约束」），合入即部署；精确集成版本通过首次队列执行验收后，才可声明新 PASS 贯通执行器。

## 裁决流程（每张 grilling 票）

### 1. 分级

主控模型 `gpt-6.1-sol` 读票面与关联票，判一类，并在票上评论一行分级理由：

- **T 类（技术取舍）**：数据结构、接口与 seam、owner 落点、状态机与事件 schema、测试锁、迁移步骤、恢复语义。有权威源或本仓判例可援引。resolution 首行「本条依 #1323 Notes N-1 预授权判定」。
- **P 类（政策）**：资金与费用参数（本金、量档、cap、分配）、风险偏好、真实场所/账户/权限、关图与 #1279 去向、Destination 改写、产品 taste、本仓无先例的新取舍。resolution 首行「本条依 #1909 代理独审裁定」。

两类走同一条起草—独审—落地链（#1909）；分级只决定授权引用与 R4/R7 的审查口径，不再增加普通人工审批。P 类中的资金/账户/权限议题可裁定方案，不能因此代签实际外部操作。拿不准一律判 P。完成标准：票上有 `分级：T|P — 理由` 评论。

### 2. 考古

用户 2026-10-20 令：「所有的裁决票都要先考古」。考古是三条既有规矩在无人值守裁决面上的执行，不另立机制：

- `/grilling`：「If a *fact* can be found by exploring the environment … look it up rather than asking me. The *decisions*, though, are mine」——事实由代理查完，决定才问人，每问附推荐答案。
- `/grill-with-docs`（= `/grilling` + `/domain-modeling`）：对照 `CONTEXT.md` 与 `docs/adr/`，已裁的直接用，与词汇表或代码冲突的当场指出。
- AGENTS.md「开之前先搜（两路）」与 ADR 0012 裁定一、四：tracker 含已关闭票与评论，仓内含推论层；推论层主张可援引，推理链搬进票内重过。ADR 0012 代价第 4 条「每张裁定票前多一个 AFK 子代理」即本步。

无人值守下没有人能当场纠正「这个早定过了」，所以胶水只补一件事：把查过的证据落成可复核的文件。主控模型 `gpt-6.1-sol` 只读取证，逐个待决点（Q1、Q2…）两路各至少一条查询，归一类：

- **A 已裁**：正本层或已关票 resolution 明写。写出处，直接沿用，不再列为待决。
- **B 有先例未正式裁**：推论层、票评论、代码常量或夹具在用。写出处与推理链，作为默认候选，以「默认值，确认或否决」呈现。
- **C 确未设计**：列出已搜关键词，标缺口去向——`decision` 由起草者按推荐答案裁定，必带推荐答案及推导依据；`research` 是仓外事实，按 wayfinder 开 research 票由 `/research` 子代理解决；`probe` 缺读数推不出推荐值，按 `wayfinder-workflow.md` 反面判据③派探针票。

决定等事实（`/wayfinder` Ticket Types：research 票「surface a fact a decision waits on」）：考古有 `research`/`probe` 缺口的票（T/P 同）不起草、不落地，进 `held`（`fact_gap`），票上列出要开的缺口票；主控按 `/graph-run` 第 3 步开票并接 blocking 边。

资金与权限硬门（ADR 0041「授权来源与生效边界」节）：分级同时输出 `user_gate`，逐项列出本票要签的真实资金投入/取出/改额、账户/场所激活、真实交易量档与容量、成本/风险阈值，以及凭据和权限授予，每项带依据。`user_gate` 非空的票（T/P 同）不起草、不落地，进 `held`（`user_authorization`），挂 `ready-for-human`，票上列出待签事项。只定方法、推荐值或实现方案的不列。票上已有签署的事项照样列出，并在 `signature` 写签署评论的编号，由宿主逐项核对（`unsignedUserGate`）；核对不过的项仍按待签交还。分级输出缺 `user_gate` 或不成形时按非空处理；本地落盘的旧分级记录（`classify.json`，含硬门字段之前生成的）缺 `userGate` 时同样按非空处理，沿用旧分级的续做与未推送的 `reviewed_pass` 断点都交还用户，不落地。用户在票上写首行恰为「退回：签署」（全角冒号，只容许行尾空白，多一个字如「退回：签署但不批准」都不算）的评论，其后每项一行，严格写成 `- <字段>=<签署值>；有效域=<有效域>`（例：`- 真实账户共同 cap 签署值=5000 USDT；有效域=BTC 实盘 V0`），下一轮整链重跑，起草照引该评论。字段逐字照抄待签清单；签署值是一个值，可带一个字母单位（`5000 USDT`、`0.5%`、`BTC-PERP`）；有效域是一个不含句读的短语。宿主只认编排账号发的、首行恰为「退回：签署」且有这样一行的评论（`parseSignatureLines`）：只在正文提到字段名、缺值或缺有效域、值或有效域为空或是否定词（不签、待定、暂不、撤回等）、值写成一句话、同一字段写了多行，都按未签署交还；返修用的其他「退回：…」评论（事实已补、补材料、改法）不算签署；落地时摘掉本流程挂的 `ready-for-human`（以票上有本流程的「裁决暂停（待用户签署）」评论为准，别处挂的不动），签署后重跑转入其他 held 原因时同样摘掉。主控不代用户发这条「退回：签署」。代理与用户共用同一 GitHub 账号，这条评论的作者无法机器区分（现有信任模型，本流程未改变）。

机械校验：两路缺一、tracker 未覆盖已关闭票、A/B 缺出处、B 缺默认值、C 缺关键词或去向、C 类 `decision` 缺推荐答案，都带问题重跑一次（重做时仍用主控模型重跑）；仍不过的问题交审查，草稿因此 BLOCK。

分级与考古由主控模型一次联合调用完成（#1742 M1，角色 `triage`），输出同一 JSON 里的 `class`/`reason` 与 `points`，仍分别落 `classify.json` 与 `archaeology.json`；分级判据与「拿不准一律判 P」不变。考古重跑（机械校验不过、重做）沿用已得分级，不再分级。上次已分级而考古未完成（含旧两段式中断）时，下一轮在 MAIN 会话仍有效时读回 `classify.json` 只补考古；没有 MAIN 记录的旧两段式断点保留原恢复方式。分级评论票上已有即不重发，认领在自己名下不重复认领。

独审指出考古路径、行号或命中表述错误时，已解析且有依据的 **R8 BLOCK** 会在既有 `redo` 轮内回流给同一 MAIN 会话的 `triage`：固定当前 T/P 分级，携带 R8 原文和机械问题，宿主解析返回值后更新考古原件，再交起草和下一轮独审。缺 R8、R8 缺依据、解析失败或仅其他规则 BLOCK 不触发此回流；已有机械不合格返修保留原恢复方式。语义返修不新增重做额度，不开放模型 Edit/Write；两轮 BLOCK 后的终态仍须走正式退回与归档流程，不提供终态同 session 追加轮次。

考古版本保存在 `archaeology.attempt<N>.json/md`（N 为产生该版本的起草轮号），旧版本与旧审查不改写。R8 返修另在 `archaeology.repair<N>/` 保存每次调用的冻结 intent、返回回执和新原件。`main-rounds.json` 先绑定完整 json/md 版本，再发布顶层别名；恢复时从检查点补齐别名，下一轮 review 使用该版本。回执已保存而原件发布中断时复用回执，不重复模型调用；仅有 intent、尚无已保存回执时停止自动续接，不以自动重试消耗第二次调用。若 runner 已抛错，宿主另存 `call<N>.error.json`：观察时间、调用序号、intent 路径、固定原因枚举（限流、超时、网络、护栏、其他上游临时错误或其他）和沿用既有 `isRetryable` 判据的布尔值；不存任意原始错误文本。恢复错误区分“已观察到调用失败”与“无回执、结果未知”，均给出 call 序号和 intent 路径。检查点仍沿用原重做与引用专修额度。这些返修原件随 MAIN 会话一起退役留档。

机械不合格返修在 `archaeology.mechanical<轮号>-<代号>/` 缓存返回回执；别名发布后、检查点提交前中断，复用同代回执恢复 json/md 与检查点，不再调用。已提交一代但仍机械不合格的恢复可开始下一代；无回执的机械失败仍沿用原有恢复条件，不套用 R8 的未知结果停点。旧检查点没有绑定考古来源时，现存别名仅标 `origin: legacy`、`attempt: null`，保存为 `archaeology.legacy.json/md`，不能推定它属于第1轮。

回执以首次落盘的 intent 为审计依据：恢复校验 model/role/cwd，不因票面新增普通分级评论导致 prompt 重算不同而重发；R8 intent 的冻结提示保持原样，不改写为当前提示。

完成标准：`/Volumes/AgentStorage/decisions/<票号>/archaeology.md` 与 `archaeology.json` 落盘，每个待决点有查询词、命令、命中与归类。只验考古：`node --import tsx .sandcastle/decision-claimer.mts --archaeology-only --ticket <号> --out <目录>`（不看票是否已关，不写 GitHub）。

### 3. 起草

起草不另起上下文（#1742 F4）。分级考古所在的本票 MAIN 会话经宿主校验分级后，用 Claude CLI `--resume <id>` 续接起草，上文的工具调用与结果都留在历史里；首稿用该会话当前模型（默认 `gpt-6.1-sol`）。会话记在 `<票号>/main-session.json`，绑定票号、取证 `sourceCommit` 与开会话时的评论水印；取证提交变化、记录损坏或水印后出现退回时旧会话改名 `main-session.retired-<k>.json` 作废，对应 `classify.json`、`archaeology.json` 与 `archaeology.md` 整组以 `.retired-<k>` 后缀留档，另起新会话重新联合分级考古，不在新检出上续接旧历史。每次重新联合分级都在模型调用前撤下旧组；新分类已落盘而考古写入前中断时，只补本轮考古，不拼接旧考古。起草中断后重入且会话有效时，沿用已落盘分级与考古，在同一会话继续起草。`main-rounds.json` 绑定同一会话保存轮次、重做与引用专修额度、反馈、草稿和独审阶段；独审中断只续审已完成草稿，解析失败不计 BLOCK，也不重发额度。轮次账本随 MAIN 退役，已完成的每轮草稿与独审分别保存在 `draft.attempt<N>.md` 和 `review.attempt<N>.json`；检查点损坏或旧会话已有轮次却缺检查点时保留原件、停止自动续接。live 认领前先校验本票 MAIN 会话；若上次取消认领失败，仅当前唯一 assignee 是本人且存在有效恢复记录时允许续做，不重加 assignee。其他人的认领或别票会话不能据此放行。模型工具仍只读，产出固定结构的 resolution 草稿：问题、权威依据、候选、裁定、验收清单、受影响票与 blocking 边变化、授权引用。

权威依据逐条带可回查位置：`docs/chanlun/text/blog/<课>.md:<行>`、ADR 路径、票评论链接。引原文按 `docs/agents/doctrine-rules.md`「文档层名分」节的四步核行号、逐字、作者归属、行内注。验收清单每项必须是命令、测试名、文件存在或票状态之一。

遇缠师原文无定论、有多个可行候选的待决点（`[新缠论:选择]` 或参数类），按 [ADR 0041](../../docs/adr/0041-degrees-of-freedom-configurable-not-excluded.md) 优先裁为「可调字段 + 默认值」：落进具名版本化记录，写默认值与出处、可选值及代价，改值即新版本；另一种合法取值保留为可选值。已裁定签署前不得代填的字段（资金、量档、容量、成本门 θ、风险阈值等），默认值写 `AwaitingPolicy`（不签不跑、无备用值），数值只以「推荐值＋出处」列进签署单；本票正是普通研发字段的授权票时，按考古出处与推导给出裁定值并交独审核对，来源写代理独审裁定，不写 UserSigned。真实资金、交易激活与凭据权限的签署仍须对应用户授权：起草提示第 11 条要求这类事项不给签署值、只写推荐值并在「问题」段写明交还用户，独审 R8 不把交还用户判 BLOCK。违原文、违已裁推论、被实测否证、属 #799 兜底或与现行判据构成同一判断宽严两档的候选照旧排除。

起草按考古处置待决点：A 类沿用；B 类采纳默认值，否决须写依据与替代值；C 类 `decision` 按推荐答案的推导给出裁定值。草稿本身就是裁定，不把任何待决点留给用户。草稿末尾附「考古对照」表，每个考古点号一行。覆盖检查使用 CommonMark 语法树，保留三级等从属子标题、合法嵌套列表和段落续行，在同级或更高级 ATX/setext 标题结束。节外文字、HTML 注释、真实缩进代码块和 fenced 代码块（包括引用内代码与 `canonical_edit`）中的 Q 编号不补覆盖。

七段与流程表之后只附一个 `canonical_edit` 代码块，且只声明一个 `正本落点：<路径>`。目标仍限 `.chanlun/definitions/`、`docs/adr/` 或 `CONTEXT.md`，新建和修订都可用。

新建文件给完整最终正文：

```canonical_edit
{"version":1,"operation":"create","path":"CONTEXT.md","content":"# 词汇\n\n## 词\n定义。\n"}
```

修订已有文件先读原件，再给精确替换：

```canonical_edit
{"version":1,"operation":"edit","path":"CONTEXT.md","replacements":[{"before":"旧定义。","after":"新定义。"}]}
```

`before` 非空且在每一步当前文本中唯一命中，替换按序执行；未改章节、换行和末尾字节保留。`create` 只用于不存在的文件，`edit` 只用于已存在文件。正文不得夹入「引用自证」「考古对照」或编辑合同。宿主不把 resolution 整稿追加进正本，也不做模糊匹配。教义正文的三行头、日期、票号与受影响代码清单由起草者写入，交独审核对。

新 ADR 起草用 `NNNN` 占位，宿主在独审前分配真实编号并同步草稿与编辑对象；已有 ADR 修订保留原编号。宿主对固定 `sourceCommit` 原件生成 `CanonicalPlan`（`edit/sourceCommit/before/after/diff`）。T/P 两类的这份编辑在独审 PASS 后都由宿主落地。

完成标准：草稿文件落 `/Volumes/AgentStorage/decisions/<票号>/draft.md`，七段、两张流程表与唯一编辑对象齐全，最终编辑可确定性应用。

### 4. 独审

审查者另起无会话进程（`--no-session-persistence`，不带 MAIN 会话 id），只拿草稿、`archaeology.md`、源文件以及宿主生成的最终 Git diff 和完整 JSON 转义 `before/after`，看不到起草推理。起草与独审必须属于不同模型家族，独审模型按该轮实际起草模型选择（首稿 GPT 则 Opus 审，Opus 写则 GPT 审）；按 R1–R8 逐条给 PASS 或 BLOCK：

1. R1 每条引用回查成立。
2. R2 不与 `.chanlun/definitions/`、`docs/adr/`、#799 收敛通则、#804 总缝规则、ADR 0041 自由度通则冲突。把原文无定论的合法候选当错误排除或写成常数、未落为带默认值的可调字段，判 BLOCK；把原文语义或已裁推论改成可调、把同一判断的宽严两档做成可调字段、或让可调字段运行中换值，也判 BLOCK。把代理裁定记成 UserSigned、或把普通 P/SPEC PASS 当成真实资金/交易/凭据权限，按 ADR 0041 同样判 BLOCK。
3. R3 验收项全部可执行、判据二值。
4. R4 不越出 Destination；T 类草稿里没有夹带 P 类取舍。核对实际正本 diff、完整原件和结果：编辑与裁定一致，三行头、日期、代码清单正确，无关章节未丢失；合同缺失或正文不一致即 BLOCK。
5. R5 不新增同一判断的宽严两档或失败兜底。
6. R6 受影响票与 blocking 边清单完整。
7. R7 分级正确。
8. R8 考古成立：抽查 `archaeology.md` 至少三条命中并复跑查询，另对任一 B/C 点换说法复搜。草稿把 A 类当待决、把待决点留给用户批复而不裁定、B/C 类缺查询证据、「考古对照」漏点，或 C 类 decision 的裁定值没有推导依据而在案先例未列出，判 BLOCK。

独审者的 PASS 放行本票获审文书与普通研发实施，不再等待普通人工批准；实际资金/交易/凭据权限仍适用 ADR 0041 的独立硬门。

完成标准：`review.json` 落盘，八项各有结论与依据，并保存与 `summary.json` 一致的 `canonicalPlan`。BLOCK 时在同一 MAIN 会话保留本轮实际作者模型并带上审查意见。只有 R1 引用类 BLOCK 且尚未专修时，下一轮只改引用；否则尚未重做时，重做一次。重做和引用专修各至多一次，连同首稿合计至多 `decisionMaxRounds` 轮（默认 3）；两种机会都用过或总轮次已满仍 BLOCK，进 `held`（`review_blocked`），不改判、不落地。每轮独审仍按实际作者选择异家族。审查输出两次都解析不出（`review_parse_error`）不计 BLOCK，也不计 PASS。

### 5. 落地

- **PASS（T/P 同）**：正本写进 `decision/<票号>` 分支（`.chanlun/definitions/`、`docs/adr/` 或 `CONTEXT.md`），票上发 resolution 评论，首行按分级写授权句（见「1. 分级」），并附草稿、审查路径；票上若还挂旧 `needs-approval`，或本流程挂过的 `ready-for-human`，发 resolution 前摘掉。决策文档按日批量开 PR；PR 合入后关票，map 的 Decisions so far 加一行，接新 blocking 边。
- **held（不放行）**：原因四种——`review_blocked`（轮次用尽仍 BLOCK）、`fact_gap`（考古事实缺口）、`invalid_landing`（获审草稿缺合法落点）、`user_authorization`（触及资金与权限硬门，待用户签署）。依次写入：票上发「**裁决暂停**」评论（BLOCK 表、缺口清单或待签事项）、`user_authorization` 时挂 `ready-for-human`、摘旧 `needs-approval`、取消认领；每步落 `heldDone` 断点（`held_pending`），中断后只补没做完的步。dry-run 只登记这些写入，断点留在 `held_pending`，同一输出目录的 live 轮照补。除 `user_authorization` 的 `ready-for-human` 外 held 不加标签，也不改判；非 `user_authorization` 的 held 摘掉本流程此前挂的 `ready-for-human`。
- **返修入口**：held 票在 `summary.json` 的评论水印之后出现编排者账号首行以「退回 / 驳回 / 打回 / 否决 / 不批准 / 不同意」开头的评论，下一轮作废旧 MAIN 会话并整链重跑（新分级、考古、起草、非作者独审）；没有这样的评论，claimer 不重跑、不调模型。

宿主确定性执行获审 `canonicalPlan`，不再调用 land 模型；triage、draft、review 的模型工具权限均只读。写入前核目标及父目录不是符号链接，当前目标与获审 `before` 逐字一致。main 无关文件前进可继续，目标漂移则保留 `reviewed_pass` 并要求重新起草、独审。提交前核工作树仅有目标改动，暂存与最终 commit 的目标 blob 均等于获审 `after`。

断点恢复使用 `commitBase` 与 `committedSha`：commit 已完成但回执中断时，核父提交、唯一改动文件、精确正文和提交消息后复用同一 SHA；每次实际 push 前重新 fetch main，核 main 上目标原件仍与获审 `before` 逐字一致，否则保留 `reviewed_pass` 并要求重审。push 回执中断时先查远端，远端已是同一 SHA 则只补记录，不重复推送，也不受之后 main 变化影响。`landedSha` 已存在则只补 resolution 评论。旧未推送 `reviewed_pass` 若缺编辑合同，明确要求迁移并重新独审，不拿旧 PASS 自动补写；旧已推送 `landedSha` 仍可只补评论。草稿、独审原件与断点合同不一致时拒绝续做。

这些检查只管决策文档的落地；PR 合入 main 按上文「main 的合入」。

### 6. 解锁

wayfinder_engine 下一轮重扫；FU blocker 全关的实施票被挂 `sandcastle`，进执行面。

放行判据（2026-10-20 图审计第 13–15 条修正）：扫描集是 open 的 `ready-for-agent` ∪ `wayfinder:impl`；实施票按 `[impl]` 标题或 `wayfinder:impl` 标签认（决策票除外）。批准态沿 sub_issues 子树递归：祖先链上有 SPEC 的票，链上每张 SPEC 都已批准才算批准；没有 SPEC 的 map 直挂票及其子票继承 map 直挂 SPEC 的批准态，且仍须带 `ready-for-agent` 才进放行队列。有任何 assignee、有 open blocker、带 `queue-policy.json` 的 hold 标签（`needs-approval`/`ready-for-human`/`needs-info`/`needs-triage`/`wontfix`）、或仍有 open 子票的汇总票，一律不挂 `sandcastle`；挂之前重读单票及其批准态依赖的全部 SPEC 正文、状态和评论，用 `isSpecApproved` 重验；嵌套 SPEC 的外层驳回不能被内层 PASS 覆盖。`needs-approval` 已无流程会添加，留在 hold 里只为不让存量票被批量放行：实施票上的旧标签由主控逐票核实依赖与 owner 后摘（#1909）。

SPEC「已批准」= 编排者账号的有效结构化 SPEC 裁定（见下节）；所有票都须绑定非作者独审 PASS，任何日期的自由文本「批准 / 通过」都不算。驳回词任何时候都撤销。

裁决面 decision-claimer 在 live 与 dry-run 下都跳过本地已落地（`done`/`land_t` 且无断点）的票、held 且水印后无退回评论的票，以及已关闭、已有 resolution、或编排者账号首行「用户 … 批复」评论的票（之后的「退回/驳回/重写」评论会重新打开）。带旧 `needs-approval` 的 grilling 票照常入选。要重跑已落地的票，先把 `/Volumes/AgentStorage/decisions/<票号>` 改名（先例 `1530.returned-20261020`）。

**旧影子模式恢复**：本地 `summary.json` 是 `shadow_p` 或断点 `shadow_p_pending` 的票，下次被选中时整目录改名为 `<票号>.shadow-p-retired-<k>` 留档，按新流程整链重跑。旧 P 稿把 C 类决定留给用户批复，不能当作代理裁定落地，旧 PASS 也不复用；票上已有「用户 … 批复」的照旧跳过。

## SPEC 裁定（#1909）

SPEC 起草后由非作者独立进程审查。独审者在原件 JSON 中记录所审票号、正文摘要、双方会话或进程身份与结论，并附 R1–R6 意见。身份使用具体会话或进程标识，同模型的两个进程可独立审查。

```json
{
  "specNumber": 1340,
  "verdict": "PASS",
  "author": "draft-session-id",
  "reviewer": "review-session-id",
  "digest": "<独审所读 GitHub body 的 specBodyDigest，64 位小写十六进制>",
  "findings": []
}
```

`verdict` 只能是 `PASS` 或 `BLOCK`。`specNumber` 是正整数；作者与独审是非空单行文本，去首尾空白、忽略大小写后必须不同。`digest` 在独审时从所读正文计算：统一 CRLF 为 LF，去末尾空白，取 UTF-8 sha256。`specBodyDigest` 导出同一算法。原件来源与身份真实性由调用者负责，发布工具检查字段形状、身份不同、票号和当前正文绑定。

发布时读取原件，不重新生成所审摘要。先生成成功，再发送评论，避免失败时提交空评论：

```bash
npx tsx scripts/wayfinder_engine.mts --spec-ruling 1340 --review-file /Volumes/AgentStorage/spec-1340/review.json \
  > /Volumes/AgentStorage/spec-1340/ruling.md && \
  gh issue comment 1340 --body-file /Volumes/AgentStorage/spec-1340/ruling.md
```

工具只读 GitHub 和原件并向 stdout 输出；`证据` 保留实际读取的原件路径。PASS 与 BLOCK 都须匹配当前正文；不匹配时无评论输出，重新独审当前版本。生成的评论格式为：

```text
**SPEC 独审裁定：PASS**
SPEC：1340
作者：draft-session-id
独审：review-session-id
正文 sha256：<独审原件中的 digest>
证据：/Volumes/AgentStorage/spec-1340/review.json
```

wayfinder_engine 只认编排者账号的结构化评论，放行与撤销不对称：放行要严，首行去掉行尾空白后必须恰为 `**SPEC 独审裁定：PASS**` 或 `SPEC 独审裁定：PASS`，结论后多任何字（`PASS不通过`、`PASS (draft)`）、半角冒号或引用/标题/列表前缀都不算合规 PASS，不放行；合规 PASS 正文里另写驳回词同样不放行。撤销要松，后续任意一条编排者评论只要正文任意位置（NFKC 归一后，不论首行位置、开头空行、HTML 注释、代码块或列表/表格前缀）出现「SPEC 独审裁定」、而它本身又不是合规 PASS，就撤销前面的放行，不要求整行合规——半角冒号、引用/标题前缀、结论后缀、不成形的 BLOCK（如 `SPEC 独审裁定：BLOCK。`、`SPEC 独审裁定: BLOCK`）都算撤销；正文任意处命中驳回词也撤销。两条路径都不看对方是否合规，不能让格式偏差的 BLOCK 因为「首行解析不出结构化裁定」就被当成普通无关评论放过——那会让撤销退化成放行。消费时再次核对票号、非作者身份、证据位置和当前正文摘要。正文修改即使发生在生成评论后，也会使 PASS 失效。扫描结果只用于规划：拆票在解析当前正文时及每次创建前重验，正文偏离本轮计划即停止；挂队列在写标签前重验全部依赖 SPEC。

拆票采用准备后发布合同。create 同时写入 SPEC 与计划项身份，不带 ready-for-agent、sandcastle 或新队列标签。关联中断或 create 响应丢失后，通过 REST 分页账本找回同一票，不按标题齐全判完成。已创建票的关联与 blocking 边继续补齐；裁定失效停止新建与发布，不删除已建票。按身份标记找回票时只认编排账号自己建的 issue（作者为 `orchestrator_login`，排除 PR）；外部账号预建的同标记票或贴了标记的 PR 不被认作实施票，也不会让恢复因「多张票」失败。按标题找回的旧票只看已挂在图下的子票。尚未发布的票（含按标题找回的旧票）每轮按当前 SPEC 重写引擎写的部分：从身份行到 `<!-- wayfinder-ticket-end -->` 为止，内容是身份、`Part of [SPEC #n]`、决策链和目标，维护者不要在这段里写字。结束标记以下是票上不属于引擎的文字，逐行保留在「迁移前原票正文」节下，其中的 SPEC 链接改成纯文字，保证全文只有当前这一个 SPEC 链接（DeepAgents 准入要求唯一）。早期引擎的票没有结束标记：只去掉身份行与那一行 SPEC 链接，旧的「目标」标题改为「迁移前的目标」，其后的旧目标与后来追加的验收条件、范围、人工说明原样保留。已发布的票要停放时挂 hold 标签（如 `needs-info`、`ready-for-human`）：引擎不再补 `ready-for-agent`，也把它算作已拆齐；只摘掉 `ready-for-agent` 而不挂 hold 标签的，按发布中断补回。票型标签 `wayfinder:impl` 迁移时保留。要改票面（改正文或摘提前发布的标签）的迁移只在旧入口已冻结、引擎走新队列准入（`releaseLabel()` 为 `deepagents:queue`）时进行：票级动作锁只挡 DeepAgents 执行器，旧 Sandcastle 消费者（`main.mts`、`main-swarm`、`claim-loop`、`health-monitor`）不认它，只有 drain 处于 draining 时才领不到票。旧入口未冻结时这类迁移报错并等下一轮，不改任何票面；只补身份或关联、无需改票面的恢复照常。

全部依赖写完后，每票重验当前正文和 PASS，写入绑定该正文的发布凭据，再加 ready-for-agent。实际拾取标签仍由既有释放流程依据 open blocker 与当前 SPEC 授予，旧 sandcastle 和新队列走同一顺序；授权来自 map 直挂 SPEC 的票（祖先链上没有 SPEC 节点），释放只认该 SPEC 当前获审拆票计划里（有身份标记的按身份、旧票按标题对上计划项）且带当前正文发布凭据的票，计划外的旧票、手工票和没有机器可读拆票节的 SPEC 下的直挂票都不放行；在 SPEC 节点子树里的票（如嵌套 SPEC 下的汇总、叶、纵片）仍由祖先链上每张 SPEC 的当前 PASS 授权，其中带拆票标记或标题对上计划项的同样须有当前发布凭据。发布中断后补剩余凭据和标签，已发布到旧正文的票遇到 SPEC 改版会明确拒绝，须先修订实施合同，不能静默改写已交消费者的工作。目前没有专用的修订命令，人工处置是：确认该票没有在途持有（无负责人、无执行器持有记录、无 `deepagents` 镜像），删掉票面上那行旧版 `wayfinder-published` 凭据，下一轮拆票会把它当未发布票，按新版 SPEC 重写引擎部分并补发新凭据（已关的票同样处理，补凭据后不重新挂标签）；新版计划里已删掉的拆票身份不再参与拆票与完成判定，对应旧票直接关闭。

GitHub 不提供跨评论读取与写操作的原子事务，最后一次读取与标签写入之间仍可能出现裁定变化。消费者仍须使用当前授权，不能把发布凭据当作执行授权。按时间序最新一条结构化记录生效：BLOCK 或无效 PASS 都不放行，后续驳回评论撤销 PASS。自由文本批准没有日期兼容层，存量 SPEC 也须补齐真实独审绑定：合入即部署后，只有自由文本批准的 open SPEC 停止拆票与放行，直到对其当前正文跑非作者独审，再用上面的 `--spec-ruling` 命令生成记录、由编排账号发布。

独审者只拿 SPEC 正文、被引用的决策票 resolution 与仓内源文件，看不到起草推理；按 R1–R6（引用、教义冲突、验收可执行、Destination、宽严两档与兜底、受影响票与边）逐条给结论，原件落 `/Volumes/AgentStorage/`。引擎起草的 SPEC 不再挂 `ready-for-human`。

## 授权记录

#1323 Notes 追加一条，comment 同步留痕：

> **N-1 技术类决策预授权**（用户 2026-10-18 原话：「其实很多技术的东西 完全不需要我来做 我完全信任你的判断」）：本图 T 类 grilling 票由代理起草、独立审查通过后直接裁定。依此判定的 resolution 首行注明「本条依 #1323 Notes N-1 预授权判定」。

**#1909 扩展**（用户直接授权本次流程改变）：P 类与 SPEC 同样经起草与非作者独审 PASS 由代理裁定并记账，删除普通用户审批门与 `/graph-approve`（真实资金与权限边界见 ADR 0041）；P 类 resolution 首行「本条依 #1909 代理独审裁定」。main 的合入与人工确认范围见上文「main 的合入」「人工确认只保留两类」。

`wayfinder-workflow.md` 的「不碰决策票（v1）」只约束 wayfinder_engine 本体，裁决面是独立组件；该文同步加一行指向本文。

## 调用通道

`spawn_agent` 是会话内工具，launchd 脚本调不到。裁决面与 wayfinder spec 起草保留 Claude CLI 控制通道；Sandcastle 实施/独审默认使用下述 Codex 执行通道：

```bash
ANTHROPIC_BASE_URL=http://127.0.0.1:8318 \
ANTHROPIC_AUTH_TOKEN=<运行时从 CLIProxyLocal config 读取，不落日志> \
claude -p --bare --model gpt-6.1-sol --output-format json --no-session-persistence
```

2026-10-25 用户裁定（#1617）：决策裁决面的分级、考古与首稿使用 `.sandcastle/main-model.mts` 的 `gpt-6.1-sol`；评审打回后由同模型带具体意见重做，当时保留轮次与转 P 规则；#1909 后轮次用尽转 held，不再转 P 待批。#1742 F4 将分级、考古、起草、重做与引用专修接入同一 MAIN 会话；重做与引用专修保留本轮回执记录的实际作者模型，独审取实际作者的另一家族。#1742 F2 将落地改为宿主执行获审精确编辑，不再使用模型。429 按退避重试；安全拦截的改派与异家族 FAIL-loud 规则保持不变。真实 `--bare` 冒烟见该票验收记录。

执行面 `main.mts` 与 `main-swarm.mts` 使用 Sandcastle `codex` provider，走同一模型配置。noSandbox 用 `127.0.0.1:8318`；Docker 保留隔离并用 `host.docker.internal:8318`，镜像安装 Codex CLI（Claude 仅供显式 legacy），Codex 客户端密钥只从进程/launchctl 的 `CLIPROXY_LOCAL_KEY` 经运行时 env 进入；main-swarm 在领票前做容器连通性硬检查，失败不换模型、不认领（#1617）。

## 宿主约束

Sandcastle 宿主 `NewChanlun-sandcastle-host` 开启 `SANDCASTLE_HOST_AUTO_UPDATE=1`：每次派工前把宿主 main 快进到 origin/main（`git merge --ff-only`）；工作区脏、不在 main 分支，或 HEAD 上有 origin/main 没有的提交（领先=部署候选，或分叉）时 fail-closed：不派工，也不撤销这些提交（#1979，`scripts/arch_hotzone_monitor.sh` 的 `ARCH_HOTZONE_AUTO_UPDATE=1` 同一判据）。宿主 HEAD 领先期间队列停摆，直到提交合入 origin/main 或部署 owner 把宿主改回 origin/main。执行面的任何改动仍必须经 PR 合入 origin/main，工蜂分支只从等于 origin/main 的宿主 main 切出。

## 并行度

- 裁决面：同时处理至多 3 张互不阻塞的 grilling 票，claim 先行防重复。
- 执行面：当前单实例串行；接通后改为至多 3 个并发 main.mts，按票号加锁。
- 外盘不足时，长任务的 worktree 与日志可放 Windows 主机（Tailscale SSH）。

## 流程完成判据

1. 裁决面 dry-run：对一张 T 或 P 类票产出 `draft.md` + `review.json`，不写 GitHub。
2. 裁决面 live：一张 T 类票走完分级、起草、独审、分支落文档、PR。
3. 执行面：claim-loop 派出的实施工蜂实际产生输出（上下文非 0、有 commit 或明确 blocked 结论）。
4. health-monitor 发现停摆能变 _red_ 并自愈，进度页可看。
5. 以上改动经 PR 按本文「main 的合入」规则落地。

### Codex 单票阶段交付（#1617，2026-10-25）

实施票每 run 仍是一票。作者在 workspace-write 下改源码并报告实际验证，受管宿主核完整文件集合并提交；独审读精确 commit，修正经同一宿主步骤提交。Rust 验证在封包后由宿主调用 nc-remote/CI；未验证不算验收完成。此职责分离已经用户明确批准，不扩大工蜂沙箱权限；工蜂与宿主都不合入 main，合入按上文「main 的合入」。

旧段落中 Docker/swarm 的模型配置只说明路由，不代表执行可用：namespace 和 swarm 提交责任迁移未验收，默认 namespace 探针失败时入口在 planner/认领之前 fail-loud。主控不得将此候选的单票宿主冒烟计为 swarm 或全图验收。

Codex 的受管提交提示使用 codex-implement-prompt.md / codex-review-prompt.md；旧 implement-prompt.md / review-prompt.md 保持原调用合同。swarm namespace 恢复后仍须补完并验证其提交责任迁移，本票该项尚未闭合。

## 交付与关票

#1742 将历史交付纪律的有效约束收在本节；实体报告合同仍以 `.sandcastle/CODEX-CHILD.md`「一次收齐交付材料」为准。

- **实施交付**：resolution 绑定实际落地提交；已进入 origin/main 后才按已交付关票。关票评论只写当时已经成立的结果，附主线 SHA 与对应 CI run。纯决策票沿 wayfinder 的关票口径，不能用纯裁定豁免实施交付。
- **验证与独审**：最终交付满足票面验收，评审覆盖最终产品差异；评审后新增代码必须补审，不能以“大头已评”放过尾部。纯文档/机械收据尾部能否复用旧证据，按 CODEX-CHILD 的实际产品字节与扫描差异核对。多提交交付仍须交代各提交的可构建性；纯文档豁免编译但不豁免适用检查。sweep 只派审、做覆盖对账和只读诊断，并按需撤销原生 auto-merge。#2131 切换前，获准人员依本文件第 15 行「main 的合入」核验规程通过正式门后执行 `gh pr merge <PR> --repo Newchanlun/NewChanlun --merge --match-head-commit <head>`；切换后所有合入只走 ADR 0064 R09 的唯一受控入口。自 G0（含）起，凡 [ADR 0064](../../docs/adr/0064-at18-whole-graph-acceptance-and-closeout.md) R09 覆盖的 `main` 主线集成，无论图内 PR、图外 PR、自动还是人工合入，严禁 squash 或 rebase-merge，一律使用普通 merge：落地提交恰有两父，第二父为实际获审 PR head，落地树须与第二父同树。#1394/#1488 的 squash 交付口径不适用该区间；在其原有适用范围内也不得掩盖未验证的最终产物；正式 App 审查沿用只按 R09 证成，不以尾部证明或历史运行替代本轮验收。
- **CI 门**：非作者正式审查、ci-ok 与 strict 不能降低。#2131 切换后，按本文「main 的合入」由唯一受控入口完成 R09 留证与合入。红灯如实记录缺陷与承接票，不缩测试范围、不加 ignore、不改触发分支来伪造绿灯；已交付声明须指向实际主线，不拿其他树的绿色 CI 作证。#1323 整图验收的 CI 绑定受验主线头，历史偏差另录，不改写原票合入或关票结论，见 ADR 0064 R08/R11。
- **实体与恢复**：报告存在且可读，manifest 绑定 ticket、base/head 和实体摘要；新证据仓外，旧仓内合法调用继续验证 Git blob。无实体报告就写「无报告」。关票前处置本票未交付在制品；工位仅按 ADR 0004 的容器判据清理，保留其他 owner、在途工作及恢复入口，不再执行“关票即删工位”。
- **验收声明**：对照型验收给出可定位的版本、文件或测试。缺对照时补齐或明确降级为不可按对照独立验收，并写可直接验证的条件；不能把缺口记成通过。豁免须有命题、命令及关键输出，覆盖不到的要求标未检验，不能越过票面明写的 AC。多票共用提交导致某项无法按票独验时，逐项记录该限制。
- **编号**：`#N` 只指 GitHub 对应票，内部课题用谱系号或日期标签。

`check_main_sync.sh` 仅作本地主线同步提醒，不推送、不授权合入；普通研发按已有授权由代理完成，不增加人工门。历史全文与旧例恢复见 `.chanlun/review-results/ARCHIVE-INDEX.md`「三份历史纪律」。
