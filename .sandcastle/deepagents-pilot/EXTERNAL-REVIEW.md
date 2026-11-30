# #1742：审阅已有 PR 并发布 App 状态

原业务、harvest 或人工创建 PR 后，用此入口审阅整个 PR。原 owner 继续拥有代码、分支和 PR；入口不认领票、不提交、不 push、不改 PR，也不合入 main。审查状态只覆盖三门中的 `deepagents/review`；其余两门为 `ci-ok` 和 `DevSkim`。合入按 [graph-engineering.md](../docs/graph-engineering.md)「main 的合入」分阶段执行。阶段 A 写入前盘点、排空并冻结所有 PR 改投入口（含 `pull_requests:write` 和 PR 作者）、CI／DevSkim 重跑及 PR 事件触发源、审查登记入口、Commit Status 发布主体；无法证明冻结覆盖全部入口即拒合。冻结下紧前重验三项原始 `success`、同一 (PR, head) 的最新登记轮已完结且所选正式 PASS 属于该轮、`main` 禁删及 `base.ref == "main"`，保持冻结至合入终态与写后回读明确：主线落地、恰有双父且第二父是所审 head、落地树与所审 head 同树、全分页零改投且三项仍为原始 `success`。先封存并读回整图验收所需的截止原件：同一截止点完整分页的全作者 Commit Status、GitHub 服务端时间、Check Runs、Actions runs／attempts 及对应 App 发布原件；核实实际落盘后才解冻。阶段 B 接入 GitHub 触发时不可变的 `(pr_number, base_ref, head_sha)` 归属原件后，所有合入只走 R09 的 `merge_intent`／`send_grant` 受控入口。

## 部署后审一张 PR

在已部署且 `.sandcastle` 干净的 controller checkout 根目录运行：

```sh
export PYTHONPATH=.sandcastle/approval-signing:.sandcastle/deepagents-pilot
"$VENV/bin/python" -m pilot1742.external_review review-pr \
  --pr <PR号> --private-key <仓库外PEM绝对路径>
```

发布 `deepagents/review` 用哪个 App 由 `IDENTITY_CONFIG` 文件决定（见「换用审查专用 App」），`--private-key` 必须是该 App 的私钥。本文其余命令示例同理。

入口读取固定仓库 `Newchanlun/NewChanlun` 的 PR 身份，接受以 main 为目标的同仓库 open PR，包括 draft 和非 App 作者。fork 返回 `unsupported_head_repository`。可用 `--expect-head <完整 PR head SHA>` 约束登记、发布及派审；sweep 始终传入已核验的完整 head、`--expect-base <完整 base SHA>` 和 `--require-non-draft`；App 冻结时发现任一 SHA 漂移或不能确认非 draft 时，不登记新 run、不发 pending、不派模型，也不消费续跑机会。手动审查不传该开关仍可审阅 draft，但正式 success 只对非 draft 发布。续跑须同时传 `--expect-head`、`--expect-base <完整 base SHA>` 和 `--expect-run-id <既有 run UUID>`；续发再加 `--publish-only`，仅补发绑定 run 的既有完工结论。sweep 的新派发传 `--create-only`；PR 锁内发现同 base/head/attempt 已登记即返回 5（`registration-conflict`），不续跑。下一轮按原 UUID 认领。首次汇总与未落汇总的回执收养共用严格 launch／receipt 身份绑定；手动续跑、仅补发、sweep 与沿用共用汇总校验；确认冻结目标、结论、逐位回执或沿用证据矛盾时，执行／续跑才同步 `outcome-reconcile.json`，不写 GitHub 状态。只要隔离标记尚在，即使恢复了有效汇总，sweep 与手动 `--publish-only` 都拒绝发布。旧 launch／receipt 无嵌套 `target` 时逐项核顶层绑定；有嵌套目标则同时核验。身份漂移、run 不存在或缺可补发的结论时返回 4（`needs-reconcile`），不新建 run、不发 pending、不派模型，也不消耗 sweep 按 run UUID 隔离的一次性续跑机会。sweep 子进程按该 run 与原 controller 身份原子登记绑定拒绝，调度器跳过该 run。已存在的 pending 发布日志须先核完整冻结目标、context 和 `what.state=pending`，再只读认回；不符则保留日志并隔离，零远端写入。原件相符而远端仍不可见时返回 4 并保存绑定同一 run 和发送意图的对账记录，不消费续跑机会，调度器跳过该意图并把名额留给后续 PR。续跑返回 4 时，仅在已有本轮持久对账或隔离标记时清除派发冷却；分页暂不稳定等未落标记的失败保留冷却，下一轮让后续 PR 先用名额。远端稍后可见时，运维用上述绑定参数直接重跑 `review-pr`（补发仍带 `--publish-only`）只读认回；核实请求确未生效时走 `reconcile`，该笔日志变更后旧对账记录不再阻挡。准入 API 暂时失败或 controller SHA 未变但工作区不洁，可重试，不记确定性拒绝。新发终态（含补发）须有本轮已确认的 `status-pending` 日志，且 Commit Status 完整分页按 context 归组后的最新状态与该 pending 一致；缺证或被覆盖即留对账记录，不认领、不发状态。只读认回已发终态不重跑发前门；直接双审缺原发送意图与写入响应、但稳定历史已有本轮远端终态时，隔离并返回 4，不补写发布日志或汇总收据。沿用 success 缺原发送意图且已有本轮远端终态、写入响应或远端历史不可核时，同样不补写正式回执或重发。未确认的 success 仍须证明写后顺序。新发正式 `success` 还要用绑定 App 紧前复核 `allow_auto_merge=false`、全仓完整稳定清单零挂载（含未知；空页只允许出现在无 `next` 的首页）及目标 PR 开放、非 draft、无挂载且冻结坐标一致。通过才认领补发标记：独占创建、写入 run UUID、同步文件及父目录；之后按临时文件写入、flush、fsync、原子替换、父目录 fsync 的顺序持久化发送意图；同步失败不发请求。读回回执按同样顺序落盘；准入失败零 success，仍有效的 PASS 可按同 attempt 补发，不消费标记。写后读取全分页 Commit Status：先核全部 context 的状态 ID，任何重复即作废整遍、留待对账；多页读取须连续两遍完整有序记录一致，有界重读仍不一致则不确认发布；同一 context 按 ASCII 不区分大小写归组，按创建秒和数值 ID 排序；刚写的 success 必须是最新一条，且直接前驱必须是本轮已确认的 pending。夹在两者间的任何同名状态都会连同刚写的 ID 落对账记录；写后顺序或准入不符，不确认正式 PASS，也不重发。本机执行器与手动、sweep、沿用、补发共用同仓同 head 的状态写锁；远端写入者不受此锁约束。GitHub 读和写不是一个事务：运维须将仓库 auto-merge 设置、全仓原生挂载和目标 PR 就绪状态的变更入口与发布隔离（含 UI、API、自动化和 PR 作者）；维护这些入口前先暂停全部审查发布（含手动、sweep、沿用、补发），排空已发或结果未知的请求，复核关闭设置及全仓零挂载后才恢复。不能证明互斥或发现写后失配，暂停合入并对账；本入口不自动修改仓库设置。

登记锁内重读冻结坐标（含 base、head 和 merge-base），漂移即不登记。通过后先持久更新独立的 `registration-waterlines/r<仓库ID>-p<PR号>.json`（最高预留序号、最新 run、已提交数量及有序提交前缀摘要），再在宿主状态根 `registration/p<PR号>.json` 的 `reservations` 追加绑定完整冻结目标的 `reserved`，再原子写 `target.json` 且同步文件和 run 目录；即使重用已存在的 run 目录，也先同步它的父目录 `runs`，最后在同一 PR 锁内向 `commits` 追加 `committed`，绑定序号、run、仓库、PR、base、head、patch 及原件字节摘要。每次先同步独立水位再同步账本。预留时独立水位另存该笔完整预留及前一账本摘要（首次明确无前账）；若恰在水位已写、账本未写时中断，仅在旧账、已提交原件及新预留均吻合且无本轮原件时，下一次登记在 PR 锁内先补账。补的是原空号，不生成 `target.json`、不降低水位，后续登记用下一序号。只有账本和目录均已同步，才清除独立水位的重放凭据；清除后丢账仍须对账。其他不符即对账。旧水位缺提交前缀时仅兼容预留、提交与原件无空号的完整历史，读取不迁移。序号从 1 起跨 base、head 和 attempt 递增，预留后即使 run 目录未建也不回收；墙钟只作记录。只有未提交且未留下登记、审查或发布痕迹的预留才算合法空号。已提交但原件缺失、损坏或摘要不符，或缺合法原件但留有痕迹，均转 `needs-reconcile`，不派审、续发或沿用旧 PASS；除上述可证明的预留中断外，即使没有 run 目录，独立锚点已初始化而账本缺失、空或低于锚点时也须对账；完整账本或已提交原件丢失须从可信备份恢复。若 target 已落盘但尚未提交，按下述显式登记对账恢复。仅当本地没有状态发布或未决对账、且按完整 head SHA 查得稳定的全分页历史确认该完整 run ID 无任何状态（含 pending），sweep 才可跳过旧 base 的 STALE 并派新轮；有记录或历史不可核则转对账。审阅范围为 `merge_base..head` 的完整修改；本地对象缺失时返回 `needs_source_sync`，由原 owner 按既有同步授权补齐，入口与 reviewer 都不 fetch。

两位 reviewer 固定请求 `external_review.MODELS` 中的两个模型（常规为 `gpt-6.1-sol`、`claude-opus-5-5`；当前是下节的临时组合 `kimi-k3.1-pro`、`claude-opus-5-5`），各自独立 checkout、进程和新 session，不要求作者自报模型。模型字段记录 launcher 所选路由；实际上游模型身份仍须由独立路由证据确认。

## 指定 Docker context

需要在 Colima 验收和审阅、但全局默认是 OrbStack 时，在启动 controller 的环境中设置 `DOCKER_CONTEXT=colima`，不修改全局默认。该值沿部署准入、监督、容器/卷检查与回收、VM trim 传递；不存在或不可用的显式 context 按原失败路径处理，不重试默认 daemon。未设置时仍由 Docker 使用原默认 context。launchd 托管时，在实际加载的 `com.newchanlun.deepagents-executor.plist` 的 `EnvironmentVariables` 中设置该值；部署验收命令也须显式使用同一 context。

这是宿主进程的定位变量，不进入审阅容器。`DOCKER_HOST`、`DOCKER_CONFIG`、TLS 覆盖和任意 secret env 仍不转发。审查模型由 `MODELS → launch.json.model → codexWorker({model})` 决定，不依赖转发 `SANDCASTLE_MAIN_MODEL`；正式审阅准入不调用主控模型探针。

同一部署的派发、恢复与回收须使用同一 context；旧 run 没有持久化 context 绑定，不能换 daemon 后接管。部署新代码后，部署 owner 必须按新 controller head 重新绑定 Docker 准入，不能沿用旧 controller head 的验收。隔离 fake 测试不代替这一步。

## Codex 额度耗尽时的临时组合

触发条件：CLIProxy 的 Codex/OpenAI 上游没有可用额度，`gpt-6.1-sol` 请求全部失败（2026-11-07 实测 401，唯一账号额度为 0，reset_at=2026-11-11T01:00Z），此时任何新审都无法得到两份 PASS。

临时组合是 `MODELS = ("kimi-k3.1-pro", "claude-opus-5-5")`、`POLICY = "external-pr-v1-kimi"`。两位仍属不同家族（moonshot 与 anthropic），仍要两份 PASS 才发 success。`kimi-k3.1-pro` 经同一个 CLIProxyLocal 走 OAuth 直连，CLIProxy 在国内 `kimi@api.kimi.com` 与国际 `kimi-ai@api.kimi.ai` 两个上游间切换，预检两者都认。

POLICY 与模型都进了 `REVIEW_CONTRACT`，换组合后旧组合的 PASS 不能沿用，旧组合的 STALE 也不能 `migrate-stale`，都须在新组合下重审。旧 run 里已退役 reviewer 留下的派发与 BLOCK 证据仍计入完结与否决判断：控制器按 run 目录里实有的 worker 读，不只读当前 `MODELS`。

kimi 不带 `--output-schema`（#1968）。带 schema 时它把开场白（「我先读 diff」）当成终答，零工具调用就结束回合；PR #1966 上实测带 schema 3/3 零调用，不带 schema、提示词要求只输出 JSON 时 3/3 执行 9–17 条只读命令并给出可解析的结论。名单统一在 `../codex-child.ts` 的 `PROMPT_JSON_MODELS`（`external-review-worker.mts` 保留再导出），表内模型的提示词末尾追加 `PROMPT_JSON_INSTRUCTION`，回执的 `output_contract` 记 `prompt` 或 `schema`。opus 照旧带 schema。最终消息若整段恰好是一个 ```json（或无语言标注）围栏，先剥掉围栏再解析，TS（`unwrapJsonFence`）与 Python（`unwrap_json_fence`）同一规则；围栏外有其他文字、有多个围栏或 text 不是字符串，仍记 FAILED（fail closed）。

部署：Sandcastle 主模型另行切换，设 `SANDCASTLE_MAIN_MODEL=kimi-k3.1-pro`。审查员派发不依赖主模型取值，`.sandcastle/codex-child.ts` 的 `EXTERNAL_REVIEW_MODELS` 总在 `ALLOWED_MODELS` 里。部署后照常先跑 `review_preflight.py`，它探测的就是当前两位。

到期条件：Codex 上游恢复（`gpt-6.1-sol` 预检的 `route` 与 `roundtrip` 都通过）后换回常规组合。改这三处，保持一致（测试核对）：

- `pilot1742/external_review.py`：`MODELS = ("gpt-6.1-sol", "claude-opus-5-5")`、`POLICY = "external-pr-v1"`；
- `review_preflight.py`：`MODELS` 同上；
- `../codex-child.ts`：`EXTERNAL_REVIEW_MODELS = ["gpt-6.1-sol", "claude-opus-5-5"]`。

同时改回测试里写死的临时组合（`tests/test_external_review.py` 的 `test_fallback_pair_*`、`tests/test_review_preflight.py` 的 `KIMI`/`OFFICIAL`、`../codex-child.test.ts` 的审查员用例）。换回同样会改变合同：本组合下的 PASS 不沿用，本组合的 STALE 不迁移。

## 启用前完成部署验收

此入口要求当前部署代码 head 已有正式 accepted Docker 记录。代码、镜像或合同改变后旧记录不再适用；不借用旧受控验收行，也不回退宿主执行。

部署 owner 须完成当前 head 的真实验收：

- 两个模型真实运行，并取得不同 session 的完整日志和 `turn.completed`。
- 实际容器镜像 Id、挂载、env 符合合同；源码和 Git 写入拒绝，非秘密宿主 canary 读取和宿主状态目录写入拒绝。
- 一个非执行器拥有的 PR 走通双 PASS、同 head 的 App success 和读回。
- 在隔离临时分支验证普通用户同名 success 不能满足 App 来源绑定，App 正控及新 head 负控成立。

main 的 D5 检查启用由主控另行执行，保留已有保护。阶段 A 的必需检查 `deepagents/review` 只绑定专用审查 App `5664795`，并保留 strict、enforce_admins；本 CLI 不修改 branch protection。首版仅接 main 目标，临时目标分支的来源测试需要主控独立受控测试工具。

## 换用审查专用 App

缺省时入口用执行器同一个 App（`newchanlun-deepagents-1742`，app_id `5486877`，installation `179444545`）发布 `deepagents/review`，这是历史兼容发布身份，不满足阶段 A 必需检查的来源绑定。审查专用 App `newchanlun-review-gate` 只给审查入口用，安装权限恰为 `TOKEN_PERMISSIONS`：metadata/read、contents/read、pull_requests/read、statuses/write。

发布身份只有一个来源：固定文件 `external_review.IDENTITY_CONFIG`，即 `/Volumes/AgentStorage/issue1742-deepagents-pilot-20261027/external-review/app-identity.json`。没有命令行开关可以覆盖或漏传。凡是走 `review-pr` 的路径都读这个文件：手动 `review-pr`、`migrate-stale`，以及 `review_sweep` 派出的审查（它的 `run-review` 子进程在同一进程里调用 `external_review.main(["review-pr", ...])`）。`executor serve --review-sweep`（#2000）走的也是这一条。文件不存在时用执行器 App，行为与之前完全相同。文件存在但读不了（含悬空符号链接）、字段不合格或在 Git 检出内，入口一律以退出码 2 拒绝，不回退到执行器 App。执行器、Studio、`github_app` 核验 CLI 和 `deepagents-remote-facts.py` 不读这个文件，仍用执行器 App。

文件不含秘密，字段恰为以下四个，多一个或少一个都拒绝：

```json
{
  "app_id": 5664795,
  "installation_id": 179776757,
  "app_slug": "newchanlun-review-gate",
  "installation_permissions": {"metadata": "read", "contents": "read", "pull_requests": "read", "statuses": "write"}
}
```

核验时 GitHub 读回的安装权限必须与 `installation_permissions` 逐项相等，宽了、窄了、同名升级都拒绝，不发任何状态。仓库固定为 `Newchanlun/NewChanlun`（id `1150335160`），文件改不了。私钥规则不变（仓库外、属主为当前用户、权限 600 或 400）。身份文件只决定用哪个 App 签名，私钥仍由各入口的 `--private-key` 给出，两者必须属于同一个 App：身份文件指向审查 App 时，所有审查入口都要给审查 App 私钥，否则 GitHub 拒绝 JWT，入口退出码 2，不发状态。

HOST 切换步骤：

1. 审查 App 已建好：app_id `5664795`，installation `179776757`，安装方式为 selected，只含本仓库，安装权限恰为上面四项。私钥是 `~/.config/newchanlun-review-gate/` 下的 600 文件。同目录的 `app.json` 是建 App 时的记录，字段格式不同，不能当身份文件用。
2. 先让在途 run 收尾：`status` 里没有 pending 的状态写，也没有在跑的 reviewer（手动的和 sweep 派的都算）。原因是读回认领核发布者 bot，并核远端明确提供的 `app_id`／`app.id`；任一冲突均转对账，切换后旧 App 发过的状态不再算本入口发的；在途写要么先完成，要么在切换后用 `reconcile` 按事实登记。切换期间先停掉 `review_sweep` 循环（或 `executor serve --review-sweep`），免得它在文件和私钥换好之前派出审查。
3. 把所有审查入口的 `--private-key` 换成审查 App 私钥：手动 `review-pr`、`migrate-stale`，以及 `review_sweep --private-key`（它只把这个路径原样转给审查子进程）。`executor serve --review-sweep` 用单独的 `--review-private-key`（不复用执行器的 `--private-key`）；身份文件存在而没给它时 serve 以退出码 2 失败关闭。serve 的 sweep 与独立 `review_sweep` 循环不要同时跑（共用 `sweep/*.launched` 标记）。
4. 把上面的 JSON 写到 `IDENTITY_CONFIG` 路径。从这一刻起，所有审查入口都用审查 App。
5. 选一张非执行器拥有的 PR 审一次：

   ```sh
   "$VENV/bin/python" -m pilot1742.external_review review-pr \
     --pr <PR号> --private-key <审查App私钥绝对路径>
   ```

   入口先核验身份再做任何事：app_id、slug、installation、仓库范围或权限集任一不符即退出码 2，不发状态。成功后在该 head 上读回 `deepagents/review`，`creator.login` 应为 `newchanlun-review-gate[bot]`。然后重启 `review_sweep` 循环，确认它派出的下一次审查发出的状态也是这个 bot。
6. HOST 部署完成、并用新 App 发出至少一个真实状态之后，再由主控把 main 必需检查 `deepagents/review` 的来源 App 改为 `5664795`。切换期间暂停合入，直到专用 App 发布和必需检查来源均已验实。改的时候保留 strict 与 enforce_admins。改完后执行器 App 写的 `deepagents/review`（包括 `publish_candidate` 写的）不再满足必需检查，这正是切换的目的。改 branch protection 不由本 CLI 做。

旧 PASS 保留作历史。切换 App 后，若已收到待认回的 success 响应且发布者不匹配，按 run／状态 ID／原发布者同步 `pending-publication-reconcile.json`；sweep 不再重复续发该轮。切换 App 后不得跨 App 沿用：原发布收据的 App ID 和 bot 必须与当前 App 相同，并按原 head 和精确状态 ID 核对远端 `creator`（远端还给出 App ID 时也须一致）。缺任一身份或读回证据即重新双审。

回退：保留 `main` 必需检查 `deepagents/review` 对专用审查 App `5664795` 的绑定及原分支保护；无法发布正式审查就暂停合入，修复专用 App 发布并验证后再恢复。不得将必需检查来源改回执行器 App `5486877`，也不得取消来源绑定。

## 看结果与恢复

先写 `pending`，两份 PASS 写 `success`，完整审阅 BLOCK 写 `failure`，启动、监督、解析或隔离失败写 `error`。审查员的 `events.jsonl` 里没有一条成功完成（`status=completed`、`exit_code=0`）、且读取了冻结候选补丁的 `command_execution` 时，它的 PASS 和 BLOCK 都不采信，记 FAILED，整轮写 `error`，reason 写明未读取冻结候选补丁（#1968，适用于所有模型）。「读取了候选补丁」由 `pilot1742/patch_read.py` 判定：把 Codex 记录的 `/bin/bash -lc '<脚本>'` 按 bash 语法静态切开（不执行），引号、注释、heredoc 正文和 `$(...)` 按 shell 含义处理，`NAME=<值>` 赋值按执行顺序代回之后的 `$NAME`（同名取最后一次，单引号里、子 shell 和多段管道里的赋值不算，`H=x git diff $H` 的前缀赋值不影响本命令）。须有一个简单命令同时满足三条。一，命令本身就是 git：去掉 `do`/`then`/`else`/`{`/`time` 和 `NAME=val` 前缀后第一个词是 `git`，之后只有全局选项 `-C <dir>`、`-c <k=v>`（只认不改输出的 `core.quotePath`、`core.hooksPath`、`core.excludesFile`）、`--no-pager`/`-P`、`--git-dir`、`--work-tree`，紧跟子命令 `diff` 或 `show`；`echo`/`printf`/`rg` 的参数、注释、heredoc 正文里的 git diff 字样，以及 `git diff-tree`、`bash -c "git diff …"` 都不算。二，按 git 2.50 的实际输出规则会输出补丁：`diff` 的一侧是冻结 head（7 位以上前缀，或 `HEAD`，审阅 checkout 已证实停在 head 且干净）、另一侧是 merge-base、base 或 head 的祖先写法，只给一个提交时另一侧是工作区（所以 `git diff <merge-base>` 算，`git diff <head>`、`<head>..<head>` 不算），`--` 之前不能有认不出的提交或求不出值的参数；`show` 的位置参数全是 head 的提交、`<merge-base>..<head>` 这类以 head 结尾的范围，或全是 `<head>:<path>` 文件内容（混进别的提交或 blob 不算）；`--stat`、`--numstat`、`--shortstat`、`--dirstat`、`--summary`、`--raw` 去掉默认补丁（后跟 `-p` 恢复），`-s`/`--no-patch` 清空之前的格式，`--name-only`、`--name-status`、`--check`、`--output=` 和 diff 的 `--quiet`、`--exit-code` 不出补丁，show 的 `-q` 等同统计类；`--oneline` 和命名格式（`--pretty=fuller` 等）不影响 show 输出补丁；`--format=<格式串>`、`--pretty=format:…`/`tformat:…` 和 `--line-prefix` 会让 git 印出审查员自己写的文字，不算（#1969 正式审查 01a6038a kimi BLOCK：`git show --format='+<改动行>' <head> -- <未改路径>`）。别的 `-c`（`diff.external`、`diff.<驱动>.textconv`、`core.pager`、`format.pretty` 等）都能换掉 git 的输出，不算，所以 `-c diff.external=… diff --no-ext-diff --ext-diff` 这种后项覆盖前项的写法也不算（同一轮 kimi BLOCK）。三，输出进了日志：本命令的 stdout 没有重定向到 `/dev/null`、关闭或写进文件。四，整条命令只有这一条 git 和不输出、不改写输出的段，因为 `aggregated_output` 是整条命令的输出，别的段印出的改动行与 git 印出的分不开（#1969 正式审查 kimi BLOCK：`git diff <mb> <head> -- nope; printf '%s\n' '+<改动行>'`，git 没输出，证据来自 printf）。git 之前只能有 `NAME=val`、`export NAME[=val]`、`cd /review`（审阅 checkout 的只读挂载点，本就是 cwd），用 `&&`、`;` 或换行接上；git 之后只能是经管道串联的纯过滤器，管道就是脚本结尾：`nl`（`-ba`、`-bt`、`-w N`、`-n ln|rn|rz`）、`sed -n '<N>[,<M>|$]p[;…]'`、`head`/`tail`（`-n`/`-c` 非零计数）、`cat`（只带选项，无文件）、`grep`（`-nivEFwxah`，不认 `-c` 计数和 `-o` 只印匹配片段，两者输出的都不是 git 的整行（同一轮 kimi BLOCK：`| grep -c .` 印出 `0`）；`-A/-B/-C/-m N`、`-e <模式>` 或一个模式，无文件、无 `-q`、无 `--label`）；过滤器只能重定向 stderr，不能从文件或 here-string 读入。唯一的复合形式（#2022，PR #2018 run 45a4c22b opus 的 `git diff <mb> <head>; git show --no-patch --format='%H%n%an%n%B' <head>` 因此被误判未读、两份 PASS 整轮记 `error`）：前一段是整个 PR 的 diff，即下文所说「左 merge-base、右 head」的形状，不带 pathspec，不接管道，没有任何重定向（连 `2>/dev/null` 也不行），全局选项只许上面白名单里的 `-c`（不许 `-C`、`--git-dir`、`--work-tree`、`--no-pager` 等），选项只许 `_PLAIN_DIFF`：`--no-ext-diff`、`--no-textconv`、`--no-color`、`--color=never`、`-U<n>`、`--unified=<n>`、`-p`、`-u`、`--patch`；之后用 `;`、`&&` 或换行接一条或几条后一段，每条都须是严格白名单：`git show` 或 `git log`，不带全局选项、重定向和管道，选项只有 `-s`/`--no-patch`（至少一个）和恰好一个 `--format=<格式串>` 或 `--pretty=[t]format:<格式串>`，格式串只由 `%H %h %T %t %P %p %s %b %B %n %%`、`%a`/`%c` 加 `n e d I i` 这些占位符和空格、冒号等分隔符拼成，位置参数只能是 head、merge-base、base 本身；别的选项（`--binary` 隐含 `--patch`，`--show-linear-break=<文字>` 印审查员写的字，以及 `-p`、`--stat`、`--name-only`、`-1`、`-c` 覆盖、祖先、范围、blob）一律整条不认（#2022 首轮 opus BLOCK：后一段按黑名单放行时未知选项默认通过）。这时证据只在输出开头那段合 git diff 格式的行里找（从第一行 `diff --git` 起按文件头、扩展头、`@@` 行数走完的 hunk 往下读，碰到第一行不合格式就停）。PR 非空，前一段成功时真实补丁必定排在最前；前一段带 pathspec、重定向或全局选项时它可能什么都不印或悄悄失败，开头就成了后一段 `%B` 印出的提交说明（#2022 首轮与第二轮 kimi BLOCK：`git diff <mb> <head> -- nope; git show --no-patch --format=%B <head>`，`git --git-dir=/nonexistent diff <mb> <head> 2>/dev/null; git show -s --format=%B <head>`），所以这些都不认。出现别的命令（`echo`、`printf`、`cat <文件>`、`tee`、`python3`、`wc`、`less`、另一条 git、`for` 循环、`if`、末尾 `true` 等）、命令替换 `$(…)`、`$'…'` 与 `$"…"`（前者解码 `\n` 等转义，后者按语言环境翻译；全部 9999 条真实命令里只有 5 条这样写，没有一条是合格读取，其中一条是 opus 演示绕过本身）、含换行或其他行终止符（`\r`、U+2028、U+2029、U+0085、`\v`、`\f`、`\x1c`–`\x1e`）的参数（git 与过滤器的报错会原样带出参数；#1969 正式审查 01a6038a opus BLOCK：`git show <head>:$'x\n+<改动行>\n' | cat`，以及单引号里直接放 U+2028），或设了 `GIT_*`（`GIT_PAGER` 除外）、`PATH`、`IFS`、`CDPATH`、`HOME`、`XDG_CONFIG_HOME`，整条命令不算；`git` 须写成 `git` 或 `/usr/bin/git`。命令文本只说明脚本打算输出补丁，所以还要看这条事件实际记录的输出（Codex `aggregated_output`；约 1 MiB 处截断、保留前部，按留下的部分判定；字段缺失按空输出）：其中须有一行是冻结补丁的真实内容。controller 自己用 `git diff --no-ext-diff --no-textconv -U0 <merge_base> <head>` 取补丁（不执行审查员的命令），取改动行（`+`/`-` 之后）里至少 12 个字符的作证据，没有这样的行就取全部非空改动行，纯二进制或改名补丁取 `diff --git` 头；输出只按 `\n`（及 `\r\n`）切行，不用 `str.splitlines`，含上述其他行终止符的行不当证据（补丁里这样的改动行也不取作证据；仓库里确有含 U+2028 的文件，所以只排除这些行，不整条拒绝）；输出行去掉首尾空白、`nl -ba`/`cat -n`/`grep -n` 的行号前缀和 diff 的 `+`/`-` 标记后与之比对，所以 `git show <head>:<path> | nl -ba | sed -n …` 读到改过的文件也算。证据按文件存，出处须与命令读的对象一致（#1969 正式审查 bb8aa92e opus BLOCK：不分文件时，`git show HEAD:<本 PR 没改的模块>` 里的 `from __future__ import annotations` 与本 PR 某个新文件的首行相同，就被当成读到了补丁；该 PR 的 820 行证据在 `pilot1742/` 16 个没改的 .py 里命中了 14 个）。`<head>:<path>` 的 path 须是本 PR 改动的文件（`./` 开头按 `/review` 根解析，带 `-C` 时不认），证据只取这些文件在 head 上加进来的行（只删了行的文件，读 head 上的内容不算）；diff 恰好是「左 merge-base、右 head」（`<mb> <head>`、`<mb>..<head>`、`<mb>...<head>`、`<base>...<head>`，区间两侧都写出，或 `<mb>` 对工作区）时，输出全出自冻结补丁，任一文件的证据都算；反向（`<head> <mb>`）、`HEAD...`、`@...`、`...<mb>` 不算整份补丁（#2022 第三轮 opus BLOCK），按下面的其余 diff 处理；其余的 diff（`<head>~1 <head>`、`<base> <head>` 等）和 show 提交、范围，输出里可能有本 PR 没改的文件，只认跟在冻结补丁某个文件的 `diff --git` 头（与 controller 侧逐字相同）之后、属于该文件的证据。只有 `diff --git`、`@@` 头不够：textconv 保留这两种头而把内容换掉（git 2.50 实测 `-c diff.t.textconv='echo X'` 输出 `+X /tmp/git-blob-…`）。这样，`if false; then git diff …; fi`、`exec >/dev/null` 或 `export GIT_EXTERNAL_DIFF=true` 之后的 git、写进文件后只 `echo`/`wc` 文件名、外部 diff、textconv、`-- <未改路径>` 的空输出、`git show <head>:<未改文件或不存在的路径>`、输出没进日志，都不算读取（#1969 正式审查 kimi BLOCK 四条与 #1971）。提示词（`external_review.PROMPT`）要求审查员先单独执行一条 `git diff --no-ext-diff --no-textconv <merge_base> <head>`：命令里不接 `&&`、`;`、`|`，前后不串 `cat`、`printf`、`echo`、`--stat`、`--check` 等，别的信息另起命令；这样写出的命令满足上述规则，`git show <head>:<path>` 也满足。要求单独执行是因为 kimi 常把 diff 串在别的命令里（`cat SKILL.md && printf '--- DIFF ---' && git diff …`、`… && git diff --check`、`git diff --stat && …`），规则不认，整轮记 `error`，11-09 至 11-10 白丢十几轮；放宽规则的 #2047、#2037 每次都开出新的绕过口子，已暂停，所以只改提示词、判定规则不变。真实运行核对（2026-11-08，全部 235 位有回执的审查员目录：130 PASS、86 BLOCK、19 无结论）：上一版规则下有合格读取的 129 PASS、85 BLOCK，本规则下 120 PASS、82 BLOCK 仍有；合格命令从 3150 条降到 2023 条。清零的 13 位（opus 5 PASS、2 BLOCK、1 无结论，kimi 4 PASS、1 BLOCK，在 #1902、#1908、#1936、#1945、#1954、#1960、#1966、#1974）都只在混了 `printf`/`echo` 标题、`git log`、`python3`、第二条 git 的命令里读过补丁，加 `cut`/`sort`/`uniq` 一个也救不回来，当时裁定白名单不扩、这种写法记 FAILED（该裁定已由 #2022 部分取代：整个 PR 的 diff 之后接严格白名单里的 `git show`/`git log` 现在算读取，规则见上；`printf`/`echo`/`python3`/别的 git 读取仍然不算）；不认 `cd /review` 会清零 116 位（全部 opus），所以认它。#1969 正式审查（01a6038a）之后的收紧（`$'…'`/`$"…"`、行终止符、格式串与 `--line-prefix`、`-c` 白名单、grep `-c`/`-o`）重放全部 245 位有回执的审查员目录（2026-11-08）：合格命令前后都是 2067 条，没有审查员被清零。按文件存证据之后重放全部 270 位有回执的审查员目录（2026-11-08，比上一版只收紧、没有新放行的命令）：合格命令从 2311 条降到 2161 条，少掉的 150 条里 136 条是 `git show <head>:<本 PR 没改的文件>`，14 条读的是改动文件、但截出的那段里没有该文件加进来的行；有合格读取的审查员从 245 位降到 244 位，清零的一位（#1954 opus）全程只 `git show` 过一个本 PR 没改的文档，正是这道门要拦的情形。放开上面的复合形式之后（#2022，2026-11-09）重放全部 300 个 run 目录、19740 条成功命令：与 main 相比新认 4 条、新拒 0 条，新认的全是 `cd /review && git diff --no-ext-diff --no-textconv <mb> <head>; git show --no-patch|-s --format='%H%n%an%n%B' <head>`（#1960、#1966 a2、#1976、#2018 的 opus），有合格读取的审查员多出 3 位。

防护边界（威胁模型）：这道门防的是审查员没读补丁就给结论，包括零工具、只读无关文件、空输出、输出被丢掉或吞掉、同一条命令里别的段拼出伪造改动行这类无意或低成本的情形。它不是沙箱，不对抗刻意构造 shell 去骗过静态词法分析的审查员，例如 `GIT_PAGER` 在开了 PTY 时换掉输出；完整防御要在执行层隔离（审查容器只读 home、专用的补丁读取工具），记在 #1971。后续审查按这个边界判断：审查员顺手写出的命令就会碰到的漏洞是阻断；只有存心伪造才写得出的写法记进 #1971，不阻断本门禁的改动。这道门对看不懂的写法一律判未读取，不猜。这样的 run 不是 PASS，不会成为沿用来源；它若声称 BLOCK，仍按上面的沿用规则算作 BLOCK 证据、使同补丁不沿用，代价只是多审一次。全新派发时两位 reviewer 并发，各用自己的 worker 目录和 checkout，全部结束后汇总，任一 FAILED 即整轮 FAILED。恢复（任一 worker 已留下状态）时按原顺序串行：第一位 FAILED 后不再派发新的 reviewer，但已派发的照样收养到终态；待对账立即上抛。汇总时，只要还有已派发 reviewer 没有回执，就不写汇总 outcome（上抛待对账）；STALE 可能在 reviewer 仍在运行时写出，所以沿用判断不以 outcome 存在为完结。所有终态发布（新审汇总、中断续发、STALE 恢复）都过同一道门：PR 锁内确认同 head 没有更晚登记的 attempt；沿用结果续发前重新做部署准入并在锁内重读历史、确认来源未变，失效就记 STALE（原 outcome 另存历史）而不发 success；终态已发出或已发布（发布记录为 pending 或 done）的只对账：先读回远端，读到即认领，pending 读不到上抛待对账、不重发；若该 head 的状态已归更新的 run，对账会把本 run 记为 STALE（publication 保留），不重发。主控用 `reconcile` 核实为未生效（reconciled_not_applied）的，等同未发布，恢复时照常过上面的门。派发模型前也先查同 head 是否已有更晚登记的 attempt，有就记 STALE、不发 pending、不派模型。STALE 与否按出处判定：controller 身份不符或 PR 内容与冻结目标不符才是漂移；向 GitHub/App 读取 PR 时的任何失败（认证、token 刷新、安装、传输）都不判 STALE，上抛待对账。已记为 STALE 的 run（包括旧版本误记的），用同一 attempt 重跑即受管恢复，是否补发不看原因文案，只看重验：PR 与冻结目标一致、controller 未变、未被取代、全部回执重验且与原记录一致，才补发，不重跑模型，原 STALE 另存为历史。controller 身份始终是正在执行的代码所在仓库的 HEAD 且 .sandcastle 干净，不可由参数替换。新部署要补发旧 controller 下的 STALE，用显式的 `migrate-stale` 子命令：发布者（当前 controller）须干净并通过部署准入，outcome 的 `migrated` 同时记录原审查 controller 与当前发布者及其准入，不冒充旧 controller；迁移只用于审查合同未变的 run：policy 须与当前一致，target 记了合同的须与当前合同相同，没记的（旧 controller 登记）以各模型实际派发的提示词核对，任一不符就拒绝迁移、须新审。迁移出的结论不作为沿用来源。迁移在发布时中途失败（如 GitHub 401）可再次迁移，从原 STALE 记录重来；迁移被同 head 更晚的 attempt 取代时，磁盘结论回到 STALE。并发进行中控制器被中断（如 Ctrl-C）时，线程不再等回执，立即退出；已派发的 reviewer 之后按 launch 收养恢复，与串行时一致。PR base、head、目标或 controller 代码发生变化时记为 `STALE`，保留已完成的 reviews，旧 run 不把状态写到新 SHA。

新 head 可以沿用旧 PASS，不调用模型。条件：同 PR 某个旧 head 的正式双审为 PASS，且由当前同一 App 已发布 success；须有完整已提交登记，原目录的 `target.json`、`outcome.json`、两份模型回执、发送日志及成功响应须绑定同一 run 和完整冻结目标；在该目录下重验两份独立 PASS 回执，并在原 head 上核精确状态 ID、固化该状态的 `updated_at`；发送沿用 success 前在锁内读取同一 App 的 GitHub REST `Date`；缺可信时间或服务端尚未跨过该秒时保持 PASS 待补发，回读只确认创建秒严格晚于该原更新秒的状态。不按汇总指定的路径读取回执；缺证或混装则重新双审。`patch_id`、`policy_version`、`review_contract`、`controller_code_head` 都相同；并且沿用前通过与正式派发同一组的部署准入（`external-review-worker.mts --admission-only`：controller 已提交且 head 相符、当前镜像和隔离合同有 accepted 记录），且原 run 两份回执的 `image_id` 和 `isolation_contract` 都与本次准入一致。并发合同：同一 PR 的登记（预留、写 target.json、提交）与沿用发布用同一把跨进程 PR 锁串行化；部署准入在锁外先做，锁内重读历史、确认来源仍是同一个 run；原审登记序号须严格小于锁内最高预留序号，与写后复验用同一判据。不合资格不得退回更早的来源。将最高预留序号、提交前缀与账本摘要及各登记轮的完结与回执摘要原子写入 `outcome.json.registration_evidence`，同步文件和父目录后才发布 success；发送意图绑定该枚举摘要，恢复时逐轮重读同补丁竞争轮的 `target.json`、`outcome.json` 与已派发回执并核对摘要；认回已发送结果前，还按首次装配同一口径核原审的持久成功响应、发送日志、可信 App 及原 head 上的精确状态 ID 和更新秒；原审后、当前轮前的每个同补丁沿用轮也复验完整的正式状态历史，同 App、context、完整 run ID 的 failure/error 否决确认。缺失或不符时保留原汇总，不确认发布；因此发布时所依据的历史在读后不可能再出现同 PR 的新登记；历史变了就退回双审（补做总准入）。这时新 run 在新 head 上先写 pending 再写 success，描述带 `reuse=<原 run_id> p=<patch_id 前 12 位>`，`outcome.json` 的 `reused_from` 留原 run 的 SHA、patch_id、双审结论、原发布记录和本次准入。以下情况照常双审：当前 head 上已经有过别的 run（对同一 head 再发 attempt 就是要求重新独审）；补丁不同；原结论是 BLOCK、FAILED 或 STALE；本 run 已有任何 worker 状态（双审已经开始，只能恢复双审）；同一补丁的任何其他 run 尚未完结——完结指顶层 outcome 存在，并且所有已派发（有 launch.json）的 reviewer 都有可读回执；outcome 存在本身不算完结，它可能写于另一位 reviewer 仍在运行时（包括在途的显式重审、STALE）；同补丁的较早 STALE 若有 worker 目录、进程或逐位汇总留痕，即使 launch 和 receipt 同时丢失，也不能当作未派发；只有可验证全部所需原件、本地无终态痕迹，且按旧 head 与完整 run ID 查得稳定、完整的远端历史无该轮终态，才不阻断沿用；作为沿用来源的 PASS run 也必须已完结；来源只取同补丁最晚登记的那次真实双 PASS，在它之后登记的同补丁 run 只要有一个不是 PASS（例如以 FAILED 或 STALE 收场的显式重审），旧 PASS 就被视为已被取代，不得在追平后复活（由该来源沿用出来的 PASS 不算推翻）；同一补丁的任何 run 里任一 reviewer 留下过 BLOCK 证据——不看整轮结论，逐个读 outcome 的逐位结论、各 worker 的 receipt 结果，以及 events 里的最终消息（receipt 未能消费结果或汇总前中断时 BLOCK 只在这里；能解析成结果对象就按 status 与 summary 首行判定，说明里引用「VERDICT: BLOCK」不算，解析不了才按整段文本匹配），已派发的同补丁竞争轮（含旧 STALE）须重验 launch、退出码 0、独立 session 及匹配最终消息；独立 `session.jsonl` 须有同轮最终消息与完结事件，且裁定与 `events.jsonl` 和回执所含结果一致；缺失、截断或冲突则退回双审，不影响登记；历史 outcome 读不了（JSON 损坏、权限）时不沿用，登记与双审照常；以上判断中，补丁身份算不出的旧 run 一律按同补丁处理（没有 `patch_id` 的旧 run 先按其冻结 SHA 现场重算，`patch_id` 用 plumbing `git diff-tree`，不受本地 diff 配置影响）；policy、模型、提示词或 controller 有变；部署准入不通过，或任一回执的镜像或隔离合同摘要缺失或不符；找不到可重算补丁身份的原 run；原 run 本身就是沿用来的。

`patch_id` 是 `merge_base..head` 每个改动路径的路径、前后 mode、前后 blob 清单的 sha256，补丁逐字相同时才相等。不用 `git patch-id`，因为它忽略空白。原 base 须位于当前 base 的第一父链，且期间任何主线提交都未触碰补丁路径；仅有摘要相等不够，改后回退或对象缺失也要重审。残余风险：同一补丁放到新 base 上语义可能变（例如 main 改了被调用的函数）。重审时模型会读新 base 上的相关源码，沿用时不读。CI 会在新 head 上重跑；汇总门 `ci-ok` 是 main 的必需检查（#1742 裁定），CI 失败会拦住合入。

退出码：PASS 或离线命令成功为 0，BLOCK/FAILED/STALE 为 1，输入、身份或待认回错误为 2，明确转对账为 4。

相同 PR、base、head、policy、attempt 重跑会收养原 launch 和终态，不重复调用模型。默认 attempt 为 1。监督已失败或需要人工重试时，显式换新 attempt：

```sh
"$VENV/bin/python" -m pilot1742.external_review review-pr \
  --pr <PR号> --attempt 2 --private-key <仓库外PEM绝对路径>
```

新 run 接管同 head 状态后，旧 run 不能覆盖它。BLOCK 不会自动重试到 PASS。已记录且确认退出的监督进程缺终态时记为 FAILED。launch 后尚无进程记录且未见终态，或 PID 身份不明时保留待处理状态，不自动重派；先核对本次 launch，再决定新 attempt。

以下命令只读本机审查证据，不联网、不读凭据、不改写审查原件；其输出不代表当前远端 PR head。暂缺冻结 Git 对象、宿主原件暂时不可读或须在线核对远端状态历史时，标记 `evidence_unavailable`；补齐证据后重验。只读发现原件矛盾时报告 `needs_reconcile`；执行或 sweep 只有在持同一 run 锁重读汇总与发送日志、确证矛盾后才持久隔离。锁忙或登记账、水位、登记原件及已结束审查员原件发生暂态 I/O 故障时，下轮重试，不写永久拒绝或隔离；续跑先重验已结束回执再认领。登记账、水位或原件初读不符时，用登记写入的同一 PR 锁重读确认；已有 run 锁时不阻塞等待 PR 锁。只有在 PR 锁内仍确证不符，才返回 4 并允许持久拒绝。sweep 复验已沿用轮时，原审旧 head 的状态查询超时只标记该轮证据暂缺，其他 PR 的检查和派发照常：

```sh
"$VENV/bin/python" -m pilot1742.external_review status --pr <PR号>
```

状态写请求结果不明时只读回认领，不自动重发。终态发送日志如已存在，`state` 只接受 `pending`、`done`、`reconciled_not_applied`；直接双审、沿用、STALE 恢复与迁移共用此发送门：认回或重发前核原 `what.target`、`what.context`、`what.state` 及该状态适用的发布者、沿用摘要；缺失或不符时保留原日志并隔离对账，零远端写入。直接双审缺发送日志时，残缺响应不能用于认回：须有完整的发布者、冻结目标、run ID 和状态 ID；否则隔离，不补写 done 或正式收据。发送终态前与 success 写后，均核 pending 发送日志的完整 `what.target`、`what.context`、`what.state=pending`。沿用 PASS 尚未发 success 时，原审状态、本地证据或部署准入暂不可读（含启动器 I/O 异常、超时和无有效读数），保持原件不变，用同一 UUID 加 `--publish-only` 重试；证实失效才归档原件并转 STALE。success 已写且发送日志为 done 后，重读 pending 回执或 GitHub 安全证据遇暂态 I/O、HTTP 5xx 或 429 时，保存原状态 ID 供同一 UUID 下次只读重验；不再认领、不重发，即使一次性续跑机会已消费也可重验。回执内容不符、明确读到允许 auto-merge 或缺安全字段仍须对账。新版已发布 success 的汇总读取、sweep 判 done 与补发共用发布者绑定：`what.publisher` 必须与配置的 App ID、bot 和已有写入响应一致；响应缺失时只认经确认的原发送意图，旧两字段响应仅在原发送意图已绑定发布者时可用。主控核实远端未生效后，须先核原日志与本轮完整冻结目标、context、状态及适用发布者一致（离线时使用宿主非秘密 App 身份配置），再登记该事实；任一不符不改原日志。pending 与终态均须校验非空对账说明、有效对账时间、原发送意图的时间和进程、完整绑定的 what 与历史前缀；缺证保留原件，持久标记待对账，不重发或派审。对账后原样恢复：

```sh
"$VENV/bin/python" -m pilot1742.external_review reconcile \
  --run-id <宿主生成的UUID> --note "<已核实的远端未生效事实>"
```

`reconcile` 不发布状态，也不接受 PASS 文件。若最末预留的 `target.json` 已落盘但缺提交，用同一命令加 `--private-key <审查 App 私钥路径>`：在 PR、run 和 head 锁内核完整预留、原件、其余提交、状态所有权和原 head 的全状态页；无矛盾且从未留下本轮发布痕迹时，先持久写入绑定完整登记的零发送证明，再补记带原件摘要的提交。其他缺证（含旧预留未绑定完整目标）继续隔离，不得补猜。升级时先暂停并排空旧 controller。允许只读对账的基线旧轮必须有精确匹配的旧登记、完工汇总和 done 日志，再由正式 App 远端核同一状态 ID、目标及结论；基线没有 success 独立响应或 `what.publisher`，不补造、不据此再次发布或沿用。旧版在途或不完整轮先封存、再新开审查，不按旧意图续发。单阶段旧账的每个预留都必须有匹配的原件，下次写账时保序并固定原件摘要；旧账有缺号，先对账，不猜是空预留还是原件丢失。遇无序号旧登记，在当前部署运行 `"$VENV/bin/python" -m pilot1742.external_review seal-legacy --pr <PR号>` 预览完整 `target.json` 原件清单及摘要；核对后用同一命令加 `--expect-digest <预览的digest>` 确认。无需 App 凭据。首次封存在 PR 锁内先同步独立水位中的整组原件摘要及重放意图，再同步登记账，最后清除重放意图。中断后用同一 `--expect-digest` 重跑：持 PR 及原 run 锁核原件、水位和已有账本，仅补齐该次封存；无匹配意图的缺账仍须对账。旧轮始终不恢复执行资格。封存保留旧文件字节不变，sweep 只读检查封存目录，不落隔离标记；不按时间补序，封存轮转为只读档案，不能续跑或作为沿用来源；同补丁旧轮的未完结和 BLOCK 仍否决沿用。旧轮未封存且需要新登记时，sweep 返回 `needs-reconcile`，不派子进程。

## 查证据

固定宿主状态根为 `/Volumes/AgentStorage/issue1742-deepagents-pilot-20261027/external-review`。同补丁旧 STALE 的实时空页不证明从未发布；正常登记和显式补提交均在提交可见前同步 `before-first-pending.json`，首次写 pending 意图前即同步撤销。只有 base 漂移且尚未越过边界时，STALE 汇总才可记录 `base_moved_before_pending`。同 head 的旧轮在登记后无汇总地退出时，sweep 持 PR、run、head 锁核完整零发送标记、状态所有权（校验正式审查或执行器格式及登记冻结的原所有权原件摘要）、无本地执行痕迹与稳定远端历史无本轮状态后，先封存为 STALE，再为新 base 派双审；锁忙或证据不符须对账。旧 base STALE 如无该零发送证据，只有完整绑定冻结目标、`deepagents/review` 和 `pending` 的未生效对账记录才可免做同期历史封存；其他情况须核同期封存或对账。缺原 pending 意图且远端已有本轮状态，或任何待认回的发送日志缺完整 `what`、`sent_at`、`pid`、`history` 时，保留原件并持久标记 `needs-reconcile`，不认回、不写远端、不派审。受信宿主用 `pilot1742.external_review seal-stale-history --run-id <UUID> --private-key <路径>` 和同期原件在该 run 目录原子封存 `status-history-seal.json`：`target` 为完整登记对象，`outcome_digest` 为 STALE 汇总的规范 JSON SHA-256；`registered_not_before`／`completed_not_after` 分别取 `status-history-registration.json` 与 `status-history-completion.json` 的原 HTTP `date`（须在相应登记写入前／完结落盘后采集，含 `repository_id`、`run_id`、`request_id`、原 `target.json`／`outcome.json` 字节的 `original_digest`）；`status-history-retention.json` 的 `observed_at`、`source_digest` 须绑定同仓同期权威保留记录 `status-history-retention-source.json`（`repository_id`、`scope=commit-statuses`、`retention_days`、`effective_from`、`effective_until`、HTTPS `locator`、`revision`）。命令不补造这些原件；保留期须在登记前已观测并有效覆盖整个采集窗。`passes` 为两遍同一旧 head 的全量 REST 页链，各页含 `rows`、原 `link`（最后一页为 null）和从 HTTP Date 转为 UTC 秒的 `date`，以及不可跨页或跨遍复用的 `request_id`。仅在已证完结后、距最早可能过期严格超过 24 小时且无采集缺口时封存并保留同期原件，候选及工蜂不可写。缺有效封存则重新双审，不以默认值、当前设置、文件时间或旧 pending 倒推。每个 `runs/<运行键>/` 保存：

| 文件 | 用途 |
|---|---|
| `target.json` | 冻结 PR 身份、SHA、attempt、controller head、注册顺序；排除同补丁旧 STALE 另需上文说明的 `status-history-seal.json` |
| `<model>/prepare.json`、`launch.json`、`process.json` | 宿主 checkout 所有权、派工意图与进程 |
| `<model>/checkout-cleanup.json` | checkout 已回收或因活动与容器状态不明而保留 |
| `<model>/supervisor.json`、`receipt.json` | 监督阶段、容器、物理隔离探针及终态 |
| `<model>/events.jsonl`、`session.jsonl` | 实际 stdout 与独立会话完结证据，核对结构化最终裁定 |
| `<model>/supervisor.log`、`stderr.log` | 宿主入口和模型诊断；SDK 异常仅记类别与阶段 |
| `outcome.json`、`before-first-pending.json`、`effects/*.json`、`status-success-response.json` | 双审结论与状态写入、读回、对账证据；success 发送意图及响应绑定完整冻结目标、原 App ID 和 bot |
| `<model>/vm-trim.json` | 监督删卷后对 VM 跑 fstrim 的结果（trimmed / throttled / busy / skipped / failed），不进回执 |
| `volume-reaper.jsonl`（state_root 下） | 派发前回收孤儿审阅卷与容器的记录；删了卷时含一行 `vm_trim` |

无凭据 detached checkout 位于外盘 `/Volumes/AgentStorage/issue1742-deepagents-pilot-20261027/checkouts/external-review/<run-id>/<model>`。每份对象库只保存 base、head、merge-base 的源码树及祖先 commit 元数据，不带无关历史版本的树和 blob。`git merge-base`、完整 PR diff、三端源码和提交元数据可用。其它历史提交的源码不在快照内。Git config、hooks、alternates 和凭据不从源仓复制。

新登记 attempt（包括只有预留且尚无登记、审查或发布痕迹的重试）之前先做总准入：单份快照需要导入对象未压缩大小、head 文件大小再加 256 MiB 余量，乘以 reviewer 数（目前是 2，按并发同时存在两份计算），与 checkout_root 所在卷的可用空间比较。不够就不登记 attempt、不写任何状态，报出总需求、单份需求和可用字节数。能沿用旧 PASS 时不建快照，跳过准入，并把「登记时判定可沿用」记进 target.json 的 `reuse_planned`；派发时只在它为真时才考虑沿用，届时若已不能沿用就先补做总准入再双审。每位 reviewer 在 prepare 前仍按单份需求复查一次，模型启动前再核对 256 MiB 余量，防止排队期间空间被占用；复查不通过时明确失败，不启动模型。审阅卷占的是 VM 磁盘（Colima 的 `/var/lib/docker`，在 macOS 系统盘的稀疏镜像上），不是 AgentStorage：监督建卷前在一次性容器里读 VM 磁盘可用空间，不够「宿主 checkout 大小 + 2 GiB」（`VM_SPACE_RESERVE`）就不建卷、不启动模型，回执记失败。并发的监督（同一 run 的两位 reviewer、别的 PR 的 run）从读 df 到灌完卷持有同一把跨进程锁（`<checkout_root>/.vm-volume-admission.lock` 上的内核 `flock`，由监督起的一个 `python3` 子进程持有；放锁就是结束这个子进程，监督被 SIGKILL 时管道断开、子进程退出，内核随之释放锁；锁文件从不删除，没有陈旧锁接管），后来者读到的可用空间已扣掉前者的卷，不会两份都按同一个余量通过。

宿主先保存 `prepare.json`，再构造 checkout。prepare 中断且尚无 launch 时，同键重跑只回收本 run 的未启动 checkout 并重建。`launch.json` 之后沿用原收养协议，不自动重复派工。监督在读取 launch、获取锁等启动阶段失败也保存失败终态。已记录的监督进程退出却未写终态时，controller 生成 FAILED 记录并发布 error，不永久停留在 pending。

监督在等待容器创建期间收到 SIGTERM 或 SIGINT 时，创建返回后立即关闭容器并记录 `cancelled`，不执行容器命令或启动模型；模型启动前也会再次检查取消。创建结果不明时保留 `container_closed: false`。

宿主在终态、进程结束且容器已确认关闭后回收本 run 创建的 checkout，证据目录保持不动。仍有活动进程、PID 身份不明或容器创建与关闭结果不明时保留 checkout，并记录 `checkout-cleanup.json`。同键重跑会再次尝试安全回收。旧版本没有 prepare intent 的 checkout 不自动回收。

源码和 Git 全只读进容器，但不直接挂宿主 checkout（#1986）。Colima 经 virtiofs 共享宿主目录，VM 会为容器读过的每个文件一直开着宿主句柄：容器删了、宿主删了 checkout 也不关，在容器里删也不关，空间只有重启 VM 才还（实测每轮约 1.3–2.6 GiB）。所以监督每次 launch 建一个 Docker 命名卷 `newchanlun-external-review-<launch_id>`，用 `docker cp` 把 checkout（含 `.git`）经 Docker API 灌进卷，把属主改成容器用户，再把这一个卷只读挂到 `/review`。容器 inspect 必须恰有这一个只读卷挂载。卷的 head、分支和 `git status` 在另起的一次性容器里读（`--network none`、卷 `:ro`、`/bin/sh`、`/usr/bin/env -i`、`/usr/bin/git` 全用绝对路径），不在审查员容器里读：审查员容器的 PATH 前几段可被审查员写入，在那里取的 `after` 可以伪造。建审查容器前先读一次，与宿主 checkout 的快照一致才继续；模型结束后再读一次作 `after`。

本次 launch 起的卷和每个辅助容器（灌卷、改属主、df、快照）都带标签 `newchanlun.external-review.launch=<launch_id>`。删卷先删仍引用它的容器（Sandcastle 关容器时吞掉 rm 的错误，残留容器会让删卷一直报 in use），再删卷。三层回收：
1. 监督的 finally：容器关闭后删卷，回执记 `volume` 和 `volume_removed`；删卷失败不改结论。
2. 监督的退出钩子：收到 SIGTERM/SIGINT 时 Sandcastle 的 shutdown 钩子同步删容器后 `process.exit(1)`，finally 跑不到、回执也不写；退出钩子同步删卷。
3. 宿主 reaper（`ExternalReview.reap_review_volumes`）：每位 reviewer 派发前按标签列出卷和容器，凡 launch_id 在本 state_root 登记过、监督进程（`--output-dir` 身份）已不在的，先 `rm -f` 容器再删卷；未登记的 launch_id 不碰。被 SIGKILL、OOM、Mac 或 Colima 重启打断的 launch 由它收。结果追加到 `external-review/volume-reaper.jsonl`；docker 不可用时只记 `skipped`，不挡派发。

删卷之后还要 fstrim。VM 的数据盘是 macOS 系统盘上的稀疏文件，VM 里删卷只把块标成空闲，不 trim 宿主就收不回来，系统盘只会越用越少（11-09 实测一次 `fstrim` 回收 5.8 GiB，系统盘剩余从 22 GiB 回到 27 GiB）。上面第 1 层（监督 finally 删卷成功）和第 3 层（reaper 本轮至少删掉一个卷）之后各调一次 `pilot1742/vm_trim.py`：监督在回执落盘之后以 `python3 -I vm_trim.py <checkout_root>` 调用，结果写 `<model>/vm-trim.json`；reaper 直接调用，结果追加一行 `vm_trim` 到 `volume-reaper.jsonl`。第 2 层退出钩子是同步的，不 trim，留给下一次。checkout 补删不 trim。
- 做法：`docker context show` 为 `colima` 或 `colima-<p>` 时跑 `colima --profile <p> ssh -- sudo -n fstrim -v /var/lib/docker`；别的 context 记 `skipped`。不用 `--privileged` 一次性容器挂 `/var/lib/docker` 去 trim：容器合同不许特权容器、不许挂 Docker 数据目录，审阅镜像也不保证带 `fstrim`；`colima ssh` 走宿主用户本来就有的 VM 登录，不经 Docker daemon。env 与 `docker_cli` 使用同一组 `DOCKER_ENV`：转发 `DOCKER_CONTEXT`，不传 `DOCKER_HOST`、`DOCKER_CONFIG`、TLS 覆盖及凭据，连的是同一个 context。
- 失败只记录：colima 不在、`sudo` 要密码、超时（colima 60 s、`docker context show` 10 s，超时杀整个进程组）都记 `failed`，不改回执、结论和退出码，不挡派发。只记返回码和 fstrim 的一行回收量，不记 stderr（ssh 报错可能带 VM 登录密钥路径）。
- 节流：`<checkout_root>/.vm-trim.lock` 上非阻塞 `flock`，拿不到记 `busy`（另一个 trim 正在跑，监督和 reaper 共用这把锁）；拿到后看 `<checkout_root>/.vm-trim.stamp` 的时间，距上次尝试不足 10 分钟记 `throttled`。时间戳在尝试前写，失败也算一次，免得每轮都去撞坏掉的 VM。两个审查并发结束时只有一个真正 trim。

宿主回收 checkout 时若回执写着 `volume_removed=false`，也按 launch 的卷名补删，结果记进 `checkout-cleanup.json` 的 `volume_state`。宿主 home、PEM、GitHub token、状态和 session 目录不挂入。session 从容器临时目录经 SDK 收取，不给 reviewer 可写宿主回执目录。

App token 只申请 metadata/read、contents/read、pull_requests/read、statuses/write（审查专用 App 的安装权限也正是这四项）；token 留在宿主发布进程内存。GitHub 的 statuses/write 不按 context 缩权，宿主发布器及 OS 因此属于受信边界。

## 成本上限与每日额度闸

单次独审最多执行 250 条命令（`REVIEW_COMMAND_CAP`，实测 Opus 中位 47、p90 98、最大 143），墙钟最长 45 分钟（实测最大 23 分钟）。触顶即关容器，回执 `status=failed` 并写 `failure_code`：`budget_exceeded`（命令数）、`timeout`、`cancelled`、`rate_limited`、`model_exit`（Codex 非零退出）或 `model_error`（模型阶段的其他异常）；容器被关后 SDK 的 exec 无论正常返回还是抛错，原因码都会写上。宿主汇总把它记进该 reviewer 的 reason（`failure_code=…`），`status` 子命令能直接看到，整轮按 FAILED 发布 `error`，不当作通过。

`rate_limited`：限流终态时立即关容器，不等 45 分钟超时。终态指 `turn.failed` 带 `exceeded retry limit, last status: 429`、最后一次重连（`Reconnecting... 5/5 (… 429 …)`，n 等于上限）仍是 429，或非零退出时 stderr 里有同一句。中途的 429 重连（如 `1/5`）只是重试：之后 5 分钟（`RATE_LIMIT_STALL_MS`）内没有任何新事件才按 `rate_limited` 关停，有新事件就继续审。2026-11-09 实测：#1920/#1921/#1935 的 opus 在 `1/5` 之后再无输出、干等到超时；#1942 在 `1/5` 之后又跑了约 190 个事件；#1917 以 `turn.failed` 结束。结论规则不变，只是更早失败。review_sweep 看最近 2 个已完结、真派过模型的 run（按 `outcome.json` 写入时间；STALE 与沿用不算），都有 reviewer 记 `rate_limited` 时，自后一个完结起 30 分钟内不派新审查（`launch`、`resume-review`），每轮记一行 `review-sweep {"action": "rate-limit-backoff", ...}`；覆盖对账、发布续跑与撤原生 auto-merge 不受该退避影响。sweep 不追平、不合入；#2131 切换前由获准人员按 [合入规程](../docs/graph-engineering.md#L15) 核验后执行普通合入，切换后所有合入只走 ADR 0064 R09。

回执的 `usage` 记 `input_tokens`、`cached_input_tokens`、`output_tokens`、`reasoning_output_tokens`、`commands` 和 `reported`。codex exec 只在整轮结束（`turn.completed`）时报用量，被中途关停的独审 `reported=false`，token 数未知，不是 0。

设置环境变量 `NEWCHANLUN_REVIEW_DAILY_INPUT_CAP`（正整数 token 数，可写 `400_000_000`）后启用每日额度闸；不设则不启用。近 24 小时（按回执 mtime）各 reviewer 回执的输入 token 合计达到上限时，本 run 只要还要派发新模型（任一 reviewer 尚无 `launch.json`，包括恢复时 prepare 中断、只有目录的情形），就抛 `quota-paused` 待处理（退出码 2），不派模型；本 run 尚未发 `pending` 时也不发。已派发的 reviewer 在自己的进程里照常跑到终态，额度回落后用同一 attempt 重跑即收养它并派发剩下的。`reported=false` 的回执按命令数估算：每条命令计窗口内已报用量回执的「输入/命令」均值，没有样本时每条 10 万 token，零命令也至少计一条。没有 `usage` 字段的旧回执记 0。变量值无效（0、负数、`1e9`、`0.5G` 等）时报出变量名并拒绝派发，退出码 2。

## 运行靶向检查

```sh
PYTHONPATH=.sandcastle/approval-signing:.sandcastle/deepagents-pilot \
  "$VENV/bin/python" -m pytest -q .sandcastle/deepagents-pilot/tests/test_external_review.py
node_modules/.bin/tsx --test .sandcastle/external-review-worker.test.mts .sandcastle/codex-route.test.mts
npm run typecheck
```

这些测试使用真实临时 Git、替身进程和 fake API/Docker，不发模型请求，不替代上面的真实部署验收。
