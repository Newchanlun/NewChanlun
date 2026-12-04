# #1742：审阅已有 PR 并发布 App 状态

原业务、harvest 或人工创建 PR 后，用此入口审阅整个 PR。原 owner 继续拥有代码、分支和 PR；入口不认领票、不提交、不 push、不改 PR，也不合入 main（合入由分支保护的必需检查 `deepagents/review/v3` 与 `ci-ok` 把关，见 `.sandcastle/docs/graph-engineering.md`「main 的合入」；执行器交付状态仍为 `deepagents/review`，不满足正式必需检查）。

## 部署后审一张 PR

在已部署且 `.sandcastle` 干净的 controller checkout 根目录运行：

```sh
export PYTHONPATH=.sandcastle/approval-signing:.sandcastle/deepagents-pilot
"$VENV/bin/python" -m pilot1742.external_review review-pr \
  --pr <PR号> --private-key <仓库外PEM绝对路径>
```

发布 `deepagents/review/v3` 用哪个 App 由 `IDENTITY_CONFIG` 文件决定（见「换用审查专用 App」），`--private-key` 必须是该 App 的私钥。本文其余命令示例同理。

入口读取固定仓库 `Newchanlun/NewChanlun` 的 PR 身份，接受以 main 为目标的同仓库 open PR，包括 draft 和非 App 作者。fork 返回 `unsupported_head_repository`。

审阅冻结 base、head 和 merge-base，范围为 `merge_base..head` 的完整修改，不只审最后一次提交。对象必须已在当前 controller 的本地对象库；缺失时返回 `needs_source_sync`，由原 owner 按其既有同步授权补齐。入口和 reviewer 都不 fetch。

正式 reviewer 固定请求 `external_review.MODELS` 中的三个模型（`gpt-6.2-sol`、`gpt-6.2-astra`、`gemini-4-neon-xhigh`，`POLICY = "external-pr-v3-gpt62-neon"`，`CONTEXT = "deepagents/review/v3"`，跨 OpenAI 与 Google 两个家族），各自独立 checkout、进程和新 session，全部 PASS 才发 `success`，不要求作者自报模型。模型字段记录 launcher 所选路由；实际上游模型身份仍须由独立路由证据确认。

`gemini-4-neon-xhigh` 在 Antigravity 后端上收到 Codex 默认约 17 KB 的 base instructions 时会返回 `429 RESOURCE_EXHAUSTED`。本仓将其限定在正式独审入口（`EXTERNAL_REVIEW_ONLY_MODELS`，不向通用 `codex-child` 开放）：控制器将其精简只读审阅指令写入 `REVIEW_CONTRACT` 与 `launch.json`，`external-review-worker.mts` 严格校验后写入 `/tmp/external-review-instructions.md`、附加 `-c 'model_instructions_file="/tmp/external-review-instructions.md"'` 并在回执记录 `base_instructions_sha256` 供控制器复核，照常带 `--output-schema` 与只读工具调用。

## 指定 Docker context

需要在 Colima 验收和审阅、但全局默认是 OrbStack 时，在启动 controller 的环境中设置 `DOCKER_CONTEXT=colima`，不修改全局默认。该值沿部署准入、监督、容器/卷检查与回收、VM trim 传递；不存在或不可用的显式 context 按原失败路径处理，不重试默认 daemon。未设置时仍由 Docker 使用原默认 context。launchd 托管时，在实际加载的 `com.newchanlun.deepagents-executor.plist` 的 `EnvironmentVariables` 中设置该值；部署验收命令也须显式使用同一 context。

这是宿主进程的定位变量，不进入审阅容器。`DOCKER_HOST`、`DOCKER_CONFIG`、TLS 覆盖和任意 secret env 仍不转发。审查模型由 `MODELS → launch.json.model → codexWorker({model})` 决定。

如需指定调度配置，将 `SANDCASTLE_CONFIG_FILE` 设为配置文件的绝对路径。相对路径或空值会使部署准入拒绝沿用，并使派审在写入 `launch.json` 或启动子进程前报错。准入仍从仓库根目录运行，监督继承调用者的工作目录（例如 `review_sweep` 的子进程目录）；绝对路径确保两边读取同一份配置。

Python 控制器通过 `REVIEW_WORKER_ENV` 向宿主准入和监督进程透传 `SANDCASTLE_MAIN_MODEL` 与 `SANDCASTLE_CONFIG_FILE`，使复核异家族部署验收时使用部署的作者模型，不另跑主模型探针。控制器自己的 `docker_cli` 和 `trim_vm_disk` 仍使用 `DOCKER_ENV`，不接收这两个变量；审阅容器的 `declaredContainerEnv` 白名单也不包含它们。

同一部署的派发、恢复与回收须使用同一 context；旧 run 没有持久化 context 绑定，不能换 daemon 后接管。部署新代码后，部署 owner 必须按新 controller head 重新绑定 Docker 准入，不能沿用旧 controller head 的验收。隔离 fake 测试不代替这一步。

## 历史记录：Codex 额度耗尽时的临时组合（已退役）

以下内容记录 2026-11-07 的历史临时切换，现行正式组合以上节为准（`gpt-6.2-sol`、`gpt-6.2-astra`、`gemini-4-neon-xhigh`，`POLICY = "external-pr-v3-gpt62-neon"`），不再回切旧双审组合。

当时触发条件：CLIProxy 的 Codex/OpenAI 上游没有可用额度，`gpt-6.1-sol` 请求全部失败（2026-11-07 实测 401，唯一账号额度为 0，reset_at=2026-11-11T01:00Z），导致旧双审无法得到两份 PASS。

当时临时组合为 `MODELS = ("kimi-k3.1-pro", "claude-opus-5-5")`、`POLICY = "external-pr-v1-kimi"`（moonshot 与 anthropic）。`kimi-k3.1-pro` 经同一个 CLIProxyLocal 走 OAuth 直连，CLIProxy 在国内 `kimi@api.kimi.com` 与国际 `kimi-ai@api.kimi.ai` 两个上游间切换，预检两者都认。

POLICY、模型、提示词与模型基础指令均进入 `REVIEW_CONTRACT`，换组合或改动基础指令后，旧合同下的 PASS 不能沿用，旧合同下的 STALE 也不能 `migrate-stale`，都须在新合同下重审。旧 run 里已退役 reviewer 留下的派发与 BLOCK 证据仍计入完结与否决判断：控制器按 run 目录里实有的 worker 读，不只读当前 `MODELS`。

`PROMPT_JSON_MODELS` 机制仍保留：kimi 不带 `--output-schema`（#1968）。带 schema 时它把开场白（「我先读 diff」）当成终答，零工具调用就结束回合；PR #1966 上实测带 schema 3/3 零调用，不带 schema、提示词要求只输出 JSON 时 3/3 执行 9–17 条只读命令并给出可解析的结论。名单统一在 `../codex-child.ts` 的 `PROMPT_JSON_MODELS`（`external-review-worker.mts` 保留再导出），包含 `kimi-k3.1-pro` 和 `grok-4.7`。对表内模型，宿主和 Boat 工蜂在提示词末尾追加 `workerOutputInstruction`，独审监督追加 `PROMPT_JSON_INSTRUCTION`；独审回执的 `output_contract` 记 `prompt` 或 `schema`。最终消息若整段恰好是一个 ```json（或无语言标注）围栏，先剥掉围栏再解析，TS（`unwrapJsonFence`）与 Python（`unwrap_json_fence`）同一规则；围栏外有其他文字、有多个围栏或 text 不是字符串，仍记 FAILED（fail closed）。

后续如调整正式审查员组合或合同（`POLICY`、`MODELS`、`PROMPT`、`CUSTOM_BASE_INSTRUCTIONS`），须同步升级版本化状态名 `CONTEXT` 并执行分支保护切换，同时保持这三处一致（测试核对）：

- `pilot1742/external_review.py`：`MODELS`、`POLICY`、`CONTEXT` 与 `CUSTOM_BASE_INSTRUCTIONS`（`review_sweep.py` 自动从此处导入 `REVIEW_CONTEXT`）；
- `review_preflight.py`：`MODELS` 与 `ROUTES`；
- `../codex-child.ts` 与 `../external-review-worker.mts`：`EXTERNAL_REVIEW_MODELS`、`CUSTOM_INSTRUCTIONS_MODELS` 与 `REVIEW_BASE_INSTRUCTIONS`。

## 启用前完成部署验收

此入口要求当前部署代码 head 已有正式 accepted Docker 记录。代码、镜像或合同改变后旧记录不再适用；不借用旧受控验收行，也不回退宿主执行。

部署 owner 须完成当前 head 的真实验收：

- 当前正式组合的全部模型（三位 reviewer）真实运行，并取得各自不同 session 的完整日志和 `turn.completed`。
- 实际容器镜像 Id、挂载、env 符合合同；源码和 Git 写入拒绝，非秘密宿主 canary 读取和宿主状态目录写入拒绝。
- 一个非执行器拥有的 PR 走通全员 PASS（当前三份 PASS）、同 head 的 App success 和读回。
- 在隔离临时分支验证普通用户同名 success 不能满足 App 来源绑定，App 正控及新 head 负控成立。

main 的正式审查必需检查由主控另行执行，保留已有保护。现行所需来源绑定为 `deepagents/review/v3` 与审查专用 App `5664795`（见下节，不得绑定执行器 App `5486877`），同时保留 `ci-ok`（App `15368`）、strict 与 enforce_admins；本 CLI 不修改 branch protection。首版仅接 main 目标，临时目标分支的来源测试需要主控独立受控测试工具。

## 换用审查专用 App

执行器 App（`newchanlun-deepagents-1742`，app_id `5486877`，installation `179444545`）只用于交付状态 `deepagents/review`，不满足现行正式必需检查 `deepagents/review/v3`。审查专用 App `newchanlun-review-gate`（app_id `5664795`，installation `179776757`）专供审查入口发布 `deepagents/review/v3`，安装权限恰为 `TOKEN_PERMISSIONS`：metadata/read、contents/read、pull_requests/read、statuses/write。

发布身份只有一个来源：固定文件 `external_review.IDENTITY_CONFIG`，即 `/Volumes/AgentStorage/issue1742-deepagents-pilot-20261027/external-review/app-identity.json`。没有命令行开关可以覆盖或漏传。凡是走 `review-pr` 的路径都读这个文件：手动 `review-pr`、`migrate-stale`，以及 `review_sweep` 派出的审查（它的 `run-review` 子进程在同一进程里调用 `external_review.main(["review-pr", ...])`）。`executor serve --review-sweep`（#2000）走的也是这一条。文件不存在时审查入口虽回落到执行器 App，但 `review_sweep` 自动合入闸会记 `auto-merge-unsafe` 拒绝合入。文件存在但读不了（含悬空符号链接）、字段不合格或在 Git 检出内，入口一律以退出码 2 拒绝，不回退到执行器 App。执行器、Studio、`github_app` 核验 CLI 和 `deepagents-remote-facts.py` 不读这个文件，仍用执行器 App。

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

发布 `success` 前，入口会按审查 App 权限先经 GraphQL 只读查询 `repository.autoMergeAllowed` 强制核验仓库级 `allow_auto_merge=false`（含 `databaseId` 与 `nameWithOwner` 身份绑定；读取失败或非 `false` 一律保留本地 PASS、暂停发布），再按精确 `GET /pulls/{number}` 核对目标未漂移，并经单页 `GET /commits/{sha}/pulls` 纵深复核同 `head_sha` 的开放 PR 均未挂 GitHub 原生 `auto_merge`（任一项不满足、超过单页上限或索引与精确读数不一致均保留本地 PASS、暂停发布并退出码 2）。

### 现行切换与上线步骤：版本化必需检查 `deepagents/review/v3`

`external-pr-v3-gpt62-neon` 将正式审查状态名升级为 `CONTEXT = "deepagents/review/v3"`（与执行器交付状态 `deepagents/review` 彻底分离），使历史上旧双审在任意 SHA（含开放 PR、已关闭后重开 PR 或手工合入）留下的 `deepagents/review=success` 在 GitHub 分支保护层面无法满足新合同。HOST 切换与上线一律按以下唯一无窗口顺序执行：

1. **先加服务端门禁**：在切换控制器之前，先由主控在 `main` 分支保护必需检查中**新增** `deepagents/review/v3`（绑定审查专用 App `5664795`），并核对 `DevSkim` 是否已在必需检查中——若当前基线尚未将其设为必需检查，须一并**新增** `DevSkim` 并读回确认其绑定 GitHub Actions App `15368`（否则新 `review_sweep` 会报 `auto-merge-unsafe` 拒绝合入，且 GitHub UI/API 在 `DevSkim` 失败/缺失时仍可放行）；同时保留 `strict: true`、`enforce_admins: true` 与 `ci-ok`（App `15368`），暂留旧检查 `deepagents/review`。自此服务端即冻结一切仅持有历史 `deepagents/review=success`、以及 `DevSkim` 失败/运行中/缺失的手动与自动合入（含 UI、API 与重开旧 PR）。说明：GitHub 服务端分支保护本身把 check run 的 `skipped`/`neutral` 也视为满足必需检查；本仓 `.github/workflows/devskim.yml` 在 `pull_request` 上无路径跳过条件，正常 PR 不会产生 `skipped`/`neutral`，且 `review_sweep` 额外要求 `DevSkim` 结论严格为 `success` 并在写阶段合入前再次核对（若 PR 自身修改 `.github/workflows/devskim.yml` 企图跳过扫描，属 `EXECUTOR.md` 与 `review_sweep.py` 已登记的已知风险，由 `deepagents/review/v3` 三模型独审把关）。改 branch protection 不由本 CLI 做。
2. **排空旧在途审查并核对审查 App 凭据**：先停掉 `review_sweep` 循环（或 `executor serve --review-sweep`），等待旧控制器在途 run 收尾（`status` 无 pending 状态写或活跃 reviewer）。确认审查 App `5664795`（installation `179776757`，安装范围仅本仓且权限恰为上面四项）已写入 `IDENTITY_CONFIG`，且所有审查入口（手动 `review-pr`、`migrate-stale`、`review_sweep --private-key`、`executor serve --review-sweep --review-private-key`）均指向 `~/.config/newchanlun-review-gate/` 下的审查 App 600/400 私钥（同目录的 `app.json` 字段格式不同，不能当身份文件用）。身份文件存在而 `executor serve --review-sweep` 未传 `--review-private-key` 时，serve 以退出码 2 失败关闭。
3. **部署新控制器并验真读回**：将 HOST 切至通过部署准入的新 controller（发布 `deepagents/review/v3`），选一张非执行器拥有的 PR（优先选 `(base, head)` 从未在本机登记过的新 head；若该 `(base, head)` 已有旧合同 run，须先用 `status --pr <PR号>` 查明已用 attempt，再显式传 `--attempt <下一个未用编号>`，避免默认 `attempt=1` 因旧合同占用而被拒绝）跑完至少一次真实三模型审查：

   ```sh
   "$VENV/bin/python" -m pilot1742.external_review status --pr <PR号>
   "$VENV/bin/python" -m pilot1742.external_review review-pr \
     --pr <PR号> --attempt <未用attempt编号> --private-key <审查App私钥绝对路径>
   ```

   入口先核验 App 身份与权限集，任一不符即退出码 2、不发状态。成功后在该 head 上读回 `deepagents/review/v3`，确认状态为 `success` 且 `creator.login` 为 `newchanlun-review-gate[bot]`（App `5664795`）。
4. **移除旧检查并恢复合入**：确认新状态生效后，由主控从 `main` 分支保护必需检查中移除旧的 `deepagents/review`（保留 `deepagents/review/v3` 绑定 `5664795`、`ci-ok` 绑定 `15368` 与 `DevSkim` 绑定 `15368`、`strict: true`、`enforce_admins: true`）。然后重启 `executor serve --review-sweep --review-sweep-auto-merge`（不与独立 `review_sweep` 循环并跑，二者共用 `sweep/*.launched`），确认它派出的下一次审查同样由 `newchanlun-review-gate[bot]` 发布 `deepagents/review/v3`。

现行回退（不降回执行器 App `5486877`）：如需回退至上一版已验收的旧双审 controller，先在 `main` 分支保护中加回 `deepagents/review`（绑定审查专用 App `5664795`），再将 HOST 切回上一版 controller 并对目标开放 PR 逐一核验——由于旧版 `review_sweep` 不区分合同，会把本 head 上仅有 `deepagents/review/v3` 已发布记录的开放 PR 误判为 `done` 而不再自动派审，回退时须枚举所有指向 `main` 且当前 head 缺少 `newchanlun-review-gate[bot]` 所发 `deepagents/review=success` 的开放 PR，先用 `status --pr <PR号>` 查明已用 attempt，再在旧 controller 下显式执行 `review-pr --pr <PR号> --attempt <未用attempt编号>` 并逐个读回确认 `deepagents/review=success` 生效，最后再移除 `deepagents/review/v3`；全程保留 `strict: true`、`enforce_admins: true`、`ci-ok`、`DevSkim` 与指向 `5664795` 的 `IDENTITY_CONFIG`。

### 历史记录：旧 `deepagents/review` 口径的初版 App 切换（已退役）

2026-11 首次从执行器 App `5486877` 切换至审查专用 App `5664795` 时，正式检查名仍沿用未版本化的 `deepagents/review`，曾使用「先部署新 App 发出 `deepagents/review`、再改 `deepagents/review` 来源 App」的步骤及回切 `5486877` 的回退路径。自 `external-pr-v3-gpt62-neon` 启用版本化必需检查 `deepagents/review/v3` 起，该旧步骤已退役，不得用于现行切换或回退。

## 看结果与恢复

先写 `pending`，全部 reviewer PASS（当前三份 PASS）写 `success`，完整审阅 BLOCK 写 `failure`，启动、监督、解析或隔离失败写 `error`。审查员的 `events.jsonl` 里没有一条成功完成（`status=completed`、`exit_code=0`）、且读取了冻结候选补丁的 `command_execution` 时，它的 PASS 和 BLOCK 都不采信，记 FAILED，整轮写 `error`，reason 写明未读取冻结候选补丁（#1968，适用于所有模型）。「读取了候选补丁」由 `pilot1742/patch_read.py` 判定：把 Codex 记录的 `/bin/bash -lc '<脚本>'` 按 bash 语法静态切开（不执行），引号、注释、heredoc 正文和 `$(...)` 按 shell 含义处理，`NAME=<值>` 赋值按执行顺序代回之后的 `$NAME`（同名取最后一次，单引号里、子 shell 和多段管道里的赋值不算，`H=x git diff $H` 的前缀赋值不影响本命令）。须有一个简单命令同时满足三条。一，命令本身就是 git：去掉 `do`/`then`/`else`/`{`/`time` 和 `NAME=val` 前缀后第一个词是 `git`，之后只有全局选项 `-C <dir>`、`-c <k=v>`（只认不改输出的 `core.quotePath`、`core.hooksPath`、`core.excludesFile`）、`--no-pager`/`-P`、`--git-dir`、`--work-tree`，紧跟子命令 `diff` 或 `show`；`echo`/`printf`/`rg` 的参数、注释、heredoc 正文里的 git diff 字样，以及 `git diff-tree`、`bash -c "git diff …"` 都不算。二，按 git 2.50 的实际输出规则会输出补丁：`diff` 的一侧是冻结 head（7 位以上前缀，或 `HEAD`，审阅 checkout 已证实停在 head 且干净）、另一侧是 merge-base、base 或 head 的祖先写法，只给一个提交时另一侧是工作区（所以 `git diff <merge-base>` 算，`git diff <head>`、`<head>..<head>` 不算），`--` 之前不能有认不出的提交或求不出值的参数；`show` 的位置参数全是 head 的提交、`<merge-base>..<head>` 这类以 head 结尾的范围，或全是 `<head>:<path>` 文件内容（混进别的提交或 blob 不算）；`--stat`、`--numstat`、`--shortstat`、`--dirstat`、`--summary`、`--raw` 去掉默认补丁（后跟 `-p` 恢复），`-s`/`--no-patch` 清空之前的格式，`--name-only`、`--name-status`、`--check`、`--output=` 和 diff 的 `--quiet`、`--exit-code` 不出补丁，show 的 `-q` 等同统计类；`--oneline` 和命名格式（`--pretty=fuller` 等）不影响 show 输出补丁；`--format=<格式串>`、`--pretty=format:…`/`tformat:…` 和 `--line-prefix` 会让 git 印出审查员自己写的文字，不算（#1969 正式审查 01a6038a kimi BLOCK：`git show --format='+<改动行>' <head> -- <未改路径>`）。别的 `-c`（`diff.external`、`diff.<驱动>.textconv`、`core.pager`、`format.pretty` 等）都能换掉 git 的输出，不算，所以 `-c diff.external=… diff --no-ext-diff --ext-diff` 这种后项覆盖前项的写法也不算（同一轮 kimi BLOCK）。三，输出进了日志：本命令的 stdout 没有重定向到 `/dev/null`、关闭或写进文件。四，整条命令只有这一条 git 和不输出、不改写输出的段，因为 `aggregated_output` 是整条命令的输出，别的段印出的改动行与 git 印出的分不开（#1969 正式审查 kimi BLOCK：`git diff <mb> <head> -- nope; printf '%s\n' '+<改动行>'`，git 没输出，证据来自 printf）。git 之前只能有 `NAME=val`、`export NAME[=val]`、`cd /review`（审阅 checkout 的只读挂载点，本就是 cwd），用 `&&`、`;` 或换行接上；git 之后只能是经管道串联的纯过滤器，管道就是脚本结尾：`nl`（`-ba`、`-bt`、`-w N`、`-n ln|rn|rz`）、`sed -n '<N>[,<M>|$]p[;…]'`、`head`/`tail`（`-n`/`-c` 非零计数）、`cat`（只带选项，无文件）、`grep`（`-nivEFwxah`，不认 `-c` 计数和 `-o` 只印匹配片段，两者输出的都不是 git 的整行（同一轮 kimi BLOCK：`| grep -c .` 印出 `0`）；`-A/-B/-C/-m N`、`-e <模式>` 或一个模式，无文件、无 `-q`、无 `--label`）；过滤器只能重定向 stderr，不能从文件或 here-string 读入。唯一的复合形式（#2022，PR #2018 run 45a4c22b opus 的 `git diff <mb> <head>; git show --no-patch --format='%H%n%an%n%B' <head>` 因此被误判未读、两份 PASS 整轮记 `error`）：前一段是整个 PR 的 diff，即下文所说「左 merge-base、右 head」的形状，不带 pathspec，不接管道，没有任何重定向（连 `2>/dev/null` 也不行），全局选项只许上面白名单里的 `-c`（不许 `-C`、`--git-dir`、`--work-tree`、`--no-pager` 等），选项只许 `_PLAIN_DIFF`：`--no-ext-diff`、`--no-textconv`、`--no-color`、`--color=never`、`-U<n>`、`--unified=<n>`、`-p`、`-u`、`--patch`；之后用 `;`、`&&` 或换行接一条或几条后一段，每条都须是严格白名单：`git show` 或 `git log`，不带全局选项、重定向和管道，选项只有 `-s`/`--no-patch`（至少一个）和恰好一个 `--format=<格式串>` 或 `--pretty=[t]format:<格式串>`，格式串只由 `%H %h %T %t %P %p %s %b %B %n %%`、`%a`/`%c` 加 `n e d I i` 这些占位符和空格、冒号等分隔符拼成，位置参数只能是 head、merge-base、base 本身；别的选项（`--binary` 隐含 `--patch`，`--show-linear-break=<文字>` 印审查员写的字，以及 `-p`、`--stat`、`--name-only`、`-1`、`-c` 覆盖、祖先、范围、blob）一律整条不认（#2022 首轮 opus BLOCK：后一段按黑名单放行时未知选项默认通过）。这时证据只在输出开头那段合 git diff 格式的行里找（从第一行 `diff --git` 起按文件头、扩展头、`@@` 行数走完的 hunk 往下读，碰到第一行不合格式就停）。PR 非空，前一段成功时真实补丁必定排在最前；前一段带 pathspec、重定向或全局选项时它可能什么都不印或悄悄失败，开头就成了后一段 `%B` 印出的提交说明（#2022 首轮与第二轮 kimi BLOCK：`git diff <mb> <head> -- nope; git show --no-patch --format=%B <head>`，`git --git-dir=/nonexistent diff <mb> <head> 2>/dev/null; git show -s --format=%B <head>`），所以这些都不认。出现别的命令（`echo`、`printf`、`cat <文件>`、`tee`、`python3`、`wc`、`less`、另一条 git、`for` 循环、`if`、末尾 `true` 等）、命令替换 `$(…)`、`$'…'` 与 `$"…"`（前者解码 `\n` 等转义，后者按语言环境翻译；全部 9999 条真实命令里只有 5 条这样写，没有一条是合格读取，其中一条是 opus 演示绕过本身）、含换行或其他行终止符（`\r`、U+2028、U+2029、U+0085、`\v`、`\f`、`\x1c`–`\x1e`）的参数（git 与过滤器的报错会原样带出参数；#1969 正式审查 01a6038a opus BLOCK：`git show <head>:$'x\n+<改动行>\n' | cat`，以及单引号里直接放 U+2028），或设了 `GIT_*`（`GIT_PAGER` 除外）、`PATH`、`IFS`、`CDPATH`、`HOME`、`XDG_CONFIG_HOME`，整条命令不算；`git` 须写成 `git` 或 `/usr/bin/git`。命令文本只说明脚本打算输出补丁，所以还要看这条事件实际记录的输出（Codex `aggregated_output`；约 1 MiB 处截断、保留前部，按留下的部分判定；字段缺失按空输出）：其中须有一行是冻结补丁的真实内容。controller 自己用 `git diff --no-ext-diff --no-textconv -U0 <merge_base> <head>` 取补丁（不执行审查员的命令），取改动行（`+`/`-` 之后）里至少 12 个字符的作证据，没有这样的行就取全部非空改动行，纯二进制或改名补丁取 `diff --git` 头；输出只按 `\n`（及 `\r\n`）切行，不用 `str.splitlines`，含上述其他行终止符的行不当证据（补丁里这样的改动行也不取作证据；仓库里确有含 U+2028 的文件，所以只排除这些行，不整条拒绝）；输出行去掉首尾空白、`nl -ba`/`cat -n`/`grep -n` 的行号前缀和 diff 的 `+`/`-` 标记后与之比对，所以 `git show <head>:<path> | nl -ba | sed -n …` 读到改过的文件也算。证据按文件存，出处须与命令读的对象一致（#1969 正式审查 bb8aa92e opus BLOCK：不分文件时，`git show HEAD:<本 PR 没改的模块>` 里的 `from __future__ import annotations` 与本 PR 某个新文件的首行相同，就被当成读到了补丁；该 PR 的 820 行证据在 `pilot1742/` 16 个没改的 .py 里命中了 14 个）。`<head>:<path>` 的 path 须是本 PR 改动的文件（`./` 开头按 `/review` 根解析，带 `-C` 时不认），证据只取这些文件在 head 上加进来的行（只删了行的文件，读 head 上的内容不算）；diff 恰好是「左 merge-base、右 head」（`<mb> <head>`、`<mb>..<head>`、`<mb>...<head>`、`<base>...<head>`，区间两侧都写出，或 `<mb>` 对工作区）时，输出全出自冻结补丁，任一文件的证据都算；反向（`<head> <mb>`）、`HEAD...`、`@...`、`...<mb>` 不算整份补丁（#2022 第三轮 opus BLOCK），按下面的其余 diff 处理；其余的 diff（`<head>~1 <head>`、`<base> <head>` 等）和 show 提交、范围，输出里可能有本 PR 没改的文件，只认跟在冻结补丁某个文件的 `diff --git` 头（与 controller 侧逐字相同）之后、属于该文件的证据。只有 `diff --git`、`@@` 头不够：textconv 保留这两种头而把内容换掉（git 2.50 实测 `-c diff.t.textconv='echo X'` 输出 `+X /tmp/git-blob-…`）。这样，`if false; then git diff …; fi`、`exec >/dev/null` 或 `export GIT_EXTERNAL_DIFF=true` 之后的 git、写进文件后只 `echo`/`wc` 文件名、外部 diff、textconv、`-- <未改路径>` 的空输出、`git show <head>:<未改文件或不存在的路径>`、输出没进日志，都不算读取（#1969 正式审查 kimi BLOCK 四条与 #1971）。提示词（`external_review.PROMPT`）要求审查员先单独执行一条 `git diff --no-ext-diff --no-textconv <merge_base> <head>`：命令里不接 `&&`、`;`、`|`，前后不串 `cat`、`printf`、`echo`、`--stat`、`--check` 等，别的信息另起命令；这样写出的命令满足上述规则，`git show <head>:<path>` 也满足。要求单独执行是因为 kimi 常把 diff 串在别的命令里（`cat SKILL.md && printf '--- DIFF ---' && git diff …`、`… && git diff --check`、`git diff --stat && …`），规则不认，整轮记 `error`，11-09 至 11-10 白丢十几轮；放宽规则的 #2047、#2037 每次都开出新的绕过口子，已暂停，所以只改提示词、判定规则不变。真实运行核对（2026-11-08，全部 235 位有回执的审查员目录：130 PASS、86 BLOCK、19 无结论）：上一版规则下有合格读取的 129 PASS、85 BLOCK，本规则下 120 PASS、82 BLOCK 仍有；合格命令从 3150 条降到 2023 条。清零的 13 位（opus 5 PASS、2 BLOCK、1 无结论，kimi 4 PASS、1 BLOCK，在 #1902、#1908、#1936、#1945、#1954、#1960、#1966、#1974）都只在混了 `printf`/`echo` 标题、`git log`、`python3`、第二条 git 的命令里读过补丁，加 `cut`/`sort`/`uniq` 一个也救不回来，当时裁定白名单不扩、这种写法记 FAILED（该裁定已由 #2022 部分取代：整个 PR 的 diff 之后接严格白名单里的 `git show`/`git log` 现在算读取，规则见上；`printf`/`echo`/`python3`/别的 git 读取仍然不算）；不认 `cd /review` 会清零 116 位（全部 opus），所以认它。#1969 正式审查（01a6038a）之后的收紧（`$'…'`/`$"…"`、行终止符、格式串与 `--line-prefix`、`-c` 白名单、grep `-c`/`-o`）重放全部 245 位有回执的审查员目录（2026-11-08）：合格命令前后都是 2067 条，没有审查员被清零。按文件存证据之后重放全部 270 位有回执的审查员目录（2026-11-08，比上一版只收紧、没有新放行的命令）：合格命令从 2311 条降到 2161 条，少掉的 150 条里 136 条是 `git show <head>:<本 PR 没改的文件>`，14 条读的是改动文件、但截出的那段里没有该文件加进来的行；有合格读取的审查员从 245 位降到 244 位，清零的一位（#1954 opus）全程只 `git show` 过一个本 PR 没改的文档，正是这道门要拦的情形。放开上面的复合形式之后（#2022，2026-11-09）重放全部 300 个 run 目录、19740 条成功命令：与 main 相比新认 4 条、新拒 0 条，新认的全是 `cd /review && git diff --no-ext-diff --no-textconv <mb> <head>; git show --no-patch|-s --format='%H%n%an%n%B' <head>`（#1960、#1966 a2、#1976、#2018 的 opus），有合格读取的审查员多出 3 位。

防护边界（威胁模型）：这道门防的是审查员没读补丁就给结论，包括零工具、只读无关文件、空输出、输出被丢掉或吞掉、同一条命令里别的段拼出伪造改动行这类无意或低成本的情形。它不是沙箱，不对抗刻意构造 shell 去骗过静态词法分析的审查员，例如 `GIT_PAGER` 在开了 PTY 时换掉输出；完整防御要在执行层隔离（审查容器只读 home、专用的补丁读取工具），记在 #1971。后续审查按这个边界判断：审查员顺手写出的命令就会碰到的漏洞是阻断；只有存心伪造才写得出的写法记进 #1971，不阻断本门禁的改动。这道门对看不懂的写法一律判未读取，不猜。这样的 run 不是 PASS，不会成为沿用来源；它若声称 BLOCK，仍按上面的沿用规则算作 BLOCK 证据、使同补丁不沿用，代价只是多审一次。全新派发时全部 reviewer（当前三位）并发，各用自己的 worker 目录和 checkout，全部结束后汇总，任一 FAILED 即整轮 FAILED。恢复（任一 worker 已留下状态）时按原顺序串行：第一位 FAILED 后不再派发新的 reviewer，但已派发的照样收养到终态；待对账立即上抛。汇总时，只要还有已派发 reviewer 没有回执，就不写汇总 outcome（上抛待对账）；STALE 可能在 reviewer 仍在运行时写出，所以沿用判断不以 outcome 存在为完结。所有终态发布（新审汇总、中断续发、STALE 恢复）都过同一道门：PR 锁内确认同 head 没有更晚登记的 attempt；沿用结果续发前重新做部署准入并在锁内重读历史、确认来源未变，失效就记 STALE（原 outcome 另存历史）而不发 success；终态已发出或已发布（发布记录为 pending 或 done）的只对账：先读回远端，读到即认领，pending 读不到上抛待对账、不重发；若该 head 的状态已归更新的 run，对账会把本 run 记为 STALE（publication 保留），不重发。主控用 `reconcile` 核实为未生效（reconciled_not_applied）的，等同未发布，恢复时照常过上面的门。派发模型前也先查同 head 是否已有更晚登记的 attempt，有就记 STALE、不发 pending、不派模型。STALE 与否按出处判定：controller 身份不符或 PR 内容与冻结目标不符才是漂移；向 GitHub/App 读取 PR 时的任何失败（认证、token 刷新、安装、传输）都不判 STALE，上抛待对账。已记为 STALE 的 run（包括旧版本误记的），用同一 attempt 重跑即受管恢复，是否补发不看原因文案，只看重验：PR 与冻结目标一致、controller 未变、未被取代、全部回执重验且与原记录一致，才补发，不重跑模型，原 STALE 另存为历史。controller 身份始终是正在执行的代码所在仓库的 HEAD 且 .sandcastle 干净，不可由参数替换。新部署要补发旧 controller 下的 STALE，用显式的 `migrate-stale` 子命令：发布者（当前 controller）须干净并通过部署准入，outcome 的 `migrated` 同时记录原审查 controller 与当前发布者及其准入，不冒充旧 controller；迁移只用于审查合同未变的 run：policy 须与当前一致，target 记了合同的须与当前合同相同，没记的（旧 controller 登记）以各模型实际派发的提示词核对，任一不符就拒绝迁移、须新审。迁移出的结论不作为沿用来源。迁移在发布时中途失败（如 GitHub 401）可再次迁移，从原 STALE 记录重来；迁移被同 head 更晚的 attempt 取代时，磁盘结论回到 STALE。并发进行中控制器被中断（如 Ctrl-C）时，线程不再等回执，立即退出；已派发的 reviewer 之后按 launch 收养恢复，与串行时一致。PR base、head、目标或 controller 代码发生变化时记为 `STALE`，保留已完成的 reviews，旧 run 不把状态写到新 SHA。

新 head 可以沿用旧 PASS，不调用模型。条件：同 PR 某个旧 head 的正式审查为全员 PASS 且已发布 success；`patch_id`、`policy_version`、`review_contract`、`controller_code_head` 都相同；并且沿用前通过与正式派发同一组的部署准入（`external-review-worker.mts --admission-only`：controller 已提交且 head 相符、当前镜像和隔离合同有 accepted 记录），且原 run 全部回执的 `image_id` 和 `isolation_contract` 都与本次准入一致。并发合同：同一 PR 的登记（写 target.json）与沿用发布用同一把跨进程 PR 锁串行化；部署准入在锁外先做，锁内重读历史、确认来源仍是同一个 run 后才发布，所以发布时所依据的历史在读后不可能再出现同 PR 的新登记；历史变了就退回正式重审（补做总准入）。这时新 run 在新 head 上先写 pending 再写 success，描述带 `reuse=<原 run_id> p=<patch_id 前 12 位>`，`outcome.json` 的 `reused_from` 留原 run 的 SHA、patch_id、审查结论、原发布记录和本次准入。以下情况照常重审：当前 head 上已经有过别的 run（对同一 head 再发 attempt 就是要求重新独审）；补丁不同；原结论是 BLOCK、FAILED 或 STALE；本 run 已有任何 worker 状态（正式审查已经开始，只能恢复）；同一补丁的任何其他 run 尚未完结——完结指顶层 outcome 存在，并且所有已派发（有 launch.json）的 reviewer 都有可读回执；outcome 存在本身不算完结，它可能写于另一位 reviewer 仍在运行时（包括在途的显式重审、STALE）；作为沿用来源的 PASS run 也必须已完结；来源只取同补丁最晚登记的那次真实全员 PASS，在它之后登记的同补丁 run 只要有一个不是 PASS（例如以 FAILED 或 STALE 收场的显式重审），旧 PASS 就被视为已被取代，不得在追平后复活（由该来源沿用出来的 PASS 不算推翻）；同一补丁的任何 run 里任一 reviewer 留下过 BLOCK 证据——不看整轮结论，逐个读 outcome 的逐位结论、各 worker 的 receipt 结果，以及 events 里的最终消息（receipt 未能消费结果或汇总前中断时 BLOCK 只在这里；能解析成结果对象就按 status 与 summary 首行判定，说明里引用「VERDICT: BLOCK」不算，解析不了才按整段文本匹配），证据读不了（含 `_read` 的权限、属主、符号链接拒绝）按 BLOCK 处理，退回重审，不影响登记；历史 outcome 读不了（JSON 损坏、权限）时不沿用，登记与重审照常；以上判断中，补丁身份算不出的旧 run 一律按同补丁处理（没有 `patch_id` 的旧 run 先按其冻结 SHA 现场重算，`patch_id` 用 plumbing `git diff-tree`，不受本地 diff 配置影响）；policy、模型、提示词或 controller 有变；部署准入不通过，或任一回执的镜像或隔离合同摘要缺失或不符；找不到可重算补丁身份的原 run；原 run 本身就是沿用来的。

`patch_id` 是 `merge_base..head` 每个改动路径的路径、前后 mode、前后 blob 清单的 sha256，补丁逐字相同时才相等。不用 `git patch-id`，因为它忽略空白。main 只改了 PR 没碰的文件时 `patch_id` 不变；冲突解决，或 main 也改了 PR 碰过的文件，都会让它变化并触发重审。残余风险：同一补丁放到新 base 上语义可能变（例如 main 改了被调用的函数）。重审时模型会读新 base 上的相关源码，沿用时不读。CI 会在新 head 上重跑；汇总门 `ci-ok` 是 main 的必需检查（#1742 裁定），CI 失败会拦住合入。

退出码：PASS 或离线命令成功为 0，BLOCK/FAILED/STALE 为 1，输入、身份或待对账错误为 2。

相同 PR、base、head、policy、attempt 重跑会收养原 launch 和终态，不重复调用模型。默认 attempt 为 1。监督已失败或需要人工重试时，显式换新 attempt：

```sh
"$VENV/bin/python" -m pilot1742.external_review review-pr \
  --pr <PR号> --attempt 2 --private-key <仓库外PEM绝对路径>
```

新 run 接管同 head 状态后，旧 run 不能覆盖它。BLOCK 不会自动重试到 PASS。已记录且确认退出的监督进程缺终态时记为 FAILED。launch 后尚无进程记录且未见终态，或 PID 身份不明时保留待处理状态，不自动重派；先核对本次 launch，再决定新 attempt。

以下命令只读本机历史，不联网、不读凭据；其输出不代表当前远端 PR head：

```sh
"$VENV/bin/python" -m pilot1742.external_review status --pr <PR号>
```

状态写请求结果不明时只读回认领，不自动重发。仅当主控已经核实远端未生效，才登记该事实，再原样恢复：

```sh
"$VENV/bin/python" -m pilot1742.external_review reconcile \
  --run-id <宿主生成的UUID> --note "<已核实的远端未生效事实>"
```

`reconcile` 只变更本地待对账记录，不发布状态，也不接受 PASS 文件。

## 查证据

固定宿主状态根为 `/Volumes/AgentStorage/issue1742-deepagents-pilot-20261027/external-review`。每个 `runs/<运行键>/` 保存：

| 文件 | 用途 |
|---|---|
| `target.json` | 冻结 PR 身份、SHA、attempt、controller head、注册顺序 |
| `<model>/prepare.json`、`launch.json`、`process.json` | 宿主 checkout 所有权、派工意图与进程 |
| `<model>/checkout-cleanup.json` | checkout 已回收或因活动与容器状态不明而保留 |
| `<model>/supervisor.json`、`receipt.json` | 监督阶段、容器、物理隔离探针及终态 |
| `<model>/events.jsonl`、`session.jsonl` | 实际 stdout 事件与独立 session 日志 |
| `<model>/supervisor.log`、`stderr.log` | 宿主入口和模型诊断；SDK 异常仅记类别与阶段 |
| `outcome.json`、`effects/*.json` | 审查结论与状态写入、读回、对账证据 |
| `<model>/vm-trim.json` | 监督删卷后对 VM 跑 fstrim 的结果（trimmed / throttled / busy / skipped / failed），不进回执 |
| `volume-reaper.jsonl`（state_root 下） | 派发前回收孤儿审阅卷与容器的记录；删了卷时含一行 `vm_trim` |

无凭据 detached checkout 位于外盘 `/Volumes/AgentStorage/issue1742-deepagents-pilot-20261027/checkouts/external-review/<run-id>/<model>`。每份对象库只保存 base、head、merge-base 的源码树及祖先 commit 元数据，不带无关历史版本的树和 blob。`git merge-base`、完整 PR diff、三端源码和提交元数据可用。其它历史提交的源码不在快照内。Git config、hooks、alternates 和凭据不从源仓复制。

登记 attempt（以有效的 `target.json` 是否存在为准，不以目录是否存在为准，目录建好但 target.json 未写时中断也要重新准入）之前先做总准入：单份快照需要导入对象未压缩大小、head 文件大小再加 256 MiB 余量，乘以 reviewer 数（`len(MODELS)`，当前为 3，按并发同时存在多份计算），与 checkout_root 所在卷的可用空间比较。不够就不登记 attempt、不写任何状态，报出总需求、单份需求和可用字节数。能沿用旧 PASS 时不建快照，跳过准入，并把「登记时判定可沿用」记进 target.json 的 `reuse_planned`；派发时只在它为真时才考虑沿用，届时若已不能沿用就先补做总准入再重审。每位 reviewer 在 prepare 前仍按单份需求复查一次，模型启动前再核对 256 MiB 余量，防止排队期间空间被占用；复查不通过时明确失败，不启动模型。审阅卷占的是 VM 磁盘（Colima 的 `/var/lib/docker`，在 macOS 系统盘的稀疏镜像上），不是 AgentStorage：监督建卷前在一次性容器里读 VM 磁盘可用空间，不够「宿主 checkout 大小 + 2 GiB」（`VM_SPACE_RESERVE`）就不建卷、不启动模型，回执记失败。并发的监督（同一 run 的各位 reviewer、别的 PR 的 run）从读 df 到灌完卷持有同一把跨进程锁（`<checkout_root>/.vm-volume-admission.lock` 上的内核 `flock`，由监督起的一个 `python3` 子进程持有；放锁就是结束这个子进程，监督被 SIGKILL 时管道断开、子进程退出，内核随之释放锁；锁文件从不删除，没有陈旧锁接管），后来者读到的可用空间已扣掉前者的卷，不会两份都按同一个余量通过。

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

`rate_limited`：限流终态时立即关容器，不等 45 分钟超时。终态指 `turn.failed` 带 `exceeded retry limit, last status: 429`、最后一次重连（`Reconnecting... 5/5 (… 429 …)`，n 等于上限）仍是 429，或非零退出时 stderr 里有同一句。中途的 429 重连（如 `1/5`）只是重试：之后 5 分钟（`RATE_LIMIT_STALL_MS`）内没有任何新事件才按 `rate_limited` 关停，有新事件就继续审。2026-11-09 实测：#1920/#1921/#1935 的 opus 在 `1/5` 之后再无输出、干等到超时；#1942 在 `1/5` 之后又跑了约 190 个事件；#1917 以 `turn.failed` 结束。结论规则不变，只是更早失败。review_sweep 看最近 2 个已完结、真派过模型的 run（按 `outcome.json` 写入时间；STALE 与沿用不算），都有 reviewer 记 `rate_limited` 时，自后一个完结起 30 分钟内不派新审查（`launch`、`resume-review`），每轮记一行 `review-sweep {"action": "rate-limit-backoff", ...}`；发布续跑、追平、合入与撤原生 auto-merge 照常。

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
