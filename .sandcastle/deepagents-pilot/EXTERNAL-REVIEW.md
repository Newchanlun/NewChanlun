# #1742：审阅已有 PR 并发布 App 状态

原业务、harvest 或人工创建 PR 后，用此入口审阅整个 PR。原 owner 继续拥有代码、分支和 PR；入口不认领票、不提交、不 push、不改 PR，也不合入 main（合入由分支保护的必需检查 `deepagents/review` 与 `ci-ok` 把关，见 `.sandcastle/docs/graph-engineering.md`「main 的合入」）。

## 部署后审一张 PR

在已部署且 `.sandcastle` 干净的 controller checkout 根目录运行：

```sh
export PYTHONPATH=.sandcastle/approval-signing:.sandcastle/deepagents-pilot
"$VENV/bin/python" -m pilot1742.external_review review-pr \
  --pr <PR号> --private-key <仓库外PEM绝对路径>
```

发布 `deepagents/review` 用哪个 App 由 `IDENTITY_CONFIG` 文件决定（见「换用审查专用 App」），`--private-key` 必须是该 App 的私钥。本文其余命令示例同理。

入口读取固定仓库 `Newchanlun/NewChanlun` 的 PR 身份，接受以 main 为目标的同仓库 open PR，包括 draft 和非 App 作者。fork 返回 `unsupported_head_repository`。

审阅冻结 base、head 和 merge-base，范围为 `merge_base..head` 的完整修改，不只审最后一次提交。对象必须已在当前 controller 的本地对象库；缺失时返回 `needs_source_sync`，由原 owner 按其既有同步授权补齐。入口和 reviewer 都不 fetch。

两位 reviewer 固定请求 `external_review.MODELS` 中的两个模型（常规为 `gpt-6.1-sol`、`claude-opus-5-5`；当前是下节的临时组合 `kimi-k3.1-pro`、`claude-opus-5-5`），各自独立 checkout、进程和新 session，不要求作者自报模型。模型字段记录 launcher 所选路由；实际上游模型身份仍须由独立路由证据确认。

## 指定 Docker context

需要在 Colima 验收和审阅、但全局默认是 OrbStack 时，在启动 controller 的环境中设置 `DOCKER_CONTEXT=colima`，不修改全局默认。该值沿部署准入、监督、容器/卷检查与回收、VM trim 传递；不存在或不可用的显式 context 按原失败路径处理，不重试默认 daemon。未设置时仍由 Docker 使用原默认 context。launchd 托管时，在实际加载的 `com.newchanlun.deepagents-executor.plist` 的 `EnvironmentVariables` 中设置该值；部署验收命令也须显式使用同一 context。

这是宿主进程的定位变量，不进入审阅容器。`DOCKER_HOST`、`DOCKER_CONFIG`、TLS 覆盖和任意 secret env 仍不转发。发现者与核实器的模型均由宿主写入 `launch.json.model`，再由 `codexWorker({model})` 请求。

如需指定调度配置，将 `SANDCASTLE_CONFIG_FILE` 设为配置文件的绝对路径。相对路径或空值会使部署准入拒绝沿用，并使派审在写入 `launch.json` 或启动子进程前报错。准入仍从仓库根目录运行，监督继承调用者的工作目录（例如 `review_sweep` 的子进程目录）；绝对路径确保两边读取同一份配置。

Python 控制器通过 `REVIEW_WORKER_ENV` 向宿主准入和监督进程透传 `SANDCASTLE_MAIN_MODEL` 与 `SANDCASTLE_CONFIG_FILE`，使复核异家族部署验收时使用部署的作者模型，不另跑主模型探针。控制器自己的 `docker_cli` 和 `trim_vm_disk` 仍使用 `DOCKER_ENV`，不接收这两个变量；审阅容器的 `declaredContainerEnv` 白名单也不包含它们。

同一部署的派发、恢复与回收须使用同一 context；旧 run 没有持久化 context 绑定，不能换 daemon 后接管。部署新代码后，部署 owner 必须按新 controller head 重新绑定 Docker 准入，不能沿用旧 controller head 的验收。隔离 fake 测试不代替这一步。

## Codex 额度耗尽时的临时组合

触发条件：CLIProxy 的 Codex/OpenAI 上游没有可用额度，`gpt-6.1-sol` 请求全部失败（2026-11-07 实测 401，唯一账号额度为 0，reset_at=2026-11-11T01:00Z），此时任何新审都无法得到两份 PASS。

当前发现者仍为 `MODELS = ("kimi-k3.1-pro", "claude-opus-5-5")`，分属 moonshot 与 anthropic。`kimi-k3.1-pro` 经同一个 CLIProxyLocal 走 OAuth 直连，CLIProxy 在国内 `kimi@api.kimi.com` 与国际 `kimi-ai@api.kimi.ai` 两个上游间切换，预检两者都认。

POLICY 与模型都进了 `REVIEW_CONTRACT`，换组合后旧组合的 PASS 不能沿用，旧组合的 STALE 也不能 `migrate-stale`，都须在新组合下重审。旧 run 按其登记、裁决和磁盘上的派发槽位核对回执，不补入当前 `MODELS`；退役发现者与核实器留下的派发和 BLOCK 证据仍计入完结与否决判断。核实器模型名取自槽位的 `verifier-` 前缀之后，不取当前配置。

巡检按当前 `POLICY` 和 `REVIEW_CONTRACT` 选取同 head 上最新登记的 run，只用该 run 的裁决和终态记录决定是否完成或续跑。裁决归属、明细、发布回执和终态 journal 必须相符；证据损坏或终态 journal 挂起时，先转人工对账，再考虑进程名额。合法发布、裁决不是 `STALE` 且 base 不变时，巡检记为 `done`。终态 journal 已为 `done` 且回执匹配、但尚未回填 `publication`，或裁决转为带有效发布证据的 `STALE` 时，同 base 续跑一次，只读认领或回填；已耗尽续跑机会则先转人工对账。main 前移后，待认领的旧 base 终态与已发布终态一样：未落后则按新 base 派审；落后时，只允许有效的旧 PASS 追平，已发布的 BLOCK 或 FAILED 仍阻止追平。旧 base 的 PASS 不允许合入。启用自动合入时，派审、计划及双锁内的追平复核均以当次 PR 详情返回的 base 为准。最新未发布终态若绑定旧 base 或已用完续跑机会，保留原 head 转人工对账：不排队、不占队首、不追平。只有旧契约记录时，即使 GitHub 检查全绿也须重新派审。旧 head 或旧契约的裁决损坏不影响派审。

新 attempt 从同 base、同 head 的全部历史（含旧契约）往后编号。派发绑定 head 和 base；续跑另外绑定已登记的 run ID，不创建新 run。巡检子进程和冻结登记入口分别核对预期 SHA。审查与发布续跑共用 `p<PR>-<head>-<base>-a<attempt>-<run-id>.resumes`，旧 base 的标记不占用新 base 的机会。派审和续跑前，巡检检查本地的 base、head 提交和共同祖先，再用 `git diff-tree` 读取树和改动清单，批量确认改动两端的 blob 存在且类型正确。gitlink 不当作 blob 检查。每条本地 Git 命令限时 15 秒，不读取 blob 内容，不生成文本补丁。缺对象时先同步；本地检查超时记 `source-unreadable`，不继续尝试同步。对象未补齐或检查超时时都不写续跑标记。

巡检先核对同 PR 的登记字段与目录键，再按 head 过滤。仓库 ID、PR 号、`attempt` 和 `registered_at_ns` 必须为正整数；分支名和策略版本必须是非空字符串；run ID 按 `parse_run_id` 校验：首位是小写字母或数字，其余只允许小写字母、数字或连字符，总长不超过 41 位。base、head、merge base 和 controller SHA 必须是 40 位小写十六进制。`reuse_planned` 必须是布尔值。`review_contract` 和 `patch_id` 必须采用 `sha256:` 加 64 位小写十六进制的格式；只有旧策略允许空契约，只有非当前分级契约允许空补丁标识。即使 run 尚无裁决，登记损坏也会阻止合入、追平和占据队首。

分配队首前，巡检独立核查登记，即使本地已有在途审查进程。当前契约的最新登记时间并列时，巡检不再派审、不合入、不追平，也不让该 PR 占队首。发布和派核实器时，本 run 与另一同 head run 的登记时间并列即转人工对账；同补丁历史存在并列登记时间时不沿用，退回双审。

落后 PR 先追平，再审新 head。分支保护未启用 strict 或 enforce_admins、缺少必需检查，或审查检查未绑定审查专用 App 时，巡检不合入、不追平，落后 PR 也不占队首。

无论 PR 是否落后，分配队首前，巡检都核对本地登记和当前契约最新 run 的终态。任一终态 journal 为 `pending`、失败或错误 journal 为 `done`，或当前登记、裁决、终态 journal 损坏时，PR 不占队首，也不追平。已有终态写入记录却无法将 `outcome.json` 绑定到该 run 时，同样处理。未发布终态和同 base 待认领终态都保留原 head：即使续跑排队或缺少 Git 对象，计划和双锁内复核也不允许追平。未发布的 `BLOCK` 和 `FAILED` 不占队首；仅同 base、尚可续发且未落后的 `PASS` 可以保留队首资格。远端显示 `pending` 或 `success`、CI 尚未完成或审查正在排队，都不放宽这些条件。

已发送或已发布的裁决只有原裁决为 `PASS` 且状态为 `success` 时才允许追平。`publication` 和 `done` journal 的 `result` 均须含正整数 ID，SHA、状态和描述须匹配登记的 run；两份记录并存时，ID 也须一致。沿用 PASS 的描述还须绑定 `reused_from` 的来源。若 journal 已记为 `reconciled_not_applied` 却仍有 `publication`，须先人工对账。

未发送终态且无 `publication` 时，归属有效的中途 `STALE` 不挡追平。已有的 `verdict`、`stale_from_verdict` 和 `state` 必须有效且相容。`state` 可以缺省，显式 `null` 则视为损坏。若 `STALE` 没有 `stale_from_verdict` 但有 `state`，巡检按状态推断原裁决：`success` 对应 `PASS`，`failure` 对应 `BLOCK`，`error` 对应 `FAILED`。当前分级契约下，原裁决或当前裁决是 `PASS` 或 `BLOCK` 时，须有完整自洽的 `graded_round`。非沿用裁决的分级明细还须与 `reviews` 和 `verifier` 重算的结果一致。未发布的沿用裁决仍须通过沿用证据校验。登记、当前契约裁决或当前契约终态 journal 损坏时，落后的 PR 不追平，也不占队首。

读取绑定 App 的审查状态时，失败或在途的最新同名 check run 优先。若 check run 成功，则保留现有的 commit status（含 ID 和描述），无论该 status 成功或失败。没有 commit status 时，成功的 check run 不能代替合入所需的发布回执。巡检将带时区的有效 ISO 8601 `started_at` 转为 UTC 比较。同一时刻按 ID 取最新。缺失、无时区或无法解析的时间按无开始时间处理。这组记录取最大 ID。如果该记录仍在途或 ID 比按时间选出的记录更新，就优先采用它。

远端 `deepagents/review` 检查失败，或绑定 App 的 `review_status` 为 `failure` 或 `error` 时，PR 不占队首。即使 CI 未完成、检查列表没有审查结果，或同名 check run 已成功，巡检也会在分配队首前核对绑定 App 的 `review_status`。无法核实该 App 的 Bot 身份时，按证据不足处理，不占队首。

上述远端失败状态也阻止追平，包括旧契约的远端失败。落后的 PR 若最新 check run 仍在途，也不占队首、不追平。已发布的本地失败、无法核对的终态记录，以及未发布的沿用裁决与派发或 checkout 证据冲突，同样阻止追平。

自动合入要求远端检查全绿、本地无在途审查，且当前 head、当前契约下最新登记的 run 已发布 PASS。计划和双锁内复核用同一套裁决与发布校验，并要求 PASS 的 base SHA、目标分支和两个仓库 ID 匹配当次 PR 读数。若检查已全绿，但只有旧 base PASS 且重审未开始也未排队，PR 不占队首。匹配本 PR 登记名的路径不是目录时，按登记损坏处理。登记损坏、错放，或最新 run 未完结、非 PASS、证据不可读时，不回退到旧绿灯。

合入与追平使用同一套分级 PASS 校验；旧 base 的已发布 PASS 即使后来改记 `STALE`，追平也照此校验。认领当前契约的非沿用终态时，控制器从保存的 `reviews` 和 `verifier` 重算 PASS 或 BLOCK。工蜂结论缺失或重算结果与 `graded_round` 不一致时，保留 `outcome.json`，转人工对账，不发状态。重算沿用首次回执校验的格式：容器 ID 为 12–64 位小写十六进制，session ID 为 1–100 位 ASCII 字母、数字或连字符。沿用的 PASS 须有自洽的分级裁决和可解析的来源 run ID，并满足 `graded_round.verified == {}`。沿用结果不能含本轮派发证据，判据与续发、终态认领和沿用来源核对相同（见「沿用旧 PASS」）。

计划阶段发现 `allow_auto_merge=true` 或设置读取失败时，巡检本轮不合入、不追平。对于可读的 PR 详情，只有显式 `auto_merge: null` 表示未挂载；缺字段表示状态不明。开放 PR 列表中的 `auto_merge` 对象也算明确的挂载观测，即使详情读取失败或返回未挂载。列表已观测到挂载，或详情初读、分类复读发现已挂载或缺字段时，即使仓库设置先前为 `false`，巡检也取消本轮合入和追平，记录一次 `native-auto-merge-enabled`，撤销该 PR 并复读同轮其他活动 PR。已观测到挂载、缺字段或仓库设置失守后，若后续证据读取超时（包括读取门禁或计划时超时），失败关闭流程不再信任其他活动 PR 的旧分类或未挂载快照，尝试撤销所有尚未撤销的活动 PR。

单张 PR 详情、文件清单或检查遭遇非超时读取错误（例如 HTTP 502），按单 PR 故障隔离：记 `evidence-insufficient`，仅对该 PR 在已挂载或无法确认未挂载时尝试撤销原生 auto-merge。若门禁仍安全，此错误不触发全轮 `native-auto-merge-enabled`，不阻断其他 PR；其他 PR 写入前仍各自在双锁内重核 `allow_auto_merge` 和实时 PR 状态。若本轮门禁已不安全，相关读取错误仍按挂载状态不明处理。

合入和追平前，巡检非阻塞地先取 PR 登记锁，再取发布者共用的 head 状态锁。任一锁被占用就跳过该 PR，下轮再试。持双锁后，巡检先确认没有在途审查，再重读分支保护、`allow_auto_merge` 和审查 App 绑定。strict 或 enforce_admins 关闭、必需检查缺失，或审查 App 绑定不符时，巡检取消写入。分支保护读取失败、仓库设置无法确认或 `allow_auto_merge` 已打开时，巡检按证据不足处理，并尝试撤掉当前 PR 的原生 auto-merge，即使计划时未挂。

复核发现 `allow_auto_merge=true` 或设置读取出错时，巡检取消本轮剩余的合入与追平。即使刚读到 `allow_auto_merge=false`，若随后的实时 PR 已挂载原生 auto-merge 或挂载状态不明，也按仓库设置失去保证处理。巡检记录 `native-auto-merge-enabled` 并尝试撤销当前 PR，然后复读同轮所有其他活动 PR，包括人工确认类和先前已撤销的 PR。对先前已撤销的 PR，只有复读明确确认仍未挂载才不再撤销。对其余 PR，计划或复读任一次发现已挂载或挂载状态不明，巡检就尝试撤销。复读超时时，失败关闭流程把该 PR 和尚未复读的活动 PR 都视为挂载状态不明，也重试其中先前撤销过的 PR。

双锁内重读分支保护或 `allow_auto_merge` 超时时，巡检先尝试撤销当前 PR 的原生 auto-merge，并作废计划阶段的分类和挂载状态。失败关闭流程随后尝试撤销其余活动 PR，不沿用先前的撤销结果。

任何撤销请求超时后，巡检记录超时并立即停止本轮写入，不重试该 PR，也不再撤其他 PR。剩余 PR 留到下轮处理。

读文件清单前后，巡检核对 PR 仍是同仓、同 head、指向 `main`，且 base SHA 与初读一致。只有 `draft=false` 才确认 PR 不是草稿；计划和写入前均适用。PR 关闭、无法确认不是草稿或目标漂移时，巡检记 `head-moved`、不采用该清单。若已挂原生 auto-merge 或挂载状态不明，巡检尝试撤销。

写入门仍满足时，巡检在双锁内重读绑定检查、`review_status` 和 PR。实时 PR 须仍开放、不是草稿，目标分支须为 `main`。源仓库和目标仓库的 ID、base SHA 及 head SHA 均须与计划一致。目标或可合入状态漂移时，巡检取消写入，并在已挂原生 auto-merge 或挂载状态不明时尝试撤销。读不到实时 PR 时，巡检同样取消写入，并按挂载状态不明处理。

- 合入要求 `mergeable_state` 为 `clean` 或 `unstable`。`MERGE_CHECKS` 中的 `deepagents/review`、`ci-ok` 和 `DevSkim` 均须为 `success`。审查 App 的状态明细须与本地当前契约的 PASS 一致，且该 PASS 的冻结目标须匹配实时 PR 的目标分支、base SHA 和两个仓库 ID。即使分支保护不要求 `DevSkim`，它仍须通过。
- 追平要求 `mergeable_state=behind`。绑定检查、`review_status`、本地登记和终态 journal 均不得触发上述追平限制。

巡检在计划阶段、持双锁后读远端之前、发出写请求之前都检查在途审查。先从进程表查同 head 已登记 run 下的独立监督，再查磁盘派发痕迹和 `outcome.json` 记载的派发槽位。即使槽位目录已丢失，监督命令仍在运行时也会被发现。已派发槽位若缺回执，只能靠确认绑定 PID 全部退出放行。若 `receipt.json` 存在但损坏、缺少派发绑定、身份不符或尚未到终态，即使 PID 全部退出也不放行，续发和派发收尾也将该槽位视为未完成。

巡检按 run ID 在同 PR 历史上查找沿用来源。来源必须唯一、属于不同 head，是未迁移、未沿用的双 PASS，并与当前 run 的补丁、策略、契约和 controller 一致。来源只允许当前两位发现者的槽位，须有绑定的终态回执。巡检与正式沿用共用来源的发布校验：唯一已发送的终态须是 `success`，其 `status-success.json` 须为 `done`，且回执与 `outcome.json` 中的发布记录相符。来源不满足这些条件、仍有活动监督或当前契约的最新裁决不可读或与登记不符时，不合入、不追平，也不让该 PR 占队首。其他已被取代的裁决损坏时，巡检不把该 run 当作已结案，但也不单凭损坏阻止写入。巡检仍检查这些 run 的活动进程、符号链接、派发身份和回执。已结案且槽位有有效终态回执时，旧 PID 被无关进程复用不阻止写入；改记为 STALE 且保留 `stale_from_verdict` 时同样判断。每次读取进程表限时 15 秒。派发排序先查本地登记。当前 head 已登记，或没有同策略、同契约的跨 head 历史裁决时，不执行 Git 命令。其余 PR 使用本轮起始的进程表快照和限时的 Git 元数据检查筛选沿用候选；完整补丁解析及工蜂证据重验由审查子进程执行。双锁内读取失败记为 `evidence-insufficient`，停止本轮后续合入和追平，按失败关闭规则处理原生 auto-merge。

即使还没有 `target.json`，巡检也按进程参数识别 `run-review`、`review-pr` 和 `migrate-stale`。巡检按空白切分 `ps` 展平的命令行，先定位审查模块和子命令。模块名可单独写在 `-m` 后，也可紧连写成 `-m<模块>`，或与其他 Python 短选项合写，如 `-um<模块>`。找到子命令后，巡检逐词提取 `--pr N` 和 `--pr=N` 的 ASCII 正整数候选，不把路径中的引号当作分隔符，不在 `--` 处截断，也不跳过看起来像其他选项的词。即使路径贡献了额外候选，也把所有候选 PR 视为在途。CLI 仍独立校验参数，包括 `--pr` 和 `--attempt`。并发上限按进程计数，一个进程只占一个名额。

合入前须核对远端 commit status 的 ID、SHA、状态和描述与 `publication` 一致。若同 run 的 `status-failure.json` 或 `status-error.json` 为 `pending` 或 `done`，则不合入。存在 `status-success.json` 时，该记录须为 `done`，其 `result` 须与 `publication` 一致。没有 success journal 的历史记录仍按本地发布记录和远端状态核对；任何终态 journal 损坏或为符号链接时，都不合入。远端绿灯失配且没有在途或排队的新审时，即使本地已记 `done`，该 PR 也让出队首。

kimi 不带 `--output-schema`（#1968）。带 schema 时它把开场白（「我先读 diff」）当成终答，零工具调用就结束回合；PR #1966 上实测带 schema 3/3 零调用，不带 schema、提示词要求只输出 JSON 时 3/3 执行 9–17 条只读命令并给出可解析的结论。名单统一在 `../codex-child.ts` 的 `PROMPT_JSON_MODELS`（`external-review-worker.mts` 保留再导出），包含 `kimi-k3.1-pro` 和 `grok-4.7`。对表内模型，宿主和 Boat 工蜂在提示词末尾追加 `workerOutputInstruction`，独审监督追加 `PROMPT_JSON_INSTRUCTION`；独审回执的 `output_contract` 记 `prompt` 或 `schema`。opus 照旧带 schema。最终消息若整段恰好是一个 ```json（或无语言标注）围栏，先剥掉围栏再解析，TS（`unwrapJsonFence`）与 Python（`unwrap_json_fence`）同一规则；围栏外有其他文字、有多个围栏或 text 不是字符串，仍记 FAILED（fail closed）。

部署：Sandcastle 主模型另行切换，设 `SANDCASTLE_MAIN_MODEL=kimi-k3.1-pro`。审查员派发不依赖主模型取值，`.sandcastle/codex-child.ts` 的 `EXTERNAL_REVIEW_MODELS` 总在 `ALLOWED_MODELS` 里。部署后照常先跑 `review_preflight.py`，它探测的就是当前两位。

到期条件：Codex 上游恢复（`gpt-6.1-sol` 预检的 `route` 与 `roundtrip` 都通过）后换回常规组合。改这三处，保持一致（测试核对）：

- `pilot1742/external_review.py`：`MODELS = ("gpt-6.1-sol", "claude-opus-5-5")`；模型变更已由 `REVIEW_CONTRACT` 区分，不退回旧策略；
- `review_preflight.py`：`MODELS` 同上；
- `../codex-child.ts`：`EXTERNAL_REVIEW_MODELS = ["gpt-6.1-sol", "claude-opus-5-5"]`。

同时改回测试里写死的临时组合（`tests/test_external_review.py` 的 `test_fallback_pair_*`、`tests/test_review_preflight.py` 的 `KIMI`/`OFFICIAL`、`../codex-child.test.ts` 的审查员用例）。换回同样会改变合同：本组合下的 PASS 不沿用，本组合的 STALE 不迁移。

## Slice 3A：只阻断核实成立的重要发现

两位发现者并发审阅，区分 `重要`（本 PR 引入的实质缺陷）、`细节` 和 `原本就有`。没有重要发现则直接 `PASS`；有则合并去重，交给 `grok-4.7` 核实，至少一条成立才 `BLOCK`。裁决要求各工蜂的 `container_id`、`session_id` 分别存在且互不相同。容器 ID 比较忽略大小写；一个 ID 是另一个 ID 的前缀时，按同一容器处理。发现者或核实器违反独立性要求时，整轮记 `FAILED` 并发布 `error`。策略 `external-pr-v2-verified` 将模型与两份提示词纳入合同，发现者名单和 App 权限不变。

只有未派核实器、也未派当前发现者组合之外槽位的双 PASS 才可沿用。来源的 `verifier` 须为 `null`，归一化后的 `graded_round.verified` 须为空对象。控制器先核对该 PR 的全部登记，包括仓库、PR 号、实际目录和登记时间。`policy_version` 和 `run_id` 须为非空字符串，`attempt` 须为正整数。`review_contract` 须为 `sha256:` 后跟 64 位小写十六进制字符；只有旧策略可以缺省或留空。登记损坏或错放时重新双审，不回退到更早的 PASS。

登记有效后，控制器按 head 与补丁身份筛选。每份历史登记的补丁身份都用冻结的 merge-base SHA 和 head SHA 重算，只有证实是不同补丁才跳过。已登记的 `patch_id` 与重算值不同或无法重算时，直接退回双审。未登记 `patch_id` 的旧 run 若无法重算，按同补丁核对。

`outcome.json` 的 `run_id` 和 `target` 须与实际 run 目录的 `target.json` 一致。比较时按冻结目标的默认值解释历史记录省略的 `review_contract`、`patch_id` 与 `reuse_planned`，不接受额外字段或值不符。控制器从来源目录重算双 PASS，复核容器和 session 的独立性，并核对原始证据与 `worker_digests` 一致。部署准入读取同一 run 目录中绑定冻结目标和模型槽位的回执，核对镜像和隔离合同。

和两位 `MODELS` 发现者使用同一口径：控制器按 `domain.MODEL_FAMILY` 静态校验配置中请求派发的 `grok-4.7` 与两位发现者异家族。`external-review-worker.mts` 回执不记录代理的实际路由，当前 `review_preflight.py` 只探测两位发现者，尚未覆盖核实器。CLIProxyLocal 的上游路由映射属宿主受信边界，由部署负责人在启用前核实。核实器自动路由预检与代理封签回执留待后续切片（见 [#2280](https://github.com/Newchanlun/NewChanlun/pull/2280)）。

发现者和核实器共用 #1968 的 `reads_candidate_patch`。工蜂须成功执行指向冻结候选的只读 `git diff` 或 `git show`，且日志中须有真实补丁行。取证门拦截零调用编造与外部 diff 或 textconv 伪造，不从自然语言发现静态判断单条发现涉及的文件是否已读。执行层的专用补丁读取工具见 #1971。核实器在独立只读容器和冻结 checkout 内，按提示词先读全量 diff，再逐条核对源码，遇截断按文件补读。宿主直接从源仓对象库用 `git diff --no-ext-diff --no-textconv` 取冻结补丁，不检出候选，也不从候选提交提取并载入 `.gitattributes`。

核实器对照冻结的 `merge_base` 与 `head`，确认失效场景真实、由本 PR 引入且属重要级别，才判「成立」。首次派发前检查 PR 漂移与 attempt 取代；快照就绪后持 PR 锁复核冻结目标与 attempt 取代关系，再登记 `launch.json`。派发前遇漂移或取代则保留两位发现者明细、记 `STALE`，不启动核实器。当前登记时间无效、同 head 的其他登记损坏，或同 PR 登记不可读而无法确认归属时，暂停派发和终态发布，留待人工对账，不记 `STALE`。接管 head 发布权前，按独审或执行器各自的记录格式核对原发布者，两种登记时间都须为正整数。

发现者和核实器共用派发判据。槽位中有 `launch.json`、`process.json`、`receipt.json`、`events.jsonl`、`session.jsonl`、`supervisor.json`、`supervisor.lock` 或 `supervisor.log`，即视为已派发。悬空符号链接也算痕迹，不算有效证据。已派发的槽位只收养，不重新准备 checkout、写 launch 或启动监督。若缺少 `launch.json`，先收养至终态，再把该工蜂记为 `FAILED`，原回执保留。核实器已派发时，续跑也不补派发现者。

FIFO、符号链接和损坏的 `receipt.json` 都不算回执。监督进程仍在运行时，控制器继续等，不汇总、不发 `error`。确认进程退出后，若回执路径不存在，控制器补记失败；若路径存在但回执无效，则保留现场，由工蜂校验拒绝。

卷和容器回收（`reap_review_volumes`）与 checkout 回收共用已绑定 PID 和身份核验。已登记派发后，没有可核验的已绑定 PID 就保留 checkout，不补删卷。只有终态回执是 `SupervisorNotStarted` 且 `process.json`、`supervisor.json` 均不存在时，才可按未启动回收 checkout。

回收卷和容器前，控制器确认 `target.json` 满足登记契约，仓库 ID 为 `REPOSITORY_ID`，PR 号与 `registered_at_ns` 为正整数，且目录名与目标的键一致。登记无效或没有绑定 PID 时，记 `supervisor_state_unknown` 并保留资源。登记有效且所有已绑定 PID 均退出时，才可回收。

已存在的 `launch.json` 或 `process.json` 不可读、缺少有效派发 ID，或 `process.json` 缺少正整数 PID 时，视为派发身份冲突，而非记录不存在。即使其他 PID 已退出且回执显示容器已关闭，也保留 checkout、容器和卷。

`outcome.json` 的 `worker_digests` 绑定校验实际读取的 `launch.json`、`receipt.json`、`events.jsonl` 和 `session.jsonl` 原始字节 SHA-256；校验与摘要读取只接受常规文件，并使用 `O_NOFOLLOW | O_NONBLOCK`。正常续跑时，当前策略合同不符则记 `STALE`，不派发新审，也不续发未发送的终态。续发、`STALE` 恢复和跨部署迁移均独立扫描 `status-{success,failure,error}` 三种终态 journal。只有一条为 `pending` 或 `done` 时，控制器只读认领，不覆盖远端状态。有多条发送记录、缺少对应的 `outcome.json`，或分级裁决与 journal 冲突时，转人工对账。

终态 journal 缺失时，`StatusPublisher` 仍查冻结 head 上的 `deepagents/review` 状态。认领时先按状态名、冻结 head 和本 App 的 Bot 账号筛选，再取最新一条。同名状态由其他 App 或普通用户发布时，不会遮蔽本 App 的终态。执行器恢复交付时则用 `latest_status()` 查询全来源的最新同名状态，读到 `failure` 即停止交付。认领终态还须核对本 run 及冻结 base 和 head。

远端状态和描述匹配、且 ID 为正整数时，控制器可只读认领终态，即使 `outcome.json` 没有 `publication`。有 `done` journal 时，远端 ID、SHA、状态和描述须与 journal 的 `result` 一致；缺少 `result` 或同描述但 ID 不同时，转人工对账。已有 `publication` 时也要核对这四项，包括 journal 缺失时；`publication: null`、其他非对象值或无效的 `reused_from` 都须人工对账，不能按缺失处理并重验。核对在 journal 从 `pending` 更新为 `done` 前完成。终态失配或读不到对应终态时，保留原 journal 和 `outcome.json`，不重发。

发布状态前，控制器持同 head 的状态锁探查远端。即使本地只有 `target.json`，远端已有本 run 的终态也不写回 `pending`、不接管发布权、不派工。远端状态已绑定本 run 但缺少有效正整数 ID 时，停止写入、保留原 journal，等待人工对账。续发、`STALE` 恢复、跨部署迁移和直接发布都拒绝认领或覆盖与本地 `reconciled_not_applied` 冲突的终态，保留对账记录并等人工处理。

只对未发送或已对账确认未生效的终态重验工蜂证据。续发、`STALE` 恢复和跨部署迁移先确认已派发工蜂的监督都已退出。控制器同时查磁盘和 `outcome.json` 记录的工蜂槽位：已派发槽位整目录丢失时，缺少回执和绑定 PID，保留原裁决并转人工对账。监督仍存活、进程表不可读或派发身份冲突时也不补发。

跨部署迁移在重验前还会核对发现者的派发提示词。重验从已绑定的回执重算裁决，核对 `verdict`、`state`、`graded_round` 和 `worker_digests`。首次汇总或续发重验时证据不符，记 `FAILED`、发布 `error` 并省略摘要；恢复时重验不符则保留 `STALE`，不补发。

宿主先登记 `launch.json`，再以 `O_NOFOLLOW | O_NONBLOCK` 打开 `supervisor.log`，确认是常规文件后启动监督。未能写入派发记录时不创建监督日志，可用同一 attempt 重跑。打开日志或启动监督失败时，写入绑定本次派发的 `SupervisorNotStarted` 回执，走同一终态校验。已留派发痕迹却无法确认终态时保留现场待对账。

收养读到终态回执后，控制器等监督退出再清理 checkout。命令行仍匹配本工蜂时继续等 VM 磁盘回收。已登记的 PID 仍活跃、命令行连续 90 秒不匹配，或进程表不可读时，退出等待并转人工对账。宿主确认退出后补记的回执不重复等待。核实器轮询异常时，有可读回执才重验；已派发但没有可读回执时留待收养。清理失败不覆盖已校验的结论。入口只在准备派发发现者时检查一次额度，同轮核实不重复准入。跨轮历史、增量 diff 和四轮收敛留给 Slice 3B；PR 评论与巡检增强留给 Slice 4。

## 启用前完成部署验收

此入口要求当前部署代码 head 已有正式 accepted Docker 记录。代码、镜像或合同改变后旧记录不再适用；不借用旧受控验收行，也不回退宿主执行。

部署 owner 须完成当前 head 的真实验收：

- 核对本机 CLIProxyLocal 配置与受控验收期间的上游路由日志，确认 `grok-4.7` 请求实际送到与两位 `MODELS` 发现者均不同的上游家族。
- 实际运行两位发现者，用有重要发现的受控 PR 验证 `grok-4.7` 的条件派发。确认各工蜂的 session 互异，并保存事件与 `turn.completed`。
- 实际容器镜像 Id、挂载、env 符合合同；源码和 Git 写入拒绝，非秘密宿主 canary 读取和宿主状态目录写入拒绝。
- 一个非执行器拥有的 PR 走通双 PASS、同 head 的 App success 和读回。
- 在隔离临时分支验证普通用户同名 success 不能满足 App 来源绑定，App 正控及新 head 负控成立。

main 的 D5 检查启用由主控另行执行，保留已有保护。所需来源绑定为 `deepagents/review` 与发布它的 App id（缺省 `5486877`；换用审查专用 App 后为该 App 的 id，见下节），并保留 strict、enforce_admins；本 CLI 不修改 branch protection。首版仅接 main 目标，临时目标分支的来源测试需要主控独立受控测试工具。

## 换用审查专用 App

缺省时入口用执行器同一个 App（`newchanlun-deepagents-1742`，app_id `5486877`，installation `179444545`）发布 `deepagents/review`，执行器因此也持有能写这个必需状态的身份。审查专用 App `newchanlun-review-gate` 只给审查入口用，安装权限恰为 `TOKEN_PERMISSIONS`：metadata/read、contents/read、pull_requests/read、statuses/write。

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
2. 先让在途 run 收尾：`status` 里没有 pending 的状态写，也没有在跑的 reviewer（手动的和 sweep 派的都算）。原因是读回认领按发布者 bot 匹配 `creator.login`，切换后旧 App 发过的状态不再算本入口发的；在途写要么先完成，要么在切换后用 `reconcile` 按事实登记。切换期间先停掉 `review_sweep` 循环（或 `executor serve --review-sweep`），免得它在文件和私钥换好之前派出审查。
3. 把所有审查入口的 `--private-key` 换成审查 App 私钥：手动 `review-pr`、`migrate-stale`，以及 `review_sweep --private-key`（它只把这个路径原样转给审查子进程）。`executor serve --review-sweep` 用单独的 `--review-private-key`（不复用执行器的 `--private-key`）；身份文件存在而没给它时 serve 以退出码 2 失败关闭。serve 的 sweep 与独立 `review_sweep` 循环不要同时跑（共用 `sweep/*.launched` 标记）。
4. 把上面的 JSON 写到 `IDENTITY_CONFIG` 路径。从这一刻起，所有审查入口都用审查 App。
5. 选一张非执行器拥有的 PR 审一次：

   ```sh
   "$VENV/bin/python" -m pilot1742.external_review review-pr \
     --pr <PR号> --private-key <审查App私钥绝对路径>
   ```

   入口先核验身份再做任何事：app_id、slug、installation、仓库范围或权限集任一不符即退出码 2，不发状态。成功后在该 head 上读回 `deepagents/review`，`creator.login` 应为 `newchanlun-review-gate[bot]`。然后重启 `review_sweep` 循环，确认它派出的下一次审查发出的状态也是这个 bot。
6. HOST 部署完成、并用新 App 发出至少一个真实状态之后，再由主控把 main 必需检查 `deepagents/review` 的来源 App 改为 `5664795`。顺序不能反：先改保护会让所有 PR 都卡在这项检查上。改的时候保留 strict 与 enforce_admins。改完后执行器 App 写的 `deepagents/review`（包括 `publish_candidate` 写的）不再满足必需检查，这正是切换的目的。改 branch protection 不由本 CLI 做。

已沿用、已发布的旧 PASS 记录仍在本地历史里；同补丁新 head 沿用时以新 App 在新 head 上发布，不读旧状态的发布者。

回退：删掉 `IDENTITY_CONFIG` 文件，审查入口的 `--private-key` 换回执行器私钥，并把必需检查来源改回 `5486877`。

## 看结果与恢复

先写 `pending`，单轮裁决的 `PASS`、`BLOCK`、`FAILED` 分别发布 `success`、`failure`、`error`。工蜂的 `events.jsonl` 里没有一条成功完成（`status=completed`、`exit_code=0`）、且读取了冻结候选补丁的 `command_execution` 时，它的 PASS、BLOCK 或 VERIFIED 不采信，记 FAILED，整轮写 `error`，reason 写明未读取冻结候选补丁（#1968，适用于所有模型）。「读取了候选补丁」由 `pilot1742/patch_read.py` 判定：把 Codex 记录的 `/bin/bash -lc '<脚本>'` 按 bash 语法静态切开（不执行），引号、注释、heredoc 正文和 `$(...)` 按 shell 含义处理，`NAME=<值>` 赋值按执行顺序代回之后的 `$NAME`（同名取最后一次，单引号里、子 shell 和多段管道里的赋值不算，`H=x git diff $H` 的前缀赋值不影响本命令）。须有一个简单命令同时满足四条。一，命令本身就是 git：去掉 `do`/`then`/`else`/`{`/`time` 和 `NAME=val` 前缀后第一个词是 `git`，之后只有全局选项 `-C <dir>`、`-c <k=v>`（只认不改输出的 `core.quotePath`、`core.hooksPath`、`core.excludesFile`）、`--no-pager`/`-P`、`--git-dir`、`--work-tree`，紧跟子命令 `diff` 或 `show`；`echo`/`printf`/`rg` 的参数、注释、heredoc 正文里的 git diff 字样，以及 `git diff-tree`、`bash -c "git diff …"` 都不算。二，按 git 2.50 的实际输出规则会输出补丁：`diff` 的一侧是冻结 head（7 位以上前缀，或 `HEAD`，审阅 checkout 已证实停在 head 且干净）、另一侧是 merge-base、base 或 head 的祖先写法，只给一个提交时另一侧是工作区（所以 `git diff <merge-base>` 算，`git diff <head>`、`<head>..<head>` 不算），`--` 之前不能有认不出的提交或求不出值的参数；`show` 的位置参数全是 head 的提交、`<merge-base>..<head>` 这类以 head 结尾的范围，或全是 `<head>:<path>` 文件内容（混进别的提交或 blob 不算）；`--stat`、`--numstat`、`--shortstat`、`--dirstat`、`--summary`、`--raw` 去掉默认补丁（后跟 `-p` 恢复），`-s`/`--no-patch` 清空之前的格式，`--name-only`、`--name-status`、`--check`、`--output=` 和 diff 的 `--quiet`、`--exit-code` 不出补丁，show 的 `-q` 等同统计类；`--oneline` 和命名格式（`--pretty=fuller` 等）不影响 show 输出补丁；`--format=<格式串>`、`--pretty=format:…`/`tformat:…` 和 `--line-prefix` 会让 git 印出审查员自己写的文字，不算（#1969 正式审查 01a6038a kimi BLOCK：`git show --format='+<改动行>' <head> -- <未改路径>`）。别的 `-c`（`diff.external`、`diff.<驱动>.textconv`、`core.pager`、`format.pretty` 等）都能换掉 git 的输出，不算，所以 `-c diff.external=… diff --no-ext-diff --ext-diff` 这种后项覆盖前项的写法也不算（同一轮 kimi BLOCK）。三，输出进了日志：本命令的 stdout 没有重定向到 `/dev/null`、关闭或写进文件。四，整条命令只有这一条 git 和不输出、不改写输出的段，因为 `aggregated_output` 是整条命令的输出，别的段印出的改动行与 git 印出的分不开（#1969 正式审查 kimi BLOCK：`git diff <mb> <head> -- nope; printf '%s\n' '+<改动行>'`，git 没输出，证据来自 printf）。git 之前只能有 `NAME=val`、`export NAME[=val]`、`cd /review`（审阅 checkout 的只读挂载点，本就是 cwd），用 `&&`、`;` 或换行接上；git 之后只能是经管道串联的纯过滤器，管道就是脚本结尾：`nl`（`-ba`、`-bt`、`-w N`、`-n ln|rn|rz`）、`sed -n '<N>[,<M>|$]p[;…]'`、`head`/`tail`（`-n`/`-c` 非零计数）、`cat`（只带选项，无文件）、`grep`（`-nivEFwxah`，不认 `-c` 计数和 `-o` 只印匹配片段，两者输出的都不是 git 的整行（同一轮 kimi BLOCK：`| grep -c .` 印出 `0`）；`-A/-B/-C/-m N`、`-e <模式>` 或一个模式，无文件、无 `-q`、无 `--label`）；过滤器只能重定向 stderr，不能从文件或 here-string 读入。唯一的复合形式（#2022，PR #2018 run 45a4c22b opus 的 `git diff <mb> <head>; git show --no-patch --format='%H%n%an%n%B' <head>` 因此被误判未读、两份 PASS 整轮记 `error`）：前一段是整个 PR 的 diff，即下文所说「左 merge-base、右 head」的形状，不带 pathspec，不接管道，没有任何重定向（连 `2>/dev/null` 也不行），全局选项只许上面白名单里的 `-c`（不许 `-C`、`--git-dir`、`--work-tree`、`--no-pager` 等），选项只许 `_PLAIN_DIFF`：`--no-ext-diff`、`--no-textconv`、`--no-color`、`--color=never`、`-U<n>`、`--unified=<n>`、`-p`、`-u`、`--patch`；之后用 `;`、`&&` 或换行接一条或几条后一段，每条都须是严格白名单：`git show` 或 `git log`，不带全局选项、重定向和管道，选项只有 `-s`/`--no-patch`（至少一个）和恰好一个 `--format=<格式串>` 或 `--pretty=[t]format:<格式串>`，格式串只由 `%H %h %T %t %P %p %s %b %B %n %%`、`%a`/`%c` 加 `n e d I i` 这些占位符和空格、冒号等分隔符拼成，位置参数只能是 head、merge-base、base 本身；别的选项（`--binary` 隐含 `--patch`，`--show-linear-break=<文字>` 印审查员写的字，以及 `-p`、`--stat`、`--name-only`、`-1`、`-c` 覆盖、祖先、范围、blob）一律整条不认（#2022 首轮 opus BLOCK：后一段按黑名单放行时未知选项默认通过）。这时证据只在输出开头那段合 git diff 格式的行里找（从第一行 `diff --git` 起按文件头、扩展头、`@@` 行数走完的 hunk 往下读，碰到第一行不合格式就停）。PR 非空，前一段成功时真实补丁必定排在最前；前一段带 pathspec、重定向或全局选项时它可能什么都不印或悄悄失败，开头就成了后一段 `%B` 印出的提交说明（#2022 首轮与第二轮 kimi BLOCK：`git diff <mb> <head> -- nope; git show --no-patch --format=%B <head>`，`git --git-dir=/nonexistent diff <mb> <head> 2>/dev/null; git show -s --format=%B <head>`），所以这些都不认。出现别的命令（`echo`、`printf`、`cat <文件>`、`tee`、`python3`、`wc`、`less`、另一条 git、`for` 循环、`if`、末尾 `true` 等）、命令替换 `$(…)`、`$'…'` 与 `$"…"`（前者解码 `\n` 等转义，后者按语言环境翻译；全部 9999 条真实命令里只有 5 条这样写，没有一条是合格读取，其中一条是 opus 演示绕过本身）、含换行或其他行终止符（`\r`、U+2028、U+2029、U+0085、`\v`、`\f`、`\x1c`–`\x1e`）的参数（git 与过滤器的报错会原样带出参数；#1969 正式审查 01a6038a opus BLOCK：`git show <head>:$'x\n+<改动行>\n' | cat`，以及单引号里直接放 U+2028），或设了 `GIT_*`（`GIT_PAGER` 除外）、`PATH`、`IFS`、`CDPATH`、`HOME`、`XDG_CONFIG_HOME`，整条命令不算；`git` 须写成 `git` 或 `/usr/bin/git`。命令文本只说明脚本打算输出补丁，所以还要看这条事件实际记录的输出（Codex `aggregated_output`；约 1 MiB 处截断、保留前部，按留下的部分判定；字段缺失按空输出）：其中须有一行是冻结补丁的真实内容。controller 自己用 `git diff --no-ext-diff --no-textconv -U0 <merge_base> <head>` 取补丁（不执行审查员的命令），取改动行（`+`/`-` 之后）里至少 12 个字符的作证据，没有这样的行就取全部非空改动行，纯二进制或改名补丁取 `diff --git` 头；输出只按 `\n`（及 `\r\n`）切行，不用 `str.splitlines`，含上述其他行终止符的行不当证据（补丁里这样的改动行也不取作证据；仓库里确有含 U+2028 的文件，所以只排除这些行，不整条拒绝）；输出行去掉首尾空白、`nl -ba`/`cat -n`/`grep -n` 的行号前缀和 diff 的 `+`/`-` 标记后与之比对，所以 `git show <head>:<path> | nl -ba | sed -n …` 读到改过的文件也算。证据按文件存，出处须与命令读的对象一致（#1969 正式审查 bb8aa92e opus BLOCK：不分文件时，`git show HEAD:<本 PR 没改的模块>` 里的 `from __future__ import annotations` 与本 PR 某个新文件的首行相同，就被当成读到了补丁；该 PR 的 820 行证据在 `pilot1742/` 16 个没改的 .py 里命中了 14 个）。`<head>:<path>` 的 path 须是本 PR 改动的文件（`./` 开头按 `/review` 根解析，带 `-C` 时不认），证据只取这些文件在 head 上加进来的行（只删了行的文件，读 head 上的内容不算）；diff 恰好是「左 merge-base、右 head」（`<mb> <head>`、`<mb>..<head>`、`<mb>...<head>`、`<base>...<head>`，区间两侧都写出，或 `<mb>` 对工作区）时，输出全出自冻结补丁，任一文件的证据都算；反向（`<head> <mb>`）、`HEAD...`、`@...`、`...<mb>` 不算整份补丁（#2022 第三轮 opus BLOCK），按下面的其余 diff 处理；其余的 diff（`<head>~1 <head>`、`<base> <head>` 等）和 show 提交、范围，输出里可能有本 PR 没改的文件，只认跟在冻结补丁某个文件的 `diff --git` 头（与 controller 侧逐字相同）之后、属于该文件的证据。只有 `diff --git`、`@@` 头不够：textconv 保留这两种头而把内容换掉（git 2.50 实测 `-c diff.t.textconv='echo X'` 输出 `+X /tmp/git-blob-…`）。这样，`if false; then git diff …; fi`、`exec >/dev/null` 或 `export GIT_EXTERNAL_DIFF=true` 之后的 git、写进文件后只 `echo`/`wc` 文件名、外部 diff、textconv、`-- <未改路径>` 的空输出、`git show <head>:<未改文件或不存在的路径>`、输出没进日志，都不算读取（#1969 正式审查 kimi BLOCK 四条与 #1971）。提示词（`external_review.PROMPT`）要求审查员先单独执行一条 `git diff --no-ext-diff --no-textconv <merge_base> <head>`：命令里不接 `&&`、`;`、`|`，前后不串 `cat`、`printf`、`echo`、`--stat`、`--check` 等，别的信息另起命令；这样写出的命令满足上述规则，`git show <head>:<path>` 也满足。要求单独执行是因为 kimi 常把 diff 串在别的命令里（`cat SKILL.md && printf '--- DIFF ---' && git diff …`、`… && git diff --check`、`git diff --stat && …`），规则不认，整轮记 `error`，11-09 至 11-10 白丢十几轮；放宽规则的 #2047、#2037 每次都开出新的绕过口子，已暂停，所以只改提示词、判定规则不变。真实运行核对（2026-11-08，全部 235 位有回执的审查员目录：130 PASS、86 BLOCK、19 无结论）：上一版规则下有合格读取的 129 PASS、85 BLOCK，本规则下 120 PASS、82 BLOCK 仍有；合格命令从 3150 条降到 2023 条。清零的 13 位（opus 5 PASS、2 BLOCK、1 无结论，kimi 4 PASS、1 BLOCK，在 #1902、#1908、#1936、#1945、#1954、#1960、#1966、#1974）都只在混了 `printf`/`echo` 标题、`git log`、`python3`、第二条 git 的命令里读过补丁，加 `cut`/`sort`/`uniq` 一个也救不回来，当时裁定白名单不扩、这种写法记 FAILED（该裁定已由 #2022 部分取代：整个 PR 的 diff 之后接严格白名单里的 `git show`/`git log` 现在算读取，规则见上；`printf`/`echo`/`python3`/别的 git 读取仍然不算）；不认 `cd /review` 会清零 116 位（全部 opus），所以认它。#1969 正式审查（01a6038a）之后的收紧（`$'…'`/`$"…"`、行终止符、格式串与 `--line-prefix`、`-c` 白名单、grep `-c`/`-o`）重放全部 245 位有回执的审查员目录（2026-11-08）：合格命令前后都是 2067 条，没有审查员被清零。按文件存证据之后重放全部 270 位有回执的审查员目录（2026-11-08，比上一版只收紧、没有新放行的命令）：合格命令从 2311 条降到 2161 条，少掉的 150 条里 136 条是 `git show <head>:<本 PR 没改的文件>`，14 条读的是改动文件、但截出的那段里没有该文件加进来的行；有合格读取的审查员从 245 位降到 244 位，清零的一位（#1954 opus）全程只 `git show` 过一个本 PR 没改的文档，正是这道门要拦的情形。放开上面的复合形式之后（#2022，2026-11-09）重放全部 300 个 run 目录、19740 条成功命令：与 main 相比新认 4 条、新拒 0 条，新认的全是 `cd /review && git diff --no-ext-diff --no-textconv <mb> <head>; git show --no-patch|-s --format='%H%n%an%n%B' <head>`（#1960、#1966 a2、#1976、#2018 的 opus），有合格读取的审查员多出 3 位。

防护边界（威胁模型）：这道门防的是审查员没读补丁就给结论，包括零工具、只读无关文件、空输出、输出被丢掉或吞掉、同一条命令里别的段拼出伪造改动行这类无意或低成本的情形。它不是沙箱，不对抗刻意构造 shell 去骗过静态词法分析的审查员，例如 `GIT_PAGER` 在开了 PTY 时换掉输出；完整防御要在执行层隔离（审查容器只读 home、专用的补丁读取工具），记在 #1971。后续审查按这个边界判断：审查员顺手写出的命令就会碰到的漏洞是阻断；只有存心伪造才写得出的写法记进 #1971，不阻断本门禁的改动。这道门对看不懂的写法一律判未读取，不猜。这样的 run 不是 PASS，不会成为沿用来源；它若声称 BLOCK，仍按上面的沿用规则算作 BLOCK 证据、使同补丁不沿用，代价只是多审一次。全新派发时两位 reviewer 并发，各用自己的 worker 目录和 checkout，全部结束后汇总，任一 FAILED 即整轮 FAILED。恢复（任一 worker 已留下状态）时按原顺序串行：第一位 FAILED 后不再派发新的 reviewer，但已派发的照样收养到终态；待对账立即上抛。汇总时，只要还有已派发工蜂未到终态，就不写 `outcome.json`，转待对账。STALE 可能在 reviewer 仍在运行时写出，所以沿用判断不以 outcome 存在为完结。所有终态发布（新审汇总、中断续发、STALE 恢复）都过同一道门：PR 锁内确认同 head 没有更晚登记的 attempt；沿用结果续发前也过准入和裁决核对（见下文）；终态已发出或已发布（发布记录为 pending 或 done）的只对账：先读回远端，读到即认领，pending 读不到上抛待对账、不重发；若该 head 的状态已归更新的 run，对账会把本 run 记为 STALE（publication 保留），不重发。主控用 `reconcile` 核实为未生效（reconciled_not_applied）的，等同未发布，恢复时照常过上面的门。派发模型前也先查同 head 是否已有更晚登记的 attempt，有就记 STALE、不发 pending、不派模型。STALE 与否按出处判定：controller 身份不符或 PR 内容与冻结目标不符才是漂移；向 GitHub/App 读取 PR 时的任何失败（认证、token 刷新、安装、传输）都不判 STALE，上抛待对账。已记为 STALE 的 run（包括旧版本误记的），用同一 attempt 重跑即受管恢复，是否补发不看原因文案，只看重验：PR 与冻结目标一致、controller 未变、未被取代、全部回执重验且与原记录一致，才补发，不重跑模型，原 STALE 另存为历史。controller 身份始终是正在执行的代码所在仓库的 HEAD 且 .sandcastle 干净，不可由参数替换。

新部署要认领或补发旧 controller 下的 `STALE` 终态时，运行 `migrate-stale`。策略 `external-pr-v2-verified` 始终登记 `review_contract`。只有 `policy_version` 和 `review_contract` 均匹配当前值时才迁移。若终态尚未发送，控制器还须核对两位发现者实际派发的提示词。合同缺失、合同不匹配或提示词不同，均须新审。

发布者须使用干净的 checkout 并通过部署准入。`outcome.json` 的 `migrated` 记录原审查 controller、当前发布者及其准入。已迁移的结论不作为沿用来源。若发布中途失败（如 GitHub 401），可从原 `STALE` 记录重试。若同 head 已登记更晚的 attempt，磁盘结论回到 `STALE`。

并发进行中控制器被中断（如 Ctrl-C）时，线程不再等回执，立即退出；已派发的 reviewer 之后按 launch 收养恢复，与串行时一致。PR base、head、目标或 controller 代码发生变化时记为 `STALE`，保留已完成的 reviews，旧 run 不把状态写到新 SHA。

汇总裁决或记录 `STALE` 时，控制器在 `outcome.json` 的 `dispatched_slots` 保存有实际派发痕迹的槽位，即使工蜂未通过校验或没有生成摘要。恢复时保留这份名单。补发终态前，如果名单损坏或已派发的槽位丢失，控制器保留原裁决，等待人工对账，不发送新的 `error`。未派发便失败的槽位不挡补发。旧版裁决缺少此字段时，仍从工蜂摘要和裁决明细识别已派发槽位。

### 沿用旧 PASS

新 head 可以沿用旧 PASS，不调用模型。条件：同 PR 某个旧 head 的两位发现者均为 PASS、未派核实器且已发布 success；`patch_id`、`policy_version`、`review_contract`、`controller_code_head` 都相同；并且沿用前通过与正式派发同一组的部署准入（`external-review-worker.mts --admission-only`：controller 已提交且 head 相符、当前镜像和隔离合同有 accepted 记录），且原 run 两份回执的 `image_id` 和 `isolation_contract` 都与本次准入一致。

同一 PR 的登记和沿用发布共用同一把跨进程 PR 锁。控制器在锁内分配 `registered_at_ns`，取当前时间与该 PR 历史最大登记值加 1 中的较大者。冻结顺序或墙钟回拨不改变登记顺序。控制器在锁外做部署准入，再持 PR 锁核对本次 `target.json` 与冻结目标完全匹配，并确认同 head 没有更晚登记的 attempt。登记缺失、损坏或不匹配时，停止发布并等待人工对账；更晚登记取代本次 attempt 时，记 `STALE`，不发状态。首次沿用在登记通过后重读历史。来源已变则补做总准入，退回双审；来源未变则先发 `pending`，再发 `success`。状态描述带 `reuse=<原 run_id> p=<patch_id 前 12 位>`，`outcome.json` 的 `reused_from` 留原 run 的 SHA、patch_id、双审结论、原发布记录和本次准入。

对未发送的沿用结果，控制器重做部署准入，在同一把 PR 锁内复核登记并重验来源。登记待对账时保留原裁决；被取代时另存原裁决为 `outcome.reuse-invalidated-*.json`，并记 `STALE`。沿用结果的 `reviews` 须为空列表，`verifier` 须为 `null`，`dispatched_slots` 须缺省或为空列表，且不得有 `worker_digests`。如果任一槽位有派发痕迹或 `prepare.json`、run 目录有 `effects` 以外的符号链接，或该 run 有残留 checkout，控制器保留原 `outcome.json` 等待人工对账，不发布也不记 `STALE`。发现仍有活动监督时也停止续发。没有这些冲突时，只有裁决、分级明细和来源记录与重验一致，控制器才用本次准入记录发布 `success`。否则另存原裁决，并记 `STALE`。

以下情况照常双审：同一 head 上已有其他 run；补丁不同或无法核实原补丁身份；policy、模型、提示词或 controller 有变；当前 run 目录不是真实目录，或除 `target.json`、`owner.lock`、`effects` 外还有其他条目；部署准入不通过，或回执的镜像或隔离合同摘要缺失或不符。

控制器核对同补丁的所有历史 `outcome.json`。run ID 和冻结目标必须匹配所在目录的 `target.json`。任何历史 run 尚未完结、裁决不可读或留下 BLOCK 证据时，新 head 退回双审。BLOCK 证据包括逐位裁决、工蜂回执结果和 `events.jsonl` 的最终消息。最终消息能解析成结果对象时，按 `status` 和 `summary` 首行判定，不把说明中引用的 `VERDICT: BLOCK` 当成结论。解析不了时按整段文本匹配。证据文件无法读取时按 BLOCK 处理，不影响登记。

`_settled()` 根据磁盘派发痕迹、`dispatched_slots` 和历史裁决识别已派发槽位，包括退役发现者和核实器。每个槽位须有与本次派发绑定的终态 `receipt.json`，并通过监督退出核查。进程表读失败、仍有匹配该 run 的活动监督、存在 `effects` 以外的符号链接，或任一槽位的回执和派发记录损坏、缺失或冲突时，不沿用。中途 `STALE` 的绑定 PID 仍活跃时也不沿用，除非宿主已用 `SupervisorExitedWithoutReceipt` 确认监督退出。已结案且回执有效时，无关进程复用旧 PID 不影响判断。

通过上述检查后，控制器按登记时间从新到旧查同补丁 run。第一条真实重审是唯一来源候选；沿用产物不能作来源。候选的状态、合同或证据不符时退回双审，不回退到更早的 PASS。

原 run 的 `status-success.json` 须为 `done`，且不能同时有 `pending` 或 `done` 的 `status-failure.json` 或 `status-error.json`。原 run 和中间沿用 PASS 都要核对 `result` 与 `outcome.json` 的 `publication`：两者须有相同的正整数 ID，SHA、`success` 状态和描述都须匹配本 run。缺少记录或两份记录冲突时，新 head 双审，不回退到更早的 PASS。

中间沿用 PASS 只有在 `reused_from` 包含非空 `run_id`、`graded_round.verified` 为空对象，且没有与沿用矛盾的派发证据时才可跳过。该 run 的发布描述须包含沿用来源。

沿用和新派发前都核对该 PR 的历史 run 目录。若 run 目录是符号链接、`target.json` 不是常规文件（包括悬空符号链接），或已有派发、裁决等证据却缺少 `target.json`，不沿用、不派工；恢复有效登记后再继续。若当前 attempt 已有运行证据但缺少 `target.json`，控制器持目录锁拒绝生成新身份；恢复原登记后再跑。空目录或仅有 `owner.lock` 时照常准入、登记，也不影响沿用。

派核实器或发布终态前，控制器持 PR 登记锁重读本轮 `target.json`，确认目录真实、文件可读且为常规文件，登记有效并与冻结目标一致。登记缺失、是链接或内容变更时，保留现有证据，停止派发或发布，等待人工对账。

`patch_id` 是 `merge_base..head` 每个改动路径的路径、前后 mode、前后 blob 清单的 sha256，补丁逐字相同时才相等。控制器用 `git diff-tree` 生成清单，不受本地 diff 配置影响。不用 `git patch-id`，因为它忽略空白。main 只改了 PR 没碰的文件时 `patch_id` 不变；冲突解决，或 main 也改了 PR 碰过的文件，都会让它变化并触发重审。残余风险：同一补丁放到新 base 上语义可能变（例如 main 改了被调用的函数）。重审时模型会读新 base 上的相关源码，沿用时不读。CI 会在新 head 上重跑；汇总门 `ci-ok` 是 main 的必需检查（#1742 裁定），CI 失败会拦住合入。

退出码：PASS 或离线命令成功为 0，BLOCK/FAILED/STALE 为 1，输入、身份或待对账错误为 2。

相同 PR、base、head、policy、attempt 重跑会收养原 launch 和终态，不重复调用模型。默认 attempt 为 1。监督已失败或需要人工重试时，显式换新 attempt：

```sh
"$VENV/bin/python" -m pilot1742.external_review review-pr \
  --pr <PR号> --attempt 2 --private-key <仓库外PEM绝对路径>
```

新 run 接管同 head 状态后，旧 run 不能覆盖它。BLOCK 不会自动重试到 PASS。

等待、最终校验和 checkout 回收都核对回执与冻结目标的六个字段：`run_id`、`pr_number`、`head_sha`、`base_sha`、`merge_base_sha`、`controller_code_head`。终态回执须是属主和权限符合要求的常规 JSON 对象，`status` 为 `completed`、`failed` 或 `cancelled`，`launch_id` 为非空字符串，且 `model` 对应该槽位。最终校验还要求 `launch.json` 的 `launch_id` 和 `model` 都是非空字符串，并与回执一致。

等待或回收 checkout 时，控制器始终核对 `launch.json`、`process.json` 和 `supervisor.json`，不因 `launch.json` 已匹配而跳过其他记录。前两份记录可以没有 `model` 键；若存在，必须是与槽位匹配的字符串，空串和 `null` 均无效。已有的冻结目标字段必须类型和值都匹配；若存在 `supervisor.json`，它必须可读，`launch_id` 必须匹配回执，`model` 必须匹配槽位，且上述六个冻结目标字段必须全部匹配。任一冲突或监督记录不完整时，拒绝回执；派发身份冲突或不明时转人工对账。三份记录任一可提供匹配绑定。三份记录均不能绑定派发时，即使进程表没有活动监督，孤立回执也不能结束等待、汇总裁决或回收 checkout；保留现场，转人工对账。若仍有其他记录能绑定派发，但缺少有效的 `launch.json`，则在确认监督退出后记 `FAILED`，原回执保留。

控制器用 PID 确认退出前，同时读取 `process.json` 和 `supervisor.json`，并与 `launch.json` 核对。所有已记录的 `launch_id` 必须一致，模型和冻结目标字段沿用上段的核对规则。控制器分别核验 `process.json` 中的 `tsx` 启动器 PID 和 `supervisor.json` 中的 Node 监督进程 PID，两者可以不同。存在 `supervisor.json` 时，记录必须可读，Node PID 必须为正整数并绑定派发、槽位和全部六个冻结目标字段。不满足这些条件时，控制器不能仅凭启动器 PID 确认退出。回执文件缺失时，控制器必须至少找到一个已绑定 PID，并确认所有已绑定 PID 均已退出，才能结束等待。身份冲突或无法确认退出时，转人工对账，不补记回执。每次读取进程表最多等待 15 秒；超时即停止本次等待并保留回执和 checkout，不回收无法确认退出的审阅卷。进程表可读时，记录的 PID 持续存活但命令行不匹配的等待上限仍为 90 秒。

确认退出且 `receipt.json` 不存在时，控制器补记 `SupervisorExitedWithoutReceipt` 和 `container_closed: false`。补记回执保存冻结目标、槽位 `model` 及已核对的 `launch_id`，下次续跑可识别该终态，即使原 PID 已被复用。

监督若在读取 launch 时失败，会写出尚未绑定派发身份的启动失败回执。只有未见监督锁或监督登记、回执明确显示在启动阶段失败且未创建容器、并已凭派发记录确认所有绑定 PID 退出时，控制器才补齐回执的派发身份。控制器保留失败原因和原时间，记录 `host_observed_exit: true`，整轮记 `FAILED` 并发布 `error`；之后原 PID 被无关进程复用不算在途。

其余无法通过 `_read_terminal_receipt` 派发校验的既有回执（如孤立、损坏、非终态或身份冲突），即使监督已退出，也仍判为未完成。控制器保留原回执和 `pending` 状态，等待人工对账，不汇总、不发布 `error`。

若回执已绑定本次派发且到达终态，但其中的审查结果或审阅日志（`events.jsonl`、`session.jsonl`）格式无效、JSON 嵌套过深或隔离证据不符，控制器在确认监督退出后保留原证据，整轮记 `FAILED` 并发布 `error`。

派核实器前、汇总前及恢复未发布裁决时，控制器重查已派发槽位的 `process.json`、`supervisor.json`、回执和监督进程。首次汇总和派核实器前，以已观察到的派发、校验结果补齐应查槽位。若核实器已派发，两位发现者必定都已派发，续跑须核对两者，不补派。若仅缺发现者的 `launch.json`，已确认该监督退出且有绑定终态回执时，判该发现者失败并发布 `error`。已派发槽位整目录丢失、派发身份冲突或监督仍活跃时，转人工对账，不派核实器、不写汇总或发布终态。已校验槽位的回执消失时，须有绑定 PID、这些 PID 均已退出，且未见活动监督或身份冲突，才按证据缺失处理。续发时已有 `outcome.json`，也用同一条件区分已退出与未确认退出：确认退出后，缺失回执使重验降为 `FAILED` 并发布 `error`；仍存活、身份冲突或没有绑定 PID 可供核实时，保留原结果并转人工对账，不发布终态。普通续发和 STALE 恢复重验时，若本地 Git 源对象不足以生成冻结补丁，则报 `needs_source_sync`，保留原裁决，不另存为证据失效，也不改发 `error`。补齐对象后再重试。

以下命令只读本机历史，不联网、不读凭据；其输出不代表当前远端 PR head：

```sh
"$VENV/bin/python" -m pilot1742.external_review status --pr <PR号>
```

控制器通过已校验的 `effects` 目录句柄读取、原子写入或撤销状态 journal。`reconcile` 也通过该句柄列举记录。`effects` 必须是真实目录，归当前用户所有，且组和其他用户均不可写。目录不合格时，控制器抛出 `EffectPending`，不发送状态。

读取 `effects/status-*.json` 时，控制器以非阻塞方式打开文件，只接受常规文件，并核对属主和权限。JSON 的 `state` 只接受 `pending`、`done` 或 `reconciled_not_applied`。遇到无效状态、损坏或嵌套过深的 JSON、FIFO 或符号链接时，控制器保留原文件，抛出 `EffectPending` 并等待人工对账，不重发。状态写请求结果不明时只读回认领，不自动重发。续跑或迁移发现 `outcome.json` 是悬空符号链接时，保留链接待对账，不派工、不发布状态。读到裁决后先核对 `run_id` 与完整冻结 `target` 归属当前 run；不符时保留原记录，转人工对账。认领已发送终态时，不论依据是终态 journal、本地 `publication` 还是远端读回，都核对本地已有的 `state`、有效裁决，并重算已有的 `graded_round` 核对其是否支持该终态。当 `verdict` 为 `STALE` 时，有效裁决取 `stale_from_verdict`。当前分级契约待认领的 PASS 或 BLOCK 即使缺少本地 `verdict`，也须有完整的 `graded_round`。对真实审查的 PASS，若缺少本地裁决或已有 `reviews` 字段，须能从保存的工蜂结论重算相同的分级 PASS。沿用只允许无核实结论、无派发证据的 PASS。冲突时保留原 `outcome.json`、journal 和远端终态，转人工对账。

仅当主控已经核实远端未生效，才登记该事实，再原样恢复：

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
| `outcome.json`、`effects/*.json` | 单轮分级裁决与状态写入、读回、对账证据 |
| `<model>/vm-trim.json` | 监督删卷后对 VM 跑 fstrim 的结果（trimmed / throttled / busy / skipped / failed），不进回执 |
| `volume-reaper.jsonl`（state_root 下） | 派发前回收孤儿审阅卷与容器的记录；删了卷时含一行 `vm_trim` |

条件触发时，核实器证据单独存放在 `verifier-grok-4.7/`，文件布局相同。

无凭据 detached checkout 位于外盘 `/Volumes/AgentStorage/issue1742-deepagents-pilot-20261027/checkouts/external-review/<run-id>/<model>`。每份对象库只保存 base、head、merge-base 的源码树及祖先 commit 元数据，不带无关历史版本的树和 blob。`git merge-base`、完整 PR diff、三端源码和提交元数据可用。其它历史提交的源码不在快照内。Git config、hooks、alternates 和凭据不从源仓复制。

登记 attempt（以有效的 `target.json` 是否存在为准，不以目录是否存在为准，目录建好但 target.json 未写时中断也要重新准入）之前先做总准入：单份快照需要导入对象未压缩大小、head 文件大小再加 256 MiB 余量，乘以 reviewer 数（目前是 2，按并发同时存在两份计算），与 checkout_root 所在卷的可用空间比较。不够就不登记 attempt、不写任何状态，报出总需求、单份需求和可用字节数。能沿用旧 PASS 时不建快照，跳过准入，并把「登记时判定可沿用」记进 target.json 的 `reuse_planned`；派发时只在它为真时才考虑沿用，若尚无工蜂状态且已不能沿用，先补做总准入再双审。每位 reviewer 在 prepare 前仍按单份需求复查一次，模型启动前再核对 256 MiB 余量，防止排队期间空间被占用；复查不通过时明确失败，不启动模型。审阅卷占的是 VM 磁盘（Colima 的 `/var/lib/docker`，在 macOS 系统盘的稀疏镜像上），不是 AgentStorage：监督建卷前在一次性容器里读 VM 磁盘可用空间，不够「宿主 checkout 大小 + 2 GiB」（`VM_SPACE_RESERVE`）就不建卷、不启动模型，回执记失败。并发的监督（同一 run 的两位 reviewer、别的 PR 的 run）从读 df 到灌完卷持有同一把跨进程锁（`<checkout_root>/.vm-volume-admission.lock` 上的内核 `flock`，由监督起的一个 `python3` 子进程持有；放锁就是结束这个子进程，监督被 SIGKILL 时管道断开、子进程退出，内核随之释放锁；锁文件从不删除，没有陈旧锁接管），后来者读到的可用空间已扣掉前者的卷，不会两份都按同一个余量通过。

恢复已有 `target.json` 时，宿主先核对登记字段与目录键；同 attempt 续跑还须确认 controller 未变。宿主先确认 run ID 和槽位分别是合法路径段，checkout 根、run 目录和槽位都不经符号链接越界，才写 `prepare.json` 并构造 checkout。回收也复用同一边界检查。续跑或派发前，槽位即使没有派发记录，也要核对活动监督和残留 checkout；仍有活动监督，或 checkout 存在却没有 `prepare.json` 时，保留现场并转人工对账。若仅是 prepare 中断，则按原准备记录回收本 run 的未启动 checkout 并重建。已有派发痕迹则走收养协议，不自动重复派工。监督在读取 launch、获取锁等启动阶段失败也保存失败终态。已记录的监督进程退出却未写终态时，controller 生成 FAILED 记录并发布 error，不永久停留在 pending。

监督在等待容器创建期间收到 SIGTERM 或 SIGINT 时，创建返回后立即关闭容器并记录 `cancelled`，不执行容器命令或启动模型；模型启动前也会再次检查取消。创建结果不明时保留 `container_closed: false`。

派发后，只有终态回执绑定本次派发、`container_closed` 为 `true`、派发身份无冲突且未见活动进程，宿主才回收本 run 创建的 checkout。即使 `launch.json` 和终态回执一致，`process.json` 或 `supervisor.json` 的派发身份冲突仍会阻止回收。任一条件不满足时，宿主保留 checkout，在 `checkout-cleanup.json` 记为 `retained`，原因是 `activity_or_container_unknown`。若结算时回收 checkout 遇到进程表不可读，本轮转人工对账，不发布终态，也不在退出时重试回收。证据目录不动。同键重跑会再次尝试安全回收。旧版本没有 prepare intent 的 checkout 不自动回收。

源码和 Git 全只读进容器，但不直接挂宿主 checkout（#1986）。Colima 经 virtiofs 共享宿主目录，VM 会为容器读过的每个文件一直开着宿主句柄：容器删了、宿主删了 checkout 也不关，在容器里删也不关，空间只有重启 VM 才还（实测每轮约 1.3–2.6 GiB）。所以监督每次 launch 建一个 Docker 命名卷 `newchanlun-external-review-<launch_id>`，用 `docker cp` 把 checkout（含 `.git`）经 Docker API 灌进卷，把属主改成容器用户，再把这一个卷只读挂到 `/review`。容器 inspect 必须恰有这一个只读卷挂载。卷的 head、分支和 `git status` 在另起的一次性容器里读（`--network none`、卷 `:ro`、`/bin/sh`、`/usr/bin/env -i`、`/usr/bin/git` 全用绝对路径），不在审查员容器里读：审查员容器的 PATH 前几段可被审查员写入，在那里取的 `after` 可以伪造。建审查容器前先读一次，与宿主 checkout 的快照一致才继续；模型结束后再读一次作 `after`。

本次 launch 起的卷和每个辅助容器（灌卷、改属主、df、快照）都带标签 `newchanlun.external-review.launch=<launch_id>`。删卷先删仍引用它的容器（Sandcastle 关容器时吞掉 rm 的错误，残留容器会让删卷一直报 in use），再删卷。三层回收：
1. 监督的 finally：容器关闭后删卷，回执记 `volume` 和 `volume_removed`；删卷失败不改结论。
2. 监督的退出钩子：收到 SIGTERM/SIGINT 时 Sandcastle 的 shutdown 钩子同步删容器后 `process.exit(1)`，finally 跑不到、回执也不写；退出钩子同步删卷。
3. 宿主 reaper（`ExternalReview.reap_review_volumes`）：每位 reviewer 派发前按标签列出卷和容器。仅当 `launch_id` 在本 state_root 的真实工蜂槽位中归属唯一，且有匹配的 `launch.json`、目标与目录键一致、未见匹配 `--output-dir` 的监督进程，并确认全部已绑定 PID 退出，才先 `rm -f` 容器再删卷。归属核验收集每个槽位的 `launch.json`、`process.json` 和 `supervisor.json`；同槽位去重，跨槽位重复则保留。仅存进程或监督记录也不删卷，未登记的 `launch_id` 不碰。结果追加到 `external-review/volume-reaper.jsonl`；Docker 不可用时只记 `skipped`，不挡派发。

删卷之后还要 fstrim。VM 的数据盘是 macOS 系统盘上的稀疏文件，VM 里删卷只把块标成空闲，不 trim 宿主就收不回来，系统盘只会越用越少（11-09 实测一次 `fstrim` 回收 5.8 GiB，系统盘剩余从 22 GiB 回到 27 GiB）。上面第 1 层（监督 finally 删卷成功）和第 3 层（reaper 本轮至少删掉一个卷）之后各调一次 `pilot1742/vm_trim.py`：监督在回执落盘之后以 `python3 -I vm_trim.py <checkout_root>` 调用，结果写 `<model>/vm-trim.json`；reaper 直接调用，结果追加一行 `vm_trim` 到 `volume-reaper.jsonl`。第 2 层退出钩子是同步的，不 trim，留给下一次。checkout 补删不 trim。
- 做法：`docker context show` 为 `colima` 或 `colima-<p>` 时跑 `colima --profile <p> ssh -- sudo -n fstrim -v /var/lib/docker`；别的 context 记 `skipped`。不用 `--privileged` 一次性容器挂 `/var/lib/docker` 去 trim：容器合同不许特权容器、不许挂 Docker 数据目录，审阅镜像也不保证带 `fstrim`；`colima ssh` 走宿主用户本来就有的 VM 登录，不经 Docker daemon。env 与 `docker_cli` 使用同一组 `DOCKER_ENV`：转发 `DOCKER_CONTEXT`，不传 `DOCKER_HOST`、`DOCKER_CONFIG`、TLS 覆盖及凭据，连的是同一个 context。
- 失败只记录：colima 不在、`sudo` 要密码、超时（colima 60 s、`docker context show` 10 s，超时杀整个进程组）都记 `failed`，不改回执、结论和退出码，不挡派发。只记返回码和 fstrim 的一行回收量，不记 stderr（ssh 报错可能带 VM 登录密钥路径）。
- 节流：`<checkout_root>/.vm-trim.lock` 上非阻塞 `flock`，拿不到记 `busy`（另一个 trim 正在跑，监督和 reaper 共用这把锁）；拿到后看 `<checkout_root>/.vm-trim.stamp` 的时间，距上次尝试不足 10 分钟记 `throttled`。时间戳在尝试前写，失败也算一次，免得每轮都去撞坏掉的 VM。两个审查并发结束时只有一个真正 trim。

宿主回收 checkout 时，若回执写着 `volume_removed=false`，只有卷名与 `launch.json` 中的 `launch_id` 对应、已确认绑定 PID 退出，且上述归属核验指向唯一的本槽位，才考虑补删该卷。补删与 reaper 共用 `_read_valid_registered_target()`，核对磁盘上的全部冻结目标字段、仓库 ID 和目录键。补删还要求这份登记与内存中的冻结目标完全一致。登记缺失、损坏或不一致时，卷和引用它的容器均保留，`checkout-cleanup.json` 记 `volume_state=retained` 和 `volume_reason=target_registration_unverified`。checkout 仍按自己的条件回收。

宿主 home、PEM、GitHub token、状态和 session 目录不挂入。session 从容器临时目录经 SDK 收取，不给 reviewer 可写宿主回执目录。

App token 只申请 metadata/read、contents/read、pull_requests/read、statuses/write（审查专用 App 的安装权限也正是这四项）；token 留在宿主发布进程内存。GitHub 的 statuses/write 不按 context 缩权，宿主发布器及 OS 因此属于受信边界。

## 成本上限与每日额度闸

单次独审最多执行 250 条命令（`REVIEW_COMMAND_CAP`，实测 Opus 中位 47、p90 98、最大 143），墙钟最长 45 分钟（实测最大 23 分钟）。触顶即关容器，回执 `status=failed` 并写 `failure_code`：`budget_exceeded`（命令数）、`timeout`、`cancelled`、`rate_limited`、`model_exit`（Codex 非零退出）或 `model_error`（模型阶段的其他异常）；容器被关后 SDK 的 exec 无论正常返回还是抛错，原因码都会写上。宿主汇总把它记进该 reviewer 的 reason（`failure_code=…`），`status` 子命令能直接看到，整轮按 FAILED 发布 `error`，不当作通过。

`rate_limited`：限流终态时立即关容器，不等 45 分钟超时。终态指 `turn.failed` 带 `exceeded retry limit, last status: 429`、最后一次重连（`Reconnecting... 5/5 (… 429 …)`，n 等于上限）仍是 429，或非零退出时 stderr 里有同一句。中途的 429 重连（如 `1/5`）只是重试：之后 5 分钟（`RATE_LIMIT_STALL_MS`）内没有任何新事件才按 `rate_limited` 关停，有新事件就继续审。2026-11-09 实测：#1920/#1921/#1935 的 opus 在 `1/5` 之后再无输出、干等到超时；#1942 在 `1/5` 之后又跑了约 190 个事件；#1917 以 `turn.failed` 结束。结论规则不变，只是更早失败。review_sweep 看最近 2 个已完结、真派过模型的 run（按 `outcome.json` 写入时间；STALE 与沿用不算），都有 reviewer 记 `rate_limited` 时，自后一个完结起 30 分钟内不派新审查（`launch`、`resume-review`），每轮记一行 `review-sweep {"action": "rate-limit-backoff", ...}`；发布续跑、追平、合入与撤原生 auto-merge 照常。

`rate_limit_backoff()` 只统计可读的常规 `outcome.json`，并以非阻塞方式读取发现者及核实器的 `receipt.json`。巡检跳过 FIFO、符号链接、损坏或嵌套过深的 JSON 和其他不可读记录，继续处理其余 PR。

回执的 `usage` 记 `input_tokens`、`cached_input_tokens`、`output_tokens`、`reasoning_output_tokens`、`commands` 和 `reported`。codex exec 只在整轮结束（`turn.completed`）时报用量，被中途关停的独审 `reported=false`，token 数未知，不是 0。

设置环境变量 `NEWCHANLUN_REVIEW_DAILY_INPUT_CAP`（正整数 token 数，可写 `400_000_000`）后启用每日额度闸；不设则不启用。近 24 小时（按回执 mtime）发现者与核实器的回执都计入输入 token。尚有发现者未派发时，在 run 入口检查一次额度；达到上限抛 `quota-paused`（退出码 2），不派模型、不新发 `pending`。已派发的 worker 照常收尾，核实器不再过第二次额度闸；该用量限制下一次新派发。额度回落后，用同一 attempt 收养已发 worker 并派发尚未启动的发现者。`reported=false` 的回执按命令数估算：每条命令计窗口内已报用量回执的「输入/命令」均值，没有样本时每条 10 万 token，零命令也至少计一条。没有 `usage` 字段的旧回执记 0。变量值无效（0、负数、`1e9`、`0.5G` 等）时报出变量名并拒绝派发，退出码 2。

## 运行靶向检查

```sh
PYTHONPATH=.sandcastle/approval-signing:.sandcastle/deepagents-pilot \
  "$VENV/bin/python" -m pytest -q .sandcastle/deepagents-pilot/tests/{test_review_round,test_external_review}.py
node_modules/.bin/tsx --test .sandcastle/external-review-worker.test.mts .sandcastle/codex-route.test.mts
npm run typecheck
```

这些测试使用真实临时 Git、替身进程和 fake API/Docker，不发模型请求，不替代上面的真实部署验收。
