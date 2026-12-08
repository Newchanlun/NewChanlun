# FM-83（#2629）审计线见证的非作者核验：任务书

你是票 #2629（FM-83，清单 B 的 B-15 至 B-23）审计线见证草稿的非作者核验工位。只核验，不改草稿，不写新见证。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2629 。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 对象

- 草稿：分支 `wip/fm-pre-research-mirror` 提交 `ca37593bd1d3633a744fb38c7d7f611dbc8131b8` 的 `pre-research/fm-pre-w4-audit-draft-fm83/draft/formal_math/` 下全部 Lean 文件，与同目录 `REPORT.md`（起草工位的逐组结论、文件 SHA-256、台账建议）。先核对每个文件的 SHA-256 与报告一致。
- 基线：主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 的 `formal_math/`。把草稿按相对路径放进基线检出后编译。

## 封闭核验清单（票面「做法」第 3 步）

对每个草稿文件里的每条 `theorem`：

1. **能否编译。** 整个文件 `lake build --wfail <模块>` 通过；`#print axioms` 只有 `propext`、`Quot.sound`、`Classical.choice` 或无公理；文件里没有 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`#eval`、局部 `set_option`（基线审计器 `Auditor/Shape.lean` 的白名单允许 `maxRecDepth` 与 `maxHeartbeats`，但本项目的审计线文件一律不留：遇到就实测删掉后能否零警告编过，能就记为 `BLOCK` 并写明删哪几行，不能就记为 `NOTES` 并写明需要它的定理）。
2. **它说明的是否就是该条目所称的分离或否定。** 对照起草报告里它对应的组或附录条目，以及 `formal_math/formalization.yaml` 里该组的描述：定理的结论是不是那件事，有没有偷换成更弱或另一件事（例如标题说「三规则两两不同」，结论只比了其中两条；说「同一输入」，实际两边用了不同的输入）。逐条写「是」或「不是，差在哪」。
3. **输入是否由构造出的行情、K 线、笔或段表经主干定义算出。** 追到每个见证的输入定义：有没有自由布尔、自由数值或手填的中间结构顶替了本该由主干函数算出的东西（#2598 第 3 项点名的 `DivergenceObs`、`NestLevelRecord`、`B31PairwiseLeaveCase`、`SecondBuyCandidate`、`BottomThirdSellScenario`、`UpTrendCandidate` 一类不算数）。手构的分解、塔或分析器要写明它是否被主干的合法性判据检查过（见证里有没有同时证它合法）。
4. **引文。** 文档串里出现的课行号逐个到 `docs/chanlun/text/blog/` 的博文正本核对：行号对不对、是否逐字、是否作者本人的话、有没有行内注。没有课行号的写「无引文」。
5. **模块分层与落点。** 草稿放在 `Chan/Audit/Math`、`Chan/Audit/Separation`、`Chan/Audit/Cases` 或 `ChanTest`，它的导入是否违反基线 `formal_math/verification/` 里 `precheck.py` 与审计器的分层规则（例如 `Chan.Audit` 能不能导入 `ChanTest`、`Chan.Proofs`）；文件名与命名空间是否照同目录现有文件的写法；会不会与主干已有声明重名。对着规则源码核，写出依据的文件与行号。

另外核对起草报告的两类结论：它判「性质上不适用」或「未决」的条目，理由是否成立；它给每组的 `audit_status` 建议值，证据是否够得上该状态。

## 结论格式

每个文件给 `PASS`、`PASS+NOTES` 或 `BLOCK`，`BLOCK` 写明是清单第几条、哪条定理、差在哪、怎么改才过。全票给一个总结论。不替起草方改文件。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-verify-fm83/`：`REPORT.md`（逐文件逐定理表、五条清单的结果、对「不适用」「未决」与台账建议的核对、观察）、脚本与日志。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-audit-verify-fm83"`，回复正文第一行写总结论（`PASS`、`PASS+NOTES` 或 `BLOCK`），随后写逐文件结论、每条 `BLOCK` 与 `NOTES` 的内容、镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-audit-verify-fm83/`：无 blob 稀疏浅检出基线提交（`git clone --filter=blob:none --no-checkout --depth 1 https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts docs/chanlun/text/blog`，`git fetch --depth 1 origin 37cb70ab3d02c490e6c244e5d694de530c5bad6b` 后检出）。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=ca37593bd1d3633a744fb38c7d7f611dbc8131b8" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。
- 依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办。Lake 若要写金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
