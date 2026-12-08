# FM-85（#2631）审计线见证起草：任务书

你是票 #2631（FM-85，审计线：作者判例与文本层，清单 B 的 B-41 至 B-46）的起草工位。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2631 （先读「范围」「做法」「验收」与全部评论）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 输入

- 清点报告：分支 `wip/fm-pre-research-mirror` 提交 `04718c105752f5c1c4a6fab16215454d3f2d66d3` 的 `pre-research/fm-pre-w4-audit-survey-b/REPORT.md`。里面有本票每一组与计划附录每个条目的结论（已有、缺、性质上不适用）与主干定位。清点是静态只读做的，没有经第二人复核：你用到的每一条定位都要自己在基线源码上重新核一遍，对不上的写进报告。
- 基线：主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 的 `formal_math/`（Lean 4.36.0，Mathlib v4.36.0）。台账是 `formal_math/formalization.yaml` 与 `formal_math/HISTORY.md`。
- #2598 第 1 至 3 项（冻结差额清单）与 #2557 关于 `ChanTest` 里已有见证是否移入 `Chan/Audit/` 的补记：用 `gh issue view` 读，照其口径办；读不到明确口径就在报告里列出两种做法各自的后果，不替主控定。

## 要做的事

对清点报告里本票结论为「缺」的每一组、每个附录条目，逐个给出下面三种结论之一，并把能做的做出来：

1. **起草见证。** 该条确有原典漏洞、矛盾或口径分离需要机检呈现的：写成 Lean。
   - 具体输入上的分离见证或判例：证明体直接用 `decide` 或 `decide +kernel` 证完，不留 `sorry`。
   - 对字面版命题（`Chan.Audit.Literal` 里的 `…Literal`、`…Proposal`、`…Requirement` 等）的一般否证：能由具体反例直接证完的就证完；需要一般论证的写成 `theorem … := by sorry` 的陈述并注明证明思路，留给后面的冻结与证明阶梯。
   - **输入必须由构造出的行情、K 线、笔或段表经主干定义算出。** 不得拿自由布尔或自由数值顶替（#2598 第 3 项点名的 `DivergenceObs`、`NestLevelRecord`、`B31PairwiseLeaveCase`、`SecondBuyCandidate`、`BottomThirdSellScenario`、`UpTrendCandidate` 那一类标签级对照不算数）。字面层现有声明若只能接自由布尔，写明它接不上主干定义，另用主干定义陈述分离，不硬凑。
   - 见证已在 `ChanTest/` 里的：核对它说明的是否就是该组所称的分离，按上面 #2557 的口径给出归档方案（新文件放哪、是重述还是引用、会不会违反 `precheck.py` 与审计器的模块分层），可行的话把归档文件起草出来。
   - 目标落点：`formal_math/Chan/Audit/Math/`（否证）、`formal_math/Chan/Audit/Separation/`（分离见证）、`formal_math/Chan/Audit/Cases/`（判例记录）、`formal_math/ChanTest/`（回归）。文件头写法照同目录现有文件。
2. **性质上不适用。** 写明理由（例如术语治理、文献归属、按总计划第 1.4 节排除的经验方法），并给出台账该填的状态。
3. **未决。** 写明缺什么（缺主干接口、缺数据、要新增受锁的字面版声明等）。需要新增或改动 `Chan/Audit/Literal` 声明的，只写出建议的声明与理由，不落文件：那要走 `decl` 角色的 PR 与声明评审，只增不改。

另外对每一组给出 `formalization.yaml` 里 `audit_status` 的建议值与证据定位（全限定名），只写建议，不改台账。

## 本票另有的三条（计划附录第七节）

判例数据在基线 `formal_math/sources/cases/fm60a/`（`author-statements/kernel-cases.jsonl` 的 9 例核心判例，含 `FM60A-026`、`FM60A-043`；另有 `market/` 与 `inventory/`，先读 `README.md`）。

1. 九条内核判例的重算：把每例的作者陈述逐条对到主干定义上，由判例给的折线或行情数据构造输入，用内核算出主干的读数，与作者陈述逐条比对；落 `formal_math/Chan/Audit/Cases/`。作者陈述与主干读数不一致的如实记为不一致，不调输入去凑。
2. `FM60A-026` 的 `AS6`（「那g2就是第三类卖点了」）：预期是主线判否。#2622 的反例先行已按 `054:24` 原文转折次序算过一组对照（孤立分支 `pack/w4-stmts` 的 `pack/w4-stmts/Fm20Witnesses.lean` 里的 `w054src_counterfactual_formal_third_sell_false`：局部三卖事件与几何定位为真，正式 `thirdSellAt` 为假，被 `start + 3 ≤ k` 拦住）。你以判例数据为准独立重算，再与它对照。
3. `FM60A-043` 的成核三段方向一维：核对主干成核判据是否读方向，如实记为主线未承载或已承载，给出定位。

## 纪律

- 引文课行号只认 `docs/chanlun/text/blog/` 的博文正本，新写的文档串不新增课行号；要引就逐字核对行号、作者归属与行内注，核不了就不引。
- 见证的文档串只在它的具体数据上陈述，不写概括句，不把充分条件写成必要条件。
- 每条见证写明它对应哪一组、说明了什么、没说明什么。一个见证不能同时充当它没算过的口径的证据。
- 不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`、`Chan/Audit/Literal/` 的任何声明，不改 `statement-lock.json`、`formalization.yaml`、`HISTORY.md`、`lakefile.toml`。发现受锁声明或主干定义本身有问题只在报告登记。生产引擎（`rust/`）与旧目录 `formal/` 不看不碰。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、`#eval`（探索用的 `#eval` 只留在草稿目录，不进起草文件）。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm85/`：`draft/formal_math/...`（起草的 Lean 文件，按目标落点的相对路径放，全部在基线上过 `lake env lean` 类型检查）、`REPORT.md`（逐组逐条表：结论、起草文件与全限定名、输入来源、类型检查结果、留 `sorry` 的陈述清单、台账建议值；归档方案；需新增字面声明的建议；观察；全部起草文件的 SHA-256）、脚本与日志。每做完一组就追加报告。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-audit-draft-fm85"`，回复正文写出逐组结论表、起草文件清单与 SHA-256、留 `sorry` 的陈述的完整签名、未决项与镜像提交 SHA。

## 环境

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-audit-draft-fm85/`：无 blob 稀疏浅检出（`git clone --filter=blob:none --no-checkout --depth 1 https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts docs/chanlun/text/blog`，`git fetch --depth 1 origin 37cb70ab3d02c490e6c244e5d694de530c5bad6b` 后检出该提交）。不下载整仓压缩包。镜像分支上的报告用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。
- 依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办（Orb 原生盘上的独占副本，或把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 只读挂给本任务的 `formal_math/.lake/packages`），在报告里写明用的哪一种。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘 `/Volumes/AgentStorage` 只剩约 20 GiB：任务目录里只放报告、脚本、日志与起草的 Lean 文件；克隆与构建产物放 Orb 原生盘，收尾清理自己建的目录。
- 只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不跑 `cargo`、`rustc`。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
