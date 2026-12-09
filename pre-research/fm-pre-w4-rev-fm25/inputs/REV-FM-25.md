# FM-25（#2708）修订与追加陈述的复核与合稿：任务书

你是票 #2708（FM-25，M15 买卖点谓词族）的复核与合稿工位。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2708 。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 背景

起草稿 33 条陈述、16 条见证（`gemini-4-neon`）。非作者反例先行（Claude Opus 5.5，本机）的结论：33 条陈述都可冻结（0 反例）；见证文件两处要改：`completeness_structural_nondiv_trend_counterexample` 名不副实，换成 `nondiv_trend_end_reading_sensitive`（同一非背驰趋势块的终点在不看力度时是一卖、换观察起点 0 时是震荡卖），`same_rule_two_decomps_opposite_thirdSell` 签名不变、文档串改窄并另配加强版 `same_rule_two_decomps_opposite_thirdSell_full`；建议追加：第 5 项二三合一的一般形 `strongest_thirdPoint_on_extended_view`，第 7 项两种读法的定义 `StructuralCompletenessR1`、`StructuralCompletenessR2` 与两条结论 `structuralCompletenessR1_false`、`structuralCompletenessR2_false`（都是「存在分解使该读法不成立」），见证 `consolidation_end_signal_in_alt_ledger`。另建议登记两处主干缝隙（不改声明）：`classifyTrend` 承认两中枢紧挨的趋势而 `firstPoint` 要求中间至少一个连接段；`thirdAt` 的时序门排除「离开段是成核第三段」的形态（最小例段表 `[0, 1, 0, 3, 2]`）。主控的裁定：采纳替换与追加。替换、追加与新见证出自 Claude，还没有经过非作者核验；你是 Gemini 家族的独立进程，请从严另做。

## 输入

- 修订件：分支 `pack/w4-stmts` 提交 `2730543d281060f9e4cc16141b7da667499b8670` 的 `pack/w4-stmts/draft/Fm25Stmts.revised.lean`（36 条，SHA-256 `3ba678146afd720dd3d55554fd0f6da6a07ea901f0b25c330a43fc775f34a937`）与 `pack/w4-stmts/draft/Fm25Witnesses.revised.lean`（18 条见证，SHA-256 `8ac31d04457cd3aaf3a75ca5edd040d0ffb80d55ab8ba5faedbe8df9534872ef`）。起草稿在提交 `640664c5af670eb257729f395e2e3a662a045a8e` 的 `pack/w4-stmts/draft/Fm25Stmts.lean`、`Fm25Witnesses.lean`。
- 反例先行报告：提交 `2730543d281060f9e4cc16141b7da667499b8670` 的 `pack/w4-stmts/cex-local/fm25/REPORT.md`。先读全文，它是待核对象，不是证据。起草报告在分支 `wip/fm-pre-research-mirror` 提交 `92faea2562312d61798a23fc038602974b8a0d86` 的 `pre-research/fm-pre-w4-draft-fm25/REPORT.md`。
- 基线是主干 `8852fec33e6a2750b45f803e6a93bb354efb75fe`。定义在 `formal_math/Chan/Defs/Signal/` 下四个文件与 `formal_math/Chan/Defs/Center/`、`Level/TrendType.lean`。

## 第一件：非作者核验

1. **第 7 项的两种读法，本任务最要紧的一项。** 读 `StructuralCompletenessR1`、`StructuralCompletenessR2` 的定义全文与反例先行报告第八节的理由，独立判断：它们是不是票面「任何走势类型的起点和终点都落在谓词族之一上」的合理读法，有没有更贴近票面而又可能成立的读法被漏掉；在小模型上自己穷举（段数到你算得动的界），核两条 `_false` 的反例是否真实、最小例 `[0, 1, 0, 3, 2]` 的读数是否属实。若你找到一种贴近票面且成立的读法，写成签名并实算支持。
2. **`strongest_thirdPoint_on_extended_view`。** 逐个前提核是否可满足、是否恰好，穷举找反例；它说的是不是票面第 5 项「三类点重合关系」里二类点最强档与三类点重合的那一半。
3. **替换与新增见证**（`nondiv_trend_end_reading_sensitive`、`same_rule_two_decomps_opposite_thirdSell_full`、`consolidation_end_signal_in_alt_ledger`，以及 `same_rule_two_decomps_opposite_thirdSell` 的新文档串）：重跑内核，查 `#print axioms` 无 `sorryAx`，核每条说明的就是名字与文档串所称的事，账本是否良构（`accounts`、`respectsCuts` 等），「同规则」是否名副其实。
4. **两处缝隙。** 各给一个具体输入实算，核反例先行报告的描述属实，写进你的报告供主控登记。
5. 平凡战术探针：对追加的 3 条陈述依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`。
6. 阻断清单封闭：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名。

## 第二件：合稿

1. `Fm25Stmts.lean`（命名空间 `Chan.Proofs.SignalBasics`）：以修订件为准，36 条 `theorem … := by sorry`；第一件查出阻断的用你的替换签名。起草稿的 33 条与它们的辅助定义、文档串一个字不改（核对修订件确实只动了上面说的几处）。
2. `Fm25Witnesses.lean`（命名空间 `ChanTest.SignalWitnesses`）：以修订件为准，核对它相对起草稿只做了上面说的替换与新增。文档串不在本任务改（另有文字预审）。
3. 两份文件在主干基线上过类型检查；见证文件 `#print axioms` 无 `sorryAx`；交付文件里没有 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`、`#eval`。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm25/`：`Fm25Stmts.lean`、`Fm25Witnesses.lean`、`REPORT.md`（第一件的逐条表、界与实例数、阻断与替换签名、两处缝隙的实算；第二件的合稿清单；观察；两份文件的 SHA-256）、脚本与日志。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-rev-fm25"`，回复正文第一行写「修订与追加：可冻结 N 条，须改 N 条，须删 N 条；合稿共 N 条陈述、N 条见证」，随后写每条阻断的完整替换签名、第 1、2 点的判断、两处缝隙的实算摘要、观察、两份文件的 SHA-256 与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-rev-fm25/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `8852fec33e6a2750b45f803e6a93bb354efb75fe`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。Mac 上同时可能有别的工位在 `/var/tmp/` 下工作，不碰别人的目录与挂载点。
- 依赖：不拷 7.3 G 的副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载，删除前确认没有挂载点。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与修订文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 交付文件里禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`、`#eval`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。一般陈述保留 `by sorry`，见证的证明体要写完。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
