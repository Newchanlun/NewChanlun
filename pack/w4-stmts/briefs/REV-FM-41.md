# FM-41（#2718）修订与追加陈述的复核与合稿：任务书

你是票 #2718（FM-41，M17 背驰与区间套）的复核与合稿工位。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2718 。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 背景

起草稿 25 条陈述、11 条见证（`gemini-4-neon`）。非作者反例先行（Claude Opus 5.5，本机）的结论：0 反例，前提都可满足；可冻结 20 条，须改 2 条，须删 3 条，建议追加 2 条。

- 须改：`divOnline_prefix_determined` 改写一步即得，换成 `divOnline_delayedCausal`（`Chan.Defs.Path.DelayedCausal` 延迟 0 的形状，文档串照实写「按类型成立」）；`divOnline_two_way_extension` 的第二个合取项取空尾段即对一切输入成立，换成价格层版本（同一分析帧末枢上，非空落核延拓使落核确认成立；任意长度的越沿延拓，其每个前缀都不获事后确认）。
- 须删：`divJudge_causal`（基线 `Chan.Proofs.SecondPointCandidatesCausality.divJudge_prefix_causal` 一项就得出）；`divOnline_prefixObservable`、`divOnline_exists_prefixObservable`（对任意谓词按类型成立，与 `DivOnline` 无关）。
- 追加：`trendDiv_later_first_lt_last`、`divergentExit_internalReversal_gates_disjoint`（第 6 项「三种情形的条件本身两两矛盾」里情形一与情形二位置门的那一半；情形三与前两者的重叠在 #2556 登记为未决，不陈述）。
- 见证文件（主控改）：`wit_firstPoint_and_confirmedCase_boundaries` 原第 2 部分在两条不同历史上比较（`isFirstSell` 在 `sellTrendH ++ [12]` 的分解上求值，`confirmedCase?` 在 `sellTrendH ++ [17]` 上求值），说明不了「一类点不自动蕴含情形一」，主控删去这一部分、文档串改窄；`wit_extremeRef_1101_c4_true_c3_false` 的文档串补写窗口是手给的抽象窗、在分解生成的趋势窗上该向量不可达。其余见证一字未改。

主控的裁定：采纳上述替换、删除与追加。替换、追加与见证改动出自 Claude，还没有经过非作者核验；你是 Gemini 家族的独立进程，请从严另做。

## 输入

- 修订件：分支 `pack/w4-stmts` 提交 `878c233afba00a468168c55fc67f87cc0a0ea14a` 的 `pack/w4-stmts/draft/Fm41Stmts.revised.lean`（24 条，SHA-256 `d11b1a610b2a20d4f8dadb11e51cdeaa07a4c8bb7f20f9b74dec044d6f284e02`）与 `pack/w4-stmts/draft/Fm41Witnesses.revised.lean`（11 条见证，SHA-256 `3e3061b792c5b805da2915426acb1810d02f975ce708fd3501a582695b117ad3`）。起草稿在提交 `15ff392c3dac3036f92b37d83570fd2a0bc6c8f8` 的 `pack/w4-stmts/draft/Fm41Stmts.lean`、`Fm41Witnesses.lean`。
- 反例先行报告：提交 `878c233afba00a468168c55fc67f87cc0a0ea14a` 的 `pack/w4-stmts/cex-local/fm41/REPORT.md`。先读全文，它是待核对象，不是证据。起草报告在分支 `wip/fm-pre-research-mirror` 提交 `5d51a49594db113d0f5224314a0fdf11f1269789` 的 `pre-research/fm-pre-w4-draft-fm41/REPORT.md`。
- 基线是批 5 分支 `proof/fm-w4-batch5` 的提交 `2c89ae26c469cf584fff8c918f937bbfa5173b59`（主干加上 #2708 尚未合入的两份入库文件），不是主干。定义在 `formal_math/Chan/Defs/Dynamics/Divergence.lean` 与上游 `Dynamics/`、`Center/`、`Level/`、`Signal/`、`Path/`。

## 第一件：非作者核验

1. **两条替换，本任务最要紧的一项。** `divOnline_two_way_extension` 的新版：逐个前提与结论核，前提是否恰好、是否可满足，在小模型上穷举找反例（自由 `DivAnalysis` 下分析器可以任意给，穷举域要包含这一点）；它与 M17 卡片「两可延拓定理」（既能延拓回中枢，也能延拓出下一个中枢）的差距，文档串是否照实写了。`divOnline_delayedCausal`：核 `DelayedCausal` 的定义，判断这一形状是否就是票面第 1 项「在线背驰由前缀决定」的合理读法，文档串的「按类型成立」是否属实。
2. **三条删除。** 核 `divJudge_prefix_causal` 确实一项就得出 `divJudge_causal`；核两条 `PrefixObservable` 陈述确实对任意谓词成立。若你认为某条删除不当，写明理由并给要保留的签名。
3. **两条追加。** 逐个前提核是否可满足、是否恰好，穷举找反例，平凡战术探针依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`；判断它们是否说的是第 6 项「互斥」的不平凡一半。
4. **见证改动。** 核删去的部分确实是两条不同历史上的比较；改后的 `wit_firstPoint_and_confirmedCase_boundaries` 与 1101 文档串是否如实。若你能在同一历史上给出「一类点成立而某个延拓下 `confirmedCase?` 不是情形一」的见证，写进报告并给出 `decide +kernel` 能过的定理文本（不放进合稿，主控另定）。重跑内核，`#print axioms` 无 `sorryAx`。
5. 阻断清单封闭：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名。

## 第二件：合稿

1. `Fm41Stmts.lean`（命名空间 `Chan.Proofs.DivergenceBasics`）：以修订件为准，24 条 `theorem … := by sorry`；第一件查出阻断的用你的替换签名。核对修订件相对起草稿只动了上面说的几处（改 2、删 3、加 2），其余陈述与文档串一个字不改。
2. `Fm41Witnesses.lean`（命名空间 `ChanTest.DivergenceWitnesses`）：以修订件为准，核对它相对起草稿只做了上面说的两处改动。文档串不在本任务改（另有文字预审）。
3. 两份文件在基线上过类型检查；见证文件 `#print axioms` 无 `sorryAx`；交付文件里没有 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`、`#eval`。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm41/`：`Fm41Stmts.lean`、`Fm41Witnesses.lean`、`REPORT.md`（第一件的逐条表、界与实例数、阻断与替换签名；第二件的合稿清单；观察；两份文件的 SHA-256）、脚本与日志。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-rev-fm41"`，回复正文第一行写「修订与追加：可冻结 N 条，须改 N 条，须删 N 条；合稿共 N 条陈述、N 条见证」，随后写每条阻断的完整替换签名、第 1 至 4 点的判断、观察、两份文件的 SHA-256 与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-rev-fm41/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `2c89ae26c469cf584fff8c918f937bbfa5173b59`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。Mac 上同时可能有别的工位在 `/var/tmp/` 下工作，不碰别人的目录与挂载点。
- 依赖：不拷 7.3 G 的副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载，删除前确认没有挂载点。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与修订文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 交付文件里禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`、`#eval`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。一般陈述保留 `by sorry`，见证的证明体要写完。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
