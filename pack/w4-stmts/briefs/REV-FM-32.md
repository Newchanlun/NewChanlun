# FM-32（#2670）追加陈述的复核与合稿：任务书

你是票 #2670（FM-32，M12 笔）的复核与合稿工位。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2670 。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 背景

起草稿 36 条陈述、15 条见证（`gemini-4-neon`）。非作者反例先行（Claude Opus 5.5，本机）的结论：36 条可冻结，无阻断；建议追加 3 条：两条强形式陈述 `fm32_merged_settled_pen_erased_after_delay`、`fm32_raw_settled_pen_erased_after_delay`（把「前缀上已有的笔在延拓后被撤销」写进结论，蕴含第 16 至 28 条的延迟无界），一条内核见证 `fm32_witness_erasure_not_forced_by_validPenDecomp`（在手给的 28 根点价列上，延拓后声明式 `ValidPenDecomp` 仍允许保留全部已报出的笔，而 `parsePens` 把它们全撤了）。主控的裁定：采纳这 3 条。它们出自反例先行工位（Claude），还没有经过非作者核验；你是 Gemini 家族的独立进程，请从严另做。

## 输入

- 修订件：分支 `pack/w4-stmts` 提交 `98405b01b2573d0cc2fc731f9c48944db45128ed` 的 `pack/w4-stmts/draft/Fm32Stmts.revised.lean`（起草稿 36 条加追加 2 条，SHA-256 `4083687d05abbc09e3f511ebb257b37b56b5edcd175ac61cf5ed218be0b38f42`）与 `pack/w4-stmts/draft/Fm32Witnesses.revised.lean`（起草稿 15 条加追加 1 条与 2 个私有子列引理，SHA-256 `5e472f3c4658e38bfd425e1eb3dd9a22037de399c6df80a75e0b25e538ad881d`）。修订件相对起草稿只在末尾追加，起草稿部分一个字没改（自己用 `diff` 核实）。起草稿在提交 `8ad2a9594647c0644f09829004ed243b8058a4c8` 的 `pack/w4-stmts/draft/Fm32Stmts.lean`、`Fm32Witnesses.lean`。
- 反例先行报告：同分支提交 `98405b01b2573d0cc2fc731f9c48944db45128ed` 的 `pack/w4-stmts/cex-local/fm32/REPORT.md`。先读全文，尤其第三节（见证族 `W = [2,1,2,3,4,3]` 重复，接抹除尾）、3.2 节（撤销不是声明式语义强制的）与第八节；它是待核对象，不是证据。起草报告在分支 `wip/fm-pre-research-mirror` 提交 `a026de91a3369ab39625d72e1ad69f44e097b88a` 的 `pre-research/fm-pre-w4-draft-fm32/REPORT.md`。
- 基线是主干 `93e86d558563463f1765b880ae1eb91b454ee6b6`。定义在 `formal_math/Chan/Defs/Base/Pen.lean`、`Fractal.lean`、`Kline.lean`、`formal_math/Chan/Defs/Path/History.lean`。

## 第一件：对 3 条追加做非作者反例先行

1. **两条强形式陈述。** 对任意规则 `r`、破平 `tie`（原始列另加初始策略）与延迟 `k`，存在无包含历史 `h` 与下标 `i`，使截到 `i + k` 的前缀上「去末一笔后以 `i` 为终点的笔」有值且 `i` 是保留端点，整列上 `i` 不再是保留端点且 `parsePens` 为空。在小模型上自己构造见证族核实（规则至少取老笔、新笔、六单位及各自开不相交开关，两种破平，`k` 取 0 到 30），特别核 `minMergedSpan`、`minRawSpan` 取很大值时是否仍成立（前提 `fm32HasSixOrdered P` 下，价格只有有限档）；有没有某个规则让陈述为假（例如跨度要求大到见证族里永远不成笔，那时前缀上的笔不存在，陈述就假）。这一点最要紧：反例先行只扫了 50 条规则。
2. **前提 `fm32HasSixOrdered P` 是否恰好**：反例先行说五价、多数规则四价就够，陈述用六价是偏强的充分条件，不算阻断；核它确实充分。
3. **见证 `fm32_witness_erasure_not_forced_by_validPenDecomp`** 重跑内核，查 `#print axioms` 无 `sorryAx`；核它说明的就是 3.2 节那件事：在这条手给输入上，存在保留前缀全部三笔、再续一笔的 `ValidPenDecomp`，而两种破平下 `parsePens` 都为空。
4. 平凡战术探针：对两条陈述依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`。
5. 阻断清单封闭：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名。

## 第二件：合稿

1. `Fm32Stmts.lean`：以修订件为准，38 条 `theorem … := by sorry`；第一件查出阻断的用你的替换签名；起草稿部分一个字不改。
2. `Fm32Witnesses.lean`：以修订件为准，16 条见证；可选追加一条：反例先行报告第六节第 4 项说日志里有比现有两条更强的「越过边沿不充分」例子（`1,0,1,0,2,0`：底分型之后出现严格站上上沿、首根相距 3 的顶分型，各规则下仍 0 笔）。若你能在现行声明上把它写成内核见证并编译通过，就追加；写不成就不加，在报告里说明。其余见证与文档串一个字不改（文档串另有文字预审处理）。
3. 两份文件在主干基线上过类型检查；见证文件 `#print axioms` 无 `sorryAx`。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm32/`：`Fm32Stmts.lean`、`Fm32Witnesses.lean`、`REPORT.md`（第一件的逐条表、界与实例数、阻断与替换签名；第二件的合稿清单；观察；两份文件的 SHA-256）、脚本与日志。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-rev-fm32"`，回复正文第一行写「3 条追加：可冻结 N 条，须改 N 条，须删 N 条；合稿共 N 条陈述、N 条见证」，随后写每条阻断的完整替换签名、第 1 点的判断、观察、两份文件的 SHA-256 与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-rev-fm32/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `93e86d558563463f1765b880ae1eb91b454ee6b6`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。Mac 上同时可能有别的工位在 `/var/tmp/` 下工作，不碰别人的目录与挂载点。
- 依赖：不拷 7.3 G 的副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载，删除前确认没有挂载点。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与修订文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 交付文件里禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`、`#eval`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。一般陈述保留 `by sorry`，见证的证明体要写完。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
