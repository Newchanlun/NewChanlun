# FM-33（#2696）修订与追加陈述的复核与合稿：任务书

你是票 #2696（FM-33，M13 线段）的复核与合稿工位。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2696 。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 背景

起草稿 35 条陈述、15 条见证（`gemini-4-neon`）。非作者反例先行（Claude Opus 5.5，本机）的结论：31 条可冻结；第 16 条 `fm33_segmentTrace_nonmain_confirmed_iff_has_successor` 有反例（两种 `anyThreePens` 配置下含零长笔的链上末段已确认却无后继），替换签名只加前提 `hpos`（各笔严格正宽）；第 31、32、35 条（`fm33_merged_confirmedNth_unbounded`、`fm33_merged_confirmedCount_unbounded`、`fm33_raw_baseSegAt_unbounded`）的否定只靠「读数起初不存在、计数只增」就成立，与票面第 7 项要先排除的情形一致，删去；建议追加 4 条：`fm33_segmentBreak_no_revive`（全配置一般不复活）、`fm33_fin_case2_pending_secondStack_unbounded`（`Fin 8` 上第二种情况候选可以任意久不确认，第二特征列已成分型而首特征列始终不转折）、辅助定义 `fm33PenConfirmedEndingAt` 与两条 `fm33_pen_confirmedEndingAt_*`（以段终点为轴读确认等待无上界，且没有撤销）；第 10 条签名不变、文档串改窄；另写了 5 条闭见证。主控的裁定：采纳替换、删除与追加。替换、追加与 5 条闭见证出自 Claude，还没有经过非作者核验；你是 Gemini 家族的独立进程，请从严另做。

## 输入

- 修订件：分支 `pack/w4-stmts` 提交 `562cdcb9944a54c9abb6af1c0d931f04e3a842d2` 的 `pack/w4-stmts/draft/Fm33Stmts.revised.lean`（36 条，SHA-256 `5a51d53d114ac4ab0671081f0152efe81518cd0332951b6086b453a2d15630aa`）与 `pack/w4-stmts/draft/Fm33CexWitnesses.lean`（5 条闭见证，SHA-256 `7d54b5280b9c652629a37d6fff0578a949ab2a504cfcd6464b88bd0deec37be1`）。起草稿在提交 `009b46f7567674b31be6ea598712550e87623483` 的 `pack/w4-stmts/draft/Fm33Stmts.lean`、`Fm33Witnesses.lean`。
- 反例先行报告：同分支提交 `562cdcb9944a54c9abb6af1c0d931f04e3a842d2` 的 `pack/w4-stmts/cex-local/fm33/REPORT.md`。先读全文，它是待核对象，不是证据。起草报告在分支 `wip/fm-pre-research-mirror` 提交 `978dc94c4dd5f8c3677c28830b0d9d5d050a05ad` 的 `pre-research/fm-pre-w4-draft-fm33/REPORT.md`。
- 基线是主干 `df15b54b2ff28dc41614e80c141cd0f662aa8b10`。定义在 `formal_math/Chan/Defs/Base/Segment.lean`、`Pen.lean`、`formal_math/Chan/Defs/Path/History.lean`。

## 第一件：非作者核验

1. **第 16 条替换。** 重跑反例先行给的反例 `cex_5b_nonmain_last_confirmed`，确认原陈述确实为假；替换后（加 `hpos`）在小模型上穷举（四种配置、严格正宽笔、共端链且双向几何，链长到你算得动的界），核两个方向；`hpos` 是否恰好（`parsePens` 的输出是否自动满足它）。
2. **删除的三条。** 自己核实这三条的否定确实只靠「读数起初不存在、计数只增」就成立（在一条没有任何撤销的数据上、`k = 0` 时也被否证），并核删去之后第 7 项的「延迟无界」仍由第 27、28 条强形式陈述与按时钟下标读的各条承载，没有丢信息。
3. **4 条追加与 1 个辅助定义。** 逐条穷举找反例；前提是否可满足、是否恰好；`fm33_fin_case2_pending_secondStack_unbounded` 的「任意久不确认」与第 3 项第 10 条的界（只管第二特征列尚未成分型的未决）是否不矛盾，第 10 条新文档串是否如实；`fm33PenConfirmedEndingAt` 是否自然，两条 `fm33_pen_confirmedEndingAt_*` 是不是没有撤销的真实等待（不是读数起初不存在）。
4. **5 条闭见证**重跑内核，查 `#print axioms` 无 `sorryAx`，核每条说明的就是名字所称的事。
5. 平凡战术探针：对替换与追加的 5 条依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`。
6. 阻断清单封闭：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名。

## 第二件：合稿

1. `Fm33Stmts.lean`（命名空间 `Chan.Proofs.SegmentBasics`）：以修订件为准，36 条 `theorem … := by sorry`；第一件查出阻断的用你的替换签名。起草稿保留的各条与它们的辅助定义、文档串一个字不改（核对修订件确实只动了上面说的几处）。
2. `Fm33Witnesses.lean`（命名空间 `ChanTest.SegmentBasicsWitnesses`）：起草稿的 15 条见证照留，删掉只为已删三条服务的见证（若有）；把 `Fm33CexWitnesses.lean` 的 5 条闭见证并进来，放在同一命名空间，导入按文件体例改写，陈述不改，辅助定义照抄，重名的加后缀。文档串不在本任务改（另有文字预审）。
3. 两份文件在主干基线上过类型检查；见证文件 `#print axioms` 无 `sorryAx`；交付文件里没有 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`、`#eval`。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm33/`：`Fm33Stmts.lean`、`Fm33Witnesses.lean`、`REPORT.md`（第一件的逐条表、界与实例数、阻断与替换签名；第二件的合稿清单；观察；两份文件的 SHA-256）、脚本与日志。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-rev-fm33"`，回复正文第一行写「修订与追加：可冻结 N 条，须改 N 条，须删 N 条；合稿共 N 条陈述、N 条见证」，随后写每条阻断的完整替换签名、第 1 至 3 点的判断、观察、两份文件的 SHA-256 与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-rev-fm33/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `df15b54b2ff28dc41614e80c141cd0f662aa8b10`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。Mac 上同时可能有别的工位在 `/var/tmp/` 下工作，不碰别人的目录与挂载点。
- 依赖：不拷 7.3 G 的副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载，删除前确认没有挂载点。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与修订文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 交付文件里禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`、`#eval`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。一般陈述保留 `by sorry`，见证的证明体要写完。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
