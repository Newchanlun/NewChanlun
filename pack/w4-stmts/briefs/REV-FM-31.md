# FM-31（#2650）陈述修订件的复核与合稿：任务书

你是票 #2650（FM-31，M11 分型）的复核与合稿工位。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2650 。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 背景

起草稿有 13 条陈述。非作者反例先行的结论是：7 条可冻结；6 条「延迟无界」的否定陈述只靠定义上的假象成立（读数起初不存在后来才出现、计数只增不减、合并下标与原始截断步错轴），与票面意思不符，给了替换陈述；另建议追加 4 条。主控的裁定：采纳这 6 条替换与 4 条追加。这 10 条是反例先行工位写的，还没有经过非作者核验，见证文件也还没有跟着改。本任务把这两件事做完，交出可以冻结的两份文件。

## 输入

分支 `pack/w4-stmts` 提交 `785eb72b1cff52e9242d0e34bbd25a08cbbf51d1`：

- `pack/w4-stmts/draft/Fm31Stmts.lean`（起草稿，SHA-256 `8e018f10e550f3263ce87b7db1886ea254055c016ed07c4879d7d142ccf9fcc8`）、`pack/w4-stmts/draft/Fm31Witnesses.lean`（起草稿的见证，SHA-256 `773424703239ae01061bc4e471b24310ca01ac62f43b83b661a123a4042db730`）。
- `pack/w4-stmts/draft/Fm31Stmts.revised.lean`（反例先行工位的修订件：7 条保留加 6 条替换，SHA-256 `23cb2cc69074671a9ce245b765f08df4184f09e0fed07f0b931156367fab0f57`）、`pack/w4-stmts/draft/Fm31Stmts.additions.lean`（4 条追加，SHA-256 `091cf0d7a2ebbe7fff76b406b6e6199ec828745390057acb55975e2805d53590`）。
- 反例先行报告：分支 `wip/fm-pre-research-mirror` 提交 `0f65d47beb24a29c94b6572ceaf0df3d89427613` 的 `pre-research/fm-pre-w4-cex-fm31/REPORT.md`。先读全文；它的穷举是待核对象，不是证据。
- 基线是主干 `10cd29857b1805699638177e05324c6cf152c2e5`。定义在 `formal_math/Chan/Defs/Base/Fractal.lean`、`Kline.lean`、`formal_math/Chan/Defs/Path/History.lean`；FM-30 的同类结论在 `formal_math/Chan/Proofs/KlineBasicsDelay.lean`、`KlineBasicsSettled.lean`。

## 第一件：对 10 条新陈述做非作者反例先行

6 条替换：`fm31_merged_output_append`、`fm31_merged_countUpTo_causal_one`、`fm31_raw_settled_hasCenter_causal_one`、`fm31_raw_settled_kind_causal_one`、`fm31_raw_settled_extreme_causal_one`、`fm31_raw_settled_countUpToEnd_causal_one`。4 条追加：`fm31_merged_center_causal_one`、`fm31_merged_scan_append_prefix`、`fm31_raw_settled_fractal_at_rightEnd_causal_one`、`fm31_raw_settled_scan_append_prefix`。

1. 逐条自己另做有界穷举找反例（小有限线性序至少 `Fin 2`、`Fin 3`，历史长度不超过 6 或 7，各初始方向策略分别跑；合并 K 线历史是任意列表，相邻有包含、等值、来源跨度乱填的都要在域里）。界与个数写进报告。
2. 新读数函数有没有新的定义假象。重点看：`find?` 按 `f.middle.source.last == i` 或 `f.right.source.last == i` 查找时，同一个 `i` 会不会匹配到不止一个分型、匹配不到时返回 `none` 是否会让肯定结论变得空洞（统计一下在穷举域里读数为 `some` 的比例与延迟 1 两侧都为 `some` 的比例）；累计计数 `fm31MergedCountUpTo`、`fm31RawSettledCountUpToEnd` 是否真的随 `i` 变化；`source.last` 在来源跨度乱填的合并 K 线上是什么。肯定结论若只因为读数几乎恒为 `none` 才成立，记为阻断。
3. 每条延迟 1 的陈述：延迟 0 是否确实不成立（给最小见证历史）。两条前缀保序陈述：`<+:` 的方向与 `dropLast` 的位置是否正确，去掉 `dropLast` 是否就不成立（给见证）。
4. 这 10 条与保留的 7 条合起来，是否回答了票面第 3 项「使 `DelayedCausal` 成立的最小延迟与再少一步不行的见证，或延迟无界的见证」。保留的 `fm31_raw_output_unbounded` 是真实改写（已报出的分型对象的右根被后来的包含改写）：核对反例先行报告给的见证族 `[low, high] ++ replicate k low`，它对 `k = 0`、`k = 1` 是否也成立，陈述对全部 `k` 全称是否为真。
5. 平凡战术探针：对 10 条依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`。
6. 阻断清单封闭：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名。

## 第二件：合稿

1. `Fm31Stmts.lean`（命名空间 `Chan.Proofs.FractalBasics`）：保留的 7 条、6 条替换、4 条追加，共 17 条 `theorem … := by sorry`，加用得到的辅助定义；被替换掉的 6 条旧陈述与只有它们用到的辅助定义删掉。第一件查出阻断的，用你的替换签名。保留的 7 条与它们的辅助定义、文档串一个字不改。文件体例照起草稿（`module`、`public import`、`@[expose] public section`）。
2. 可选追加一条：反例先行报告的观察 2 说 `fm31_localFractal_extreme_in_range` 没有用到分型的形状。如果「顶分型的极值等于值域上端、底分型的极值等于值域下端」能在现行声明上写成一条陈述并通过你的穷举，就加进去（那样共 18 条）；写不成就不加，在报告里说明。
3. `Fm31Witnesses.lean`（命名空间 `ChanTest.FractalBasicsWitnesses`）：证明体全部写完，不留 `sorry`。要有：每条延迟 1 陈述对应的「延迟 0 不成立」见证；`fm31_raw_output_unbounded` 的真实改写见证（用上面那个见证族的具体实例，说明被改写的是右根的哪个字段）；两条前缀保序陈述「去掉 `dropLast` 就不成立」的见证（如果确实不成立）；起草稿里仍然适用的见证照留。反例先行报告观察 1 指出的三处文档串瑕疵要改掉；对应陈述已删的见证删掉。文档串一两句如实转述，手给的输入写明是手给的，不说得比陈述宽。
4. 两份文件在主干基线上过类型检查；见证文件 `#print axioms` 无 `sorryAx`；交付文件里没有 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`、`#eval`。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm31/`：`Fm31Stmts.lean`、`Fm31Witnesses.lean`、`REPORT.md`（第一件的逐条表、界与实例数、读数为 `some` 的比例、阻断与替换签名；第二件的合稿清单：每条陈述的来源是保留、替换还是追加，每条见证对应哪条陈述；观察；两份文件的 SHA-256）、脚本与日志。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-rev-fm31"`，回复正文第一行写「10 条新陈述：可冻结 N 条，须改 N 条，须删 N 条；合稿共 N 条陈述、N 条见证」，随后写每条阻断的完整替换签名、第 2 与第 4 点的判断、观察、两份文件的 SHA-256 与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-rev-fm31/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `10cd29857b1805699638177e05324c6cf152c2e5`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。
- 依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办；Orb 盘空间不够拷独占副本时，把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 只读绑定挂载给本任务的 `formal_math/.lake/packages`，收尾卸载。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。一般陈述不写入库证明（保留 `by sorry`），见证的证明体要写完。交付文件里不用局部 `set_option`。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
