# FM-20（#2622）与 FM-40a（#2624）补充陈述的反例先行：任务书

你是票 #2622 与 #2624 补充陈述的非作者核验工位，只做「反例先行」，不写入库证明。仓库 `Newchanlun/NewChanlun`。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 输入

- 本分支 `pack/w4-stmts` 的 `pack/w4-stmts/draft/Fm20SuppStmts.lean`（2 条，SHA-256 `af9603f736c4f8ccd3611ecb018d3a709d25ea48da24e48e7680134784177c2d`）、`Fm40aSuppStmts.lean`（5 条加辅助定义，SHA-256 `3b8784b85feaca80ce399436e47da61e8fb2b4cfd826abdfbf8de6474c9d0a79`）、`Fm40aSuppWitnesses.lean`（2 条判例，证明体已写完，SHA-256 `db50b4c61433e663518bfb65a5d439ec067f2c23da9322dc3c5232eae4fdc144`）。未审草稿。
- 起草报告：分支 `wip/fm-pre-research-mirror` 提交 `cf33652de38b846fafd698e4da008345c3d4714a` 的 `pre-research/fm-pre-w4-supp-20-40a/REPORT.md`。可以读，但不要拿它的算例当证据，自己另算。
- 它们导入两个证明分支上的模块：`proof/fm-w4-fm20-center-basics` 头 `130bb38e6ed8d9d2e506a44f45c12b4ce156a8f5`（`Chan.Proofs.CenterBasics`），`proof/fm-w4-fm40a-proxy-kernel` 头 `745259cd300ec6a11c1107604278fb275f2c00fb`（`Chan.Proofs.ProxyKernel`）。基线都是主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`。票面待证清单见 https://github.com/Newchanlun/NewChanlun/issues/2622 与 https://github.com/Newchanlun/NewChanlun/issues/2624 。

## 对每条 theorem

1. **有界穷举找反例。** 自己定界并写进报告。
   - 两条中枢律：小有限线性序上枚举中枢（含字段乱填但仍合法的）与严格保序嵌入；第 2 条核对 `embUndual` 的方向与「运回原价格类型后等于原中枢」是否就是同一回事，等号两边是结构相等还是只有投影相等。
   - 两条同色柱组等价：对小周期（至少含 `(1,3,3)`、`(2,5,4)`、`(12,26,9)`）、三种播种方式、短有理数价格列枚举全部窗 `[s,e]`，分别检查切组与不切组两种口径；专门构造含平柱（柱高恰为零）的价格列，包括平柱在组首、组中、组尾与整窗全平；核对 `hSignal : 1 < p.signal` 是否必要（信号周期为 1 时给出反例或说明多余）；「极大」在窗口贴着时刻 0 与贴着序列末端时的边界行为。
   - 二阶差分核式 `macdSeq_hist_eq_secondDiffKernel_add_boundary`：对多组周期、三种播种、`t = 0, 1, 2` 及更大的 `t` 逐一用有理数精确核对；`t - j - 2` 这类自然数截断减法在小 `t` 处是否把项算错；边界项 `macdSeedBoundary` 是否只依赖播种与前两个价格，还是把本该归核的部分吞了进去（若边界项可以任意定义使等式恒成立，这条就是空洞的，要指出）。
   - `macdSecondDiffKernel_hasSum_standard`：用有理数部分和核对收敛到 56（给出若干截断处的部分和与尾项界）；核对核与播种无关这一点是否成立（陈述对任意三种播种给同一个和）。
   - 匀速暂态 `macdSeq_linear_firstValue_transient`：对多组周期与 `a`、`v`、`t` 精确核对三个分量；`signal = 1`、`fast = 1`、`qg = qs` 或 `qg = qf`（信号周期与快慢周期相同）这些退化处 `macdExpResponse` 是否仍对。
2. **平凡战术探针。** 依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，记录哪个一步证完并判断是否空洞。
3. **读陈述。** 前提可满足的实例；是否漏前提、方向是否写反；对应票面待证清单第几项；新辅助定义（`IsMaximalMacdColorRun`、`IsMaximalMacdDeaLeg`、`macdSecondDiffKernel`、`macdSeedBoundary`、`macdExpResponse`、`embUndual` 等）是否把等价式变成循环定义（例如 DEA 腿的定义直接用柱的符号写成，等价式就没有内容）；与主干或证明分支已有定理是否同题。
4. 阻断清单封闭：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名并让文件重新过类型检查。

两条判例：重跑内核，查 `#print axioms` 无 `sorryAx`，核对它们说明的是否就是名字所称的事，输入是否由价格路径经 `macdSeq` 算出。

平柱切组与不切组两种口径并列保留，是有意的，不要替主控删掉其中一种；只需写清两种口径各自的陈述是否成立、差别体现在哪个具体价格列上。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-supp-20-40a/`：`REPORT.md`（逐条表、界与实例数、探针、退化处的核对结果、循环定义检查、阻断与替换签名、观察）、脚本与日志；有替换时放修订后的文件并给 SHA-256，没有阻断就不改文件。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-cex-supp-20-40a"`，回复正文第一行写「可冻结 N 条，须改 N 条，须删 N 条」，随后写每条阻断的完整替换签名、观察与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-cex-supp-20-40a/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），取两个证明分支，在一个不推送的本地分支上从基线依次合入两个证明分支头（各只新增两个文件，互不相交），在这上面检查。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。
- 依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办。Lake 若要写金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。不写入库证明。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
