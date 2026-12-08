# FM-20（#2622）与 FM-40a（#2624）补充陈述起草：任务书

你是票 #2622（FM-20）与 #2624（FM-40a）的补充陈述起草工位。仓库 `Newchanlun/NewChanlun`。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

两票的第一批陈述已冻结并证完（分支 `proof/fm-w4-fm20-center-basics` 头 `130bb38e6ed8d9d2e506a44f45c12b4ce156a8f5`，分支 `proof/fm-w4-fm40a-proxy-kernel` 头 `745259cd300ec6a11c1107604278fb275f2c00fb`，基线都是主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`）。第一批的反例先行指出了下面这些票面待证清单还没被陈述承担的差额。本任务只起草补充陈述（`theorem … := by sorry`）与补充判例（判例直接用 `decide` 或 `decide +kernel` 证完），不写一般定理的证明；起草完之后由另一个非作者工位做反例先行，再冻结、再进证明阶梯。

## 甲：FM-20 的两条中枢级律

依据：`wip/fm-pre-research-mirror` 提交 `d5d3bb79b8b7f872513043b655a7378176330738` 的 `pre-research/fm-pre-w4-cex-fm20/REPORT.md` 第 4 节第 1 条与「观察」里的对账表，以及同目录的 `MissingShapes.lean`（核验工位写的两条表达式，已过类型检查）。

1. `Center.dual` 与换价 `centerMapEmb` 交换。
2. 二次对偶运回原价格类型后等于原中枢。

以 `MissingShapes.lean` 为起点，核对它的写法是否就是这两句话的意思（尤其第 2 条「运回」用的是哪个嵌入），定稿成陈述。放进新文件，命名空间 `Chan.Proofs.CenterBasics`，导入 `Chan.Proofs.CenterBasics`（在证明分支头上起草，见「环境」）。不得与该文件已有的公开声明重名。

## 乙：FM-40a 的覆盖差额

依据：`wip/fm-pre-research-mirror` 提交 `3467efa24f37c5776632586142e5e44d770cdb84` 的 `pre-research/fm-pre-w4-cex-fm40a/REPORT.md` 的覆盖差额表，票面 https://github.com/Newchanlun/NewChanlun/issues/2624 的待证清单。逐项起草：

1. **同色柱组。** 已有的是单柱符号与 DEA 单步升降的等价式。补整组的陈述：极大同色柱组内 DEA 单调（红柱组内升、绿柱组内降，按主干 `macdSeq` 的实际符号约定写）。平柱（柱高为零）是否切组，主干定义没有定：把「平柱切组」与「平柱不切组」写成显式参数或两条并列陈述，各自给出成立的版本，不替主控定。
2. **核表示与 56。** 一般价格路径上，MACD 倍柱等于一个固定核作用于价格的二阶差分，外加由播种方式决定的边界项；标准参数 `(12,26,9)` 下定态增益是 56（即 `c·t²` 的倍柱为 `112c`）。把复合核与边界项写清；先用有理数算例核对核的系数，再写陈述。
3. **匀速暂态。** 首值播种下，匀速价格 `a + v·t` 的 DIF、DEA 与柱的完整暂态闭式（单条 EMA 的暂态已有，见证明分支的 `emaSeq_linear_firstValue`）。
4. **判例改用价格路径。** 两组见证：周期 `(1,3,3)` 首值播种时，两条奇数收盘完全相同的细路径在时刻 3 的倍柱分别为 `0` 与 `−1/2`（跨周期不一致）；一对价格路径的红柱和次序与带号和次序相反（核验工位算出的是红柱和 `1 > 1/2`、带号和 `−5/4 < 1/2`）。核验工位的算例在上面报告与同目录文件里，照着重建成由价格路径经 `macdSeq` 算出的判例，过内核。

放进新文件，命名空间 `Chan.Proofs.ProxyKernel`（判例 `ChanTest.ProxyKernelWitnesses`），导入证明分支上的对应模块，不得重名。`formal_math/Chan/Proxy/` 三个文件一个字节都不改。

## 每条陈述自己先过的检查

- 在证明分支头上过类型检查。
- 写之前先用有理数小算例（脚本或 `decide`）核对等式两边，算例留在任务目录；带前提的陈述给一个满足全部前提的实例。
- 对应票面待证清单第几项，写在报告里。与主干或证明分支已有定理同题的不重复写，给出全限定名。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-supp-20-40a/`：`Fm20SuppStmts.lean`、`Fm40aSuppStmts.lean`、`Fm40aSuppWitnesses.lean`（判例零 `sorry`）、`REPORT.md`（逐条表：陈述名、对应票面项、算例、前提实例；平柱两种口径的差别；观察；三份文件的 SHA-256）、脚本与日志。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-supp-20-40a"`，回复正文写出每条陈述的完整签名、判例结果、三份文件的 SHA-256 与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-supp-20-40a/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），把两个证明分支都取下来，在一个本地分支上从主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 依次合入两个证明分支头（它们各只新增两个文件，互不相交），在这上面起草与类型检查。这个本地分支不推送。不下载整仓压缩包。
- 依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办，在报告里写明用的哪一种。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘 `/Volumes/AgentStorage` 只剩约 20 GiB：任务目录里只放报告、脚本、日志与三份 Lean 文件；克隆与构建产物放 Orb 原生盘，收尾清理自己建的目录。
- 只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`；`#eval` 只留在任务目录的草稿里。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/` 的任何声明。文档串只用一两句如实转述前提与结论，不新增课行号。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
