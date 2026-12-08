# FM-40b（#2625）端点三难的陈述形状专审与新增陈述的非作者核验：任务书

你是票 #2625（FM-40b，M16b 结构冲量族 `Chan/Defs/Dynamics/StructImpulse`）的高档位专审工位。票面：https://github.com/Newchanlun/NewChanlun/issues/2625 。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 输入

- 本分支 `pack/w4-fm40b` 的 `r1/Fm40bStmts.lean`（51 条，SHA-256 `00fccfff512941da60768828740af52119599bb7d3b71a9f15b734642127ee4b`）与 `r1/Fm40bWitnesses.lean`（14 条判例，SHA-256 `940eb345ab56129298e9d8111934ff01dc4c5153e74dde76d4256a98e092367b`）：上一轮机械反例先行（Mac `gpt-6.2-sol`）修订后的稿，在基线上过了类型检查，判例过了内核。
- 上一轮报告：分支 `wip/fm-pre-research-mirror` 提交 `b3c50134120408a023eabc6e9b24696797198eb9` 的 `pre-research/fm-pre-w4-cex-fm40b/REPORT.md`。先读「端点三难，仅机械复核」「完整替换与新增签名」「判例归因」三节。
- 本分支的 `PLAN-EXCERPT.md`：总计划与计划附录的相关节选，是规划稿，待证对象是目标不是已证事实。其中总计划第 186 行对三难的原话是「只依赖段内、相邻可加、单笔取零，三条同时成立时力度恒为零。由此区分 `L_in`、`L_pre`、`L_zero` 三种读数」。
- 基线：主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 的 `formal_math/`（Lean 4.36.0，Mathlib v4.36.0）。

## 甲：端点三难的陈述形状（本任务的主项）

现稿第五节三条（`endpoint_trilemma`、`additive_determined_by_singles`、`speed_sum_additive`）的问题，上一轮已指出：`F : ImpulseWindow → ℚ` 的函数类型把「只依赖段内」隐含掉了，没有单列成谓词；也没有「任意两条可同时满足」的完整见证。你要定出这一项的形状：

1. 把三个要求各写成现行受锁声明上的显式谓词。读数的载体类型要能表达「可以看窗外」（例如带前驱腿、带起算速度），这样「只依赖段内」才是一条可以成立也可以不成立的性质，而不是类型自带的。载体怎么选由你定，选型理由写进报告；至少比较两种写法。
2. 不相容定理：三个谓词同时成立时读数恒为零。检查它是不是空洞的（三个谓词各自可满足、两两可满足），以及结论「恒为零」的量化范围写得对不对。
3. 两两可满足的三组见证，用主干现有的 `impulseIn`、`impulsePre`、`impulseZero` 或由它们直接构造的读数来承担，并写明每种读数满足哪两条、违反哪一条（给出违反的具体窗，过内核）。如果某一对只能由人造读数满足而现有三种读数都不行，如实写明，不硬凑。
4. 判断现稿三条各自的去留：保留、改写（给完整替换签名）、或并入新陈述。「由此区分 `L_in`、`L_pre`、`L_zero`」这句话在你的形状里由哪几条承担，逐一对上。
5. 对你自己新写的每条陈述做有界穷举找反例（界与检查过的输入个数写进报告）、给满足全部前提的实例，并让修订后的文件过类型检查。新增辅助定义只放在证明文件的命名空间里，不动 `Chan/Defs/`。

这一项按「让数学来决定」办：有几个候选形状时，在判例上内核求值并比较结构性质，唯一站得住的就是结论；不唯一就把差别留成显式参数并给出一致域的陈述，不替主控拍板取舍，把候选与各自的证据列清。

## 乙：对上一轮新写陈述的非作者核验

上一轮工位自己写了三个辅助定义（`LegPriceMix`、`WindowPriceMix`、`speedIncrements`）、五条定理（`impulseZero_endpointDiff_linear`、`impulseIn_endpointDiff_linear`、`impulsePre_endpointDiff_linear`、`impulseZero_posVar_linear_on_common_branch`、`fromRest_positiveVariation_eq_peak_of_unimodal`）和八条新判例。它们还没过非作者核验。对每条：

- 读陈述：是否就是票面待证清单第 4 项「组合型固定时，读数对转折点价格线性」与第 5 项「速度序列单峰时取等」的意思；`WindowPriceMix` 是否把「组合型固定」表达对了（方向、来源跨度、段数相同，端价按系数组合）；前提有没有多写或漏写；`hbranch` 这类前提是否让陈述空洞。
- 有界穷举找反例，穷举域要包含字段乱填但仍合法的输入；给满足全部前提的实例。
- 八条新判例：各自说明的是否就是其文档串所称的事；A、B、C、G 四组「口径分离」是否确实分离了所称的两种口径。
- 阻断清单封闭：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名。

其余 46 条上一轮已过机械核验，不重做；读的时候顺带发现问题就记进「观察」。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-shape-fm40b/`：修订后的 `Fm40bStmts.lean`、`Fm40bWitnesses.lean`（都在基线上过类型检查；判例零 `sorry`，用 `decide` 或 `decide +kernel`）、`REPORT.md`（甲项的选型比较、三个谓词、不相容定理、三组见证与各读数的归属表、现稿三条的去留；乙项逐条表与替换签名；观察；两份文件的 SHA-256）、脚本与日志。边做边追加报告。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-shape-fm40b"`，回复正文写出：三个谓词与不相容定理的完整签名、各读数的归属表、现稿三条的去留、乙项统计与每条替换签名、两份文件的 SHA-256、镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-shape-fm40b/`：无 blob 稀疏浅检出（`git clone --filter=blob:none --no-checkout --depth 1 https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`，`git fetch --depth 1 origin 37cb70ab3d02c490e6c244e5d694de530c5bad6b pack/w4-fm40b` 后检出基线提交）。上一轮的检出若还在 `/var/tmp/fm-pre-w4-cex-fm40b/` 且构建产物可用，可以直接复用它来省掉冷编，复用前核对它检出的是基线提交。不下载整仓压缩包。用完清理自己建的目录。
- 依赖用只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`，只读挂给 `formal_math/.lake/packages`，不拷独占副本。Lake 若要写依赖目录或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。
- 外置盘 `/Volumes/AgentStorage` 空间紧：任务目录里只放报告、脚本、日志与两份 Lean 文件。
- 只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰仓库旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/` 的任何声明；发现受锁声明本身有问题只在报告登记。不写入库证明（证明体保持 `sorry`，判例除外）。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
