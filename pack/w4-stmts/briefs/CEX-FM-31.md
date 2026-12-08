# FM-31（#2650）陈述草稿的反例先行：任务书

你是票 #2650（FM-31，M11 分型）的非作者核验工位，只做「反例先行」，不写入库证明。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2650 （读票面全文）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 输入

- 分支 `pack/w4-stmts` 提交 `321449b5d75e8ef9f8ff8d3aa1b494371d6b0e8f` 的 `pack/w4-stmts/draft/Fm31Stmts.lean`（13 条 `theorem … := by sorry` 加辅助定义，SHA-256 `8e018f10e550f3263ce87b7db1886ea254055c016ed07c4879d7d142ccf9fcc8`）与 `pack/w4-stmts/draft/Fm31Witnesses.lean`（见证，证明体已写完，SHA-256 `773424703239ae01061bc4e471b24310ca01ac62f43b83b661a123a4042db730`）。未审草稿。
- 起草报告：分支 `wip/fm-pre-research-mirror` 提交 `eda66454eb932fe6ed9e2b5459d24a81dff2e096` 的 `pre-research/fm-pre-w4-draft-fm31/REPORT.md`。可以读，但不要拿它的穷举当证据，自己另做。
- 基线是主干 `10cd29857b1805699638177e05324c6cf152c2e5`。定义在 `formal_math/Chan/Defs/Base/Fractal.lean`、`Kline.lean`，`Chan.Defs.Path.DelayedCausal` 在 `formal_math/Chan/Defs/Path/History.lean` 第 49 行。主干上 FM-30 的同类结论在 `formal_math/Chan/Proofs/KlineBasicsDelay.lean` 与 `KlineBasicsSettled.lean`，先读一遍。

## 十三条陈述

- 票面第 1 项（分类互斥且穷尽）：`fm31_classifyTriple_eq_some_iff_shape`、`fm31_classifyTriple_adjacent_unique_shape`，加辅助定义 `tripleShape`。
- 票面第 2 项（极值落在值域内）：`fm31_localFractal_extreme_in_range`。
- 票面第 3 项（最小确认延迟）：合并 K 线历史上 `fm31_merged_hasCenter_causal_one`、`fm31_merged_kind_causal_one`、`fm31_merged_extreme_causal_one`（延迟 1 成立，延迟 0 不成立的见证在见证文件里）、`fm31_merged_output_unbounded`、`fm31_merged_count_unbounded`；原始 K 线历史上 `fm31_raw_hasCenter_unbounded`、`fm31_raw_kind_unbounded`、`fm31_raw_extreme_unbounded`、`fm31_raw_output_unbounded`、`fm31_raw_count_unbounded`。

## 要核的事

1. **第 1 项的两条。** 读 `classifyTriple` 的定义，自己写出「无包含三元组」的两种读法（相邻两对无包含；三根两两无包含），对小有限线性序（至少 `Fin 2`、`Fin 3`、`Fin 4`）上的全部三元组穷举：`tripleShape` 四种形状是否互斥、是否穷尽，`classifyTriple` 的返回是否与形状一一对应。核对两条陈述是否合起来说清了票面的「互斥且穷尽」，前提是否恰好（有没有写强或写弱），起草报告说的「相邻口径允许首尾相等」的见证是否成立、是否影响结论。
2. **第 2 项。** 「值域」取的是哪个声明（`LocalFractal.range`），「极值」取的是哪个（`LocalFractal.extreme`）；陈述对任意 `LocalFractal` 值成立还是只对扫描输出成立；`LocalFractal` 的字段有没有合法性约束使陈述变得空洞或使任意值上陈述为假（穷举域要包含字段乱填但仍能构造出来的值）。
3. **`DelayedCausal` 的读法与十个读数函数。** 这是本任务最要紧的一项。自己读 `History.lean` 写出 `DelayedCausal f k` 的确切要求。对每个读数函数看越界与缺省时返回什么。对七条「无界」的否定结论逐条判断：否定是来自「一个已经报出的分型（或已经给出的读数）后来被改写」，还是来自「该下标的东西起初不存在、后来才出现」「计数只是随历史变长而增长」「越界默认值与真值不同」这类定义上的假象。对每条写出对每个 `k` 都成立的见证历史族，写明被改写的是什么、改写前后各是什么。只能靠假象成立的，记为与票面意思不符（阻断），并给替换陈述。
4. **有没有更贴切的读数没被覆盖。** 票面问的是分型扫描的输出何时不再被后来的 K 线改写。请自己穷举探几种「已稳定」式的读数，至少包括：原始 K 线历史上，只看「不是最后一根合并 K 线」的位置时中心是否存在、种类、极值是否有有限延迟（对照 FM-30 的 `fm30SettledRangeAtEnd`：延迟 1 成立、0 不成立）；合并 K 线历史上，「前 j 个分型组成的前缀」是否只增不改。把穷举结果写进报告；有有限延迟的读数就写出建议的陈述签名（过类型检查），由主控决定是否追加。
5. **三条延迟 1 的肯定结论。** 对小有限线性序、长度不超过 6 或 7 的全部合并 K 线历史穷举 `DelayedCausal … 1` 的可判定版本，界与个数写进报告。注意 `History (MergedBar P)` 是任意列表，不要求是 `klineNormalize` 的输出：相邻有包含、等值、来源跨度乱填的列表都要在穷举域里。
6. **价格域前提是否恰好。** `Nontrivial P` 是否必要（单点价格域上各条是否确实失败）；延迟 1 的三条没有前提，空价格域与单点价格域上是否成立。
7. **策略参数。** 原始历史的五条对任意 `InitIncludePolicy` 全称，各策略分别检查。
8. 平凡战术探针：对十三条依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，记录哪个一步证完并判断是否空洞。
9. 见证文件：重跑内核，查 `#print axioms` 无 `sorryAx`，核对每条见证说明的是否就是名字与文档串所称的事；文档串有没有说得比陈述宽。
10. 阻断清单封闭：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名并让文件重新过类型检查。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/`：`REPORT.md`（逐条表、界与实例数、每条否定陈述的见证族与被改写的对象、第 4 项的穷举结果与建议签名、探针、阻断与替换签名、观察）、脚本与日志；有替换或建议追加时放修订后的文件并给 SHA-256，没有阻断就不改文件。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-cex-fm31"`，回复正文第一行写「可冻结 N 条，须改 N 条，须删 N 条，建议追加 N 条」，随后写每条阻断的完整替换签名、第 3 项逐条的判断、第 4 项的结果、观察与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-cex-fm31/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `10cd29857b1805699638177e05324c6cf152c2e5`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。
- 依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办；Orb 盘空间不够拷独占副本时，把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 只读绑定挂载给本任务的 `formal_math/.lake/packages`，收尾卸载。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。不写入库证明。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
