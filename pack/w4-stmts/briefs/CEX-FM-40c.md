# FM-40c（#2651）陈述草稿的反例先行：任务书

你是票 #2651（FM-40c，M16c 三分量接口与不变性）的非作者核验工位，只做「反例先行」，不写入库证明。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2651 （读票面全文）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 输入

- 分支 `pack/w4-stmts` 提交 `5df598e3c815a1cc1677298fd905b97aea71053b` 的 `pack/w4-stmts/draft/Fm40cStmts.lean`（18 条 `theorem … := by sorry` 加辅助定义，SHA-256 `562394736aaed07e5e3271a712fd1c0e87c6cbedbde5384c2a12a44b10a1eff2`）与 `pack/w4-stmts/draft/Fm40cWitnesses.lean`（35 条见证与 1 条辅助定理，证明体已写完，SHA-256 `f746672d9dac0e33089a86041320331ad9d0cc642a79373db8dc6eb31f612d76`）。未审草稿。
- 起草报告：分支 `wip/fm-pre-research-mirror` 提交 `18942645bada1c297d120294480edc2b2f04853b` 的 `pre-research/fm-pre-w4-draft-fm40c/REPORT.md`。可以读，但不要拿它的实算当证据，自己另做。
- 基线是主干 `10cd29857b1805699638177e05324c6cf152c2e5`。定义在 `formal_math/Chan/Defs/Dynamics/ForceSpec.lean`、`Potential.lean`、`StructImpulse.lean`、`Divergence.lean`；主干已有的相关证明在 `formal_math/Chan/Proofs/StructImpulseBasics.lean`、`DivergenceLimitsExtremeRef.lean`、`DivergenceCloseout.lean`，见证在 `formal_math/ChanTest/StructImpulseWitnesses.lean`。FM-40b 留给本票的两项的背景见 https://github.com/Newchanlun/NewChanlun/issues/2625#issuecomment-7511565936 。

## 十八条陈述（按票面项）

- 第 1 项（配方判定表）：`price_shift_nonrest`、`price_posAffine_nonrest`、`price_mirror`、`scheduledSpeed_shift`、`scheduledSpeed_posAffine`、`scheduledSpeed_mirror`；不成立的格在见证文件里。辅助定义 `pricePotential`、`scheduledSpeedPotential`、`unitSpeedPotential`、`clippedPotential`。
- 第 2 项：`forceWeaker_strict_implies_nonStrict`。
- 第 3 项：见证文件里的保序非仿射反例与 1 条保序辅助定理。
- 第 4 项：`makesNewExtreme_strictMono`、`progresses_strictMono`、`bounds_strictMono`、`touches_mapEmb`、`trendSide_mapEmb`、`matchesWindow_mapEmb`，辅助定义 `mapWindowPrices`。
- 第 5 项：见证文件里的实例两两分离。
- 第 6 项：`dip_readings_all`、`dip_positiveVariation_gap`、`dip_jump_in_every_neighborhood`、`impulseIn_posVar_linear_on_common_branch`、`impulsePre_posVar_linear_on_common_branch`，辅助定义 `CommonSpeedBranch`、`pricedLeg`、`dipWindow`、`mergedDipWindow`。

## 要核的事

1. **判定表是否完整、是否如实。** 这是本任务最要紧的一项。自己读 `ForceSpec`、`ForceRecipe`、`ReadingKind`、`EndpointConv`、`CausalPotential` 与三条谓词 `ReadingShiftInvariant`、`PositiveAffineEquiv`、`ReadingMirrorSymmetric` 的定义，写出每条谓词的确切要求（对哪些窗口、哪些历史全称，缺前驱或读不出值时算成立还是不成立）。起草方说配方空间是 18 种配方、54 格：自己把配方空间列一遍，核对 54 格每一格是有一般陈述还是有见证，有没有漏格，有没有某一格的一般陈述与见证互相矛盾。对标「成立」的每一格，在小规模具体数值上穷举找反例（历史长度不超过 5 或 6、价格取少量有理数、窗口取全部合法取值，含单点窗、首窗缺前驱、越界窗）；对标「不成立」的每一格重跑见证。陈述里的前提（例如 `nonrest` 排除从静止起算）是否恰好：写强了（排除了其实成立的格）或写弱了都记下来。
2. **辅助定义是否就是它名字说的东西。** `scheduledSpeedPotential` 与主干结构冲量的三种起算口径是什么关系：它是主干已有对象的包装，还是起草方另造的势；如果是另造的，判定表对主干现有的力度实例说明了什么、没说明什么，写清楚。`clippedPotential` 作为反例势是否满足 `CausalPotential` 的要求。`pricePotential` 是否就是票面记的那个反例里的「势为恒等」，票面那组数（价格 1 得 1，平移到 2 得 2）自己实算一遍。
3. **第 2 项。** 读 `ForceCompareMode` 与 `forceWeaker`，在小规模数值上穷举核「严格档蕴含非严格档」，注意任一侧读不出值时两档各取什么；反向不成立的见证重跑。
4. **第 3 项。** 反例是否在现行声明上构造、用的是哪个比较谓词、变换是否确实严格保序且非仿射、「结论翻转」翻的是哪个谓词的真假；前后力度 `(2, 3/2)` 变为 `(2, 3)` 自己实算。判断它是否回答了票面「保序但非仿射的变换翻转背驰结论」。
5. **第 4 项六条。** 每条在小规模数值上穷举找反例（保序映射取几种具体的严格增函数，含非仿射的）；`StrictMono` 与 `OrderEmb` 两种前提的用法是否一致、是否有哪条其实只需要更弱的前提或需要更强的前提。起草方说「换价后重新分解」未定：判断这六条合起来对票面「形态谓词对严格保序变换不变」覆盖到哪里，没覆盖的是什么。
6. **第 6 项五条。** `dipWindow`、`mergedDipWindow` 是否就是主干闭判例（`readings_jump_across_merge`、`dip_formula_closed`、`uniform_gap_closed`）所用构造的参数化：把回吐量取成主干闭判例里的具体值，读数是否与主干判例一致。`dip_jump_in_every_neighborhood` 说的「不连续」是哪两个读数在什么意义下的跳差，量词顺序是否正确（对每个邻域存在回吐量，还是存在一个跳差下界对所有回吐量成立）。两条分片线性：`CommonSpeedBranch` 的定义是否与主干 `impulseZero_posVar_linear_on_common_branch` 的同支条件一致；在小规模数值上穷举找反例，穷举域要包含零增量、前驱缺失、端价相等的情形。
7. 平凡战术探针：对十八条依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`、`linarith`，记录哪个一步证完并判断是否空洞。
8. 见证文件：重跑内核，查 `#print axioms` 无 `sorryAx`，核对每条见证说明的是否就是名字与文档串所称的事；文档串有没有说得比陈述宽；实例两两分离的 153 对是否确实都覆盖。
9. 阻断清单封闭：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名并让文件重新过类型检查。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm40c/`：`REPORT.md`（三条谓词的确切读法；54 格的核对表；逐条表、穷举的界与实例数；探针；阻断与替换签名；观察）、脚本与日志；有替换时放修订后的文件并给 SHA-256，没有阻断就不改文件。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-cex-fm40c"`，回复正文第一行写「可冻结 N 条，须改 N 条，须删 N 条」，随后写每条阻断的完整替换签名、第 1 与第 2 项的判断、观察与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-cex-fm40c/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `10cd29857b1805699638177e05324c6cf152c2e5`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。
- 依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办；Orb 盘空间不够拷独占副本时，把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 只读绑定挂载给本任务的 `formal_math/.lake/packages`，收尾卸载。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。不写入库证明。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
