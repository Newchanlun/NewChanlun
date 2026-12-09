# FM-41（#2718）陈述草稿的反例先行：任务书

你是票 #2718（FM-41，M17 背驰与区间套）的非作者核验工位，只做「反例先行」，不写入库证明。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2718 （读票面全文）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。草稿不是你写的（起草方是 `gemini-4-neon`），不带起草方的结论，自己另做穷举与实算。

## 输入

- 分支 `pack/w4-stmts` 提交 `15ff392c3dac3036f92b37d83570fd2a0bc6c8f8` 的 `pack/w4-stmts/draft/Fm41Stmts.lean`（25 条 `theorem … := by sorry` 加辅助定义，SHA-256 `7f9d2a52af847da418409e0723329f726f69641e2651698fc4ff3ea1c3c34c18`）与 `pack/w4-stmts/draft/Fm41Witnesses.lean`（11 条见证，证明体已写完，SHA-256 `8fb9ce4070604396b4c25f4d772cea4f8cb1b5fce748e0886c5d4357333329f7`）。未审草稿。
- 起草报告：分支 `wip/fm-pre-research-mirror` 提交 `5d51a49594db113d0f5224314a0fdf11f1269789` 的 `pre-research/fm-pre-w4-draft-fm41/REPORT.md`，含逐项对照主干的表。先读全文；它是待核对象，不是证据。
- 基线是批 5 分支 `proof/fm-w4-batch5` 的提交 `2c89ae26c469cf584fff8c918f937bbfa5173b59`（主干加上 FM-25 尚未合入的两份入库文件），不是主干。定义在 `formal_math/Chan/Defs/Dynamics/Divergence.lean`（上游 `Dynamics/ForceSpec.lean`、`Dynamics/Potential.lean`、`Chan/Defs/Center/`、`Chan/Defs/Level/`、`Chan/Defs/Signal/`，路径与可观测性在 `Chan/Defs/Path/`、`Chan/Defs/Limits/`）；基线上已有的相关证明在 `formal_math/Chan/Proofs/DivergenceCloseout.lean`、`DivergenceLimits*.lean`、`ForceSpecBasics.lean`、`SecondPointCandidates*.lean`，判例在 `formal_math/ChanTest/Closeout2322*.lean`、`Fm2555*Witnesses.lean`、`Fm2556*Witnesses.lean`、`Fm2597*Witnesses.lean`，审计线 `formal_math/Chan/Audit/Math/Fm83*.lean`、`formal_math/Chan/Audit/Separation/Fm83*.lean`；FM-25 的账本夹具在 `formal_math/ChanTest/SignalWitnesses.lean`。先读 #2629（FM-83）的对账评论与 #2296 冻结收尾结论第四节第 5 条（https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7488999637 ）。

## 要核的事

1. **「基线已有」的判断。** 起草方说第 3 项（`divTouchedCore_imp_crossedCore`）、第 4 项（`nestedDivChain_of_strict`、`nestedDivChain_erase`）、第 9b 项（没有背驰的转折）、第 9c 项（区间套不必逐级背驰）由基线完整覆盖，第 2、6 项的不穷尽部分已有判例，第 10 项七个可达真值向量里已有六个。读这些陈述本身逐条核对，写清覆盖到哪里、差在哪里；第 10 项的「七个可达向量」是怎么算出来的也要独立核。
2. **第 1 项（在线背驰由前缀决定），本任务最要紧的一项。** `DivOnline` 的输入本来就是有限列表 `h`，`divOnline_prefix_determined` 在前提 `prefixOf x n = prefixOf y n` 下可能只是改写一步即得，`divOnline_prefixObservable` 也可能按类型平凡成立。请判断：这几条是否空洞（平凡战术探针一步证完的照实记）；票面与 M17 卡片说的「由前缀决定」有没有不平凡的读法（例如以 `Chan.Defs.Path.DelayedCausal` 延迟 0 的形状写，或者对 `analyse` 加上「前缀上的分析与整列上的分析一致」一类前提，或者说明在自由 `DivAnalysis` 下只能是按类型成立）；给出你认为最贴近票面的一种，写成签名并实算。`evalForce_causal`、`forceWeaker_causal`、`passes_causal`、`divJudge_*` 三条同样核是否空洞、与基线 `makesNewExtremeWith_causal`、`s1_with_divJudge_causal` 是否重复。
3. **第 5、6 项（互斥）。** `trendEndClassify` 若只是比较 `confirmedCase?` 的单值返回，`trendEndClassify_disjoint` 按函数的单值性平凡成立；核是否如此，是的话记为「按定义成立」并判断票面「互斥」是否另有不平凡的意思（例如三种情形的条件本身两两矛盾，不靠分派顺序）。`trendDiv_consolDiv_disjoint` 允许两侧方向、力度与比较档都不同，在穷举里核；不穷尽见证 `wit_trendEndClassify_nonexhaustive` 的输入是否合法、是否手给。
4. **第 7 项。** `trendSide_eq_classifyTrend` 不带前提，对任意完成块断言两种读法同值；在小模型上穷举（含两枢紧挨、三枢以上、中枢区间相交等边界）找反例。FM-25 登记过 `classifyTrend` 承认两中枢首尾紧挨的趋势，核这对本项有没有影响。
5. **第 8 项。** `divOnline_two_way_extension` 对任意前缀断言两种延拓都存在：核第二种延拓是否只是空尾段 `[]` 平凡给出（那样与 M17 卡片「既能延拓回中枢，也能延拓出下一个中枢」不是同一件事），第一种延拓在自由 `DivAnalysis` 下是否真对一切输入成立。`no_firstPoint_without_independent_exit`、`confirmedCase_divergentExit_has_independent_exit`、`oldTrend?_implies_post_turn_classification`、`smallDivTriggersBigTurn_implies_sublevel_third`、四条嵌套链陈述，逐条核是否只是定义投影、与票面对应项的意思是否相符；起草方在报告第三节登记的两处「强版不成立」，核其反例。
6. **第 9d 项（循环性的机检呈现）。** 两条 `*_return_by_projection` 本意就是「证明只用投影」，核它们的结论是否确实只是定义的合取分量，文档串有没有把投影说成动力学结论。
7. **见证与夹具。** 新夹具 `sellTrendDivFrame`、`multiBarDivFrame`、`multiBarNestAnalysis` 是否满足 `DivFrame` 的约束、价格序列是否真不退化（面积或斜率类力度在窗口上不全为零）、是否手给；沿用 FM-25 夹具时是否依赖了未公开的定义体。见证文件导入了 `Chan.Audit.Separation.*`，核 `formal_math/verification/` 下的导入方向门禁是否允许 `ChanTest/` 导入 `Chan/Audit/`（主干 `ChanTest/Fm10bChoiceSignal.lean` 有先例，核对规则本身）。
8. **每条陈述的共性检查。** 有界穷举找反例（穷举域要包含字段乱填但仍合法的输入、空输入、单元素输入、边界下标）；前提是否可满足、是否有多余或缺少的前提；与票面对应项的意思是否相符；读数函数在缺省或越界时返回什么，结论是否只因缺省值才成立（那样就是空洞，记为与票面意思不符）。平凡战术探针：依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，记录哪个一步证完并判断是否空洞。
9. **见证文件。** 重跑内核，查 `#print axioms` 无 `sorryAx`，核对每条见证说明的是否就是名字与文档串所称的事；文档串有没有说得比陈述宽，手给的输入有没有写明是手给的。
10. **阻断清单封闭**：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名并让文件重新过类型检查。第 1 点查出「主干已有」不属实时，按「缺陈述」处理并给签名，不算对草稿的阻断，但要在回复第一行之后单列。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm41/`：`REPORT.md`（逐条表、穷举的界与实例数、探针、阻断与替换签名、建议追加的签名、观察）、脚本与日志；有替换或追加时放修订后的文件并给 SHA-256，没有就不改文件。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-cex-fm41"`，回复正文第一行写「可冻结 N 条，须改 N 条，须删 N 条，建议追加 N 条」，随后写每条阻断的完整替换签名、「主干已有」不属实的行、观察与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-cex-fm41/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `2c89ae26c469cf584fff8c918f937bbfa5173b59`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。Mac 上同时可能有别的工位在 `/var/tmp/` 下工作，不碰别人的目录与挂载点。
- 依赖：不拷 7.3 G 的副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载，删除前确认没有挂载点。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与修订文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。不写入库证明。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
