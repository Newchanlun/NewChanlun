# FM-51（#2730）陈述草稿的反例先行：任务书

你是票 #2730（FM-51，M19a 命名假设与条件定理）的非作者核验工位，只做「反例先行」，不写入库证明。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2730 （读票面全文）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。草稿不是你写的（起草方是 `gemini-4-neon`），不带起草方的结论，自己另做穷举与实算。

## 输入

- 分支 `pack/w4-stmts` 提交 `94d49aba16e4d220ff30449b92ba3f2487204465` 的 `pack/w4-stmts/draft/Fm51Stmts.lean`（25 条 `theorem … := by sorry` 加辅助定义，SHA-256 `37d4c5818d03df0207314381a80d858802bed870632326571c26abaed0948e16`）与 `pack/w4-stmts/draft/Fm51Witnesses.lean`（20 条见证，证明体已写完，SHA-256 `b582c9ae8777bcbc0ef5517ed65e4164b4a39d72e37db1f5a7cbfdd11d7548d9`）。未审草稿。
- 起草报告：分支 `wip/fm-pre-research-mirror` 提交 `cb09b3cd739b37ca45857d89a4f0cc393d7fe306` 的 `pre-research/fm-pre-w4-draft-fm51/REPORT.md`，含逐项对照主干的表。先读全文；它是待核对象，不是证据。
- 基线是主干 `2663371682bef0190d9b2f47372d38bd724701f3`。定义在 `formal_math/Chan/Hypotheses/Dynamics.lean`（上游 `Chan/Defs/Limits/`、`Chan/Defs/Dynamics/`、`Chan/Defs/Path/`，代理读数在 `Chan/Proxy/`）；基线上已有的相关证明在 `formal_math/Chan/Proofs/DynamicsCrossing.lean`、`DivergenceLimitsBoundedTerm.lean`、`DivergenceCloseout.lean`、`LivenessBasics.lean`，判例在 `formal_math/ChanTest/DynamicsCrossingWitnesses.lean`、`Closeout2322Witnesses.lean`、`Closeout2322Regressions.lean`、`LivenessWitnesses.lean`，`formal_math/ChanDyn/Thrust.lean`、`ChanDyn/Well.lean`；先读 #2484 的交付记录与 #2669 的对账评论。

## 要核的事

1. **「主干已有」与「部分覆盖」的判断。** 起草方说第 1 项主干已有满足见证 8/9、违反见证 6/9，第 4 项由 `Chan.Proofs.DynamicsCrossing` 的越沿族覆盖，第 6c 项弱安全性由 #2669 入库的定理覆盖，第 5 项主干只有两处 B-17 反模型。读这些陈述本身逐条核对。起草方另报 `thm_returnUnderBudget_refuted_all_deadlines` 实际在 `ChanTest/Closeout2322Witnesses.lean`、`ReturnUnderBudgetStmt` 在 `ChanDyn/Thrust.lean`，票面写的位置有误，核一下。
2. **第 2 项（第 30 课两前提在轨迹层无内容），本任务最要紧的一项。** 五条陈述（`exists_efficient_nonIdentical_market_for_path`、`exists_inefficient_identical_market_for_path`、`path_prop_iff_of_efficient_nonIdentical`、`path_prop_iff_of_fixed_lastTradeValue_nonIdentical`、`nonIdenticalTrading_constrains_no_path`）先读 `TaggedMarket`、`tradePrice`、`EfficientPriceMarket`、`NonIdenticalTrading` 的定义体，判断：结论是否只因 `EfficientPriceMarket` 的估值参数可以任取而平凡成立（若是，平凡在哪一层，是否仍说出了票面的意思）；辅助定义 `lastTradeValue` 是不是为了得到结论新造的估值；「在轨迹层没有内容」最贴近票面的写法是哪一条，其余是否重复。
3. **第 3 项（惯性下的三条界），起草方登记为形状未定，主控已找到出处。** 动力学复核线程（T3 线程 `mcp:launch:51b4d633c01f2577d2b95ef82c39130cc09a07557ce60948d1efb0b885feaab7` 的结论，本机读不到也没关系，要点如下）的原话：「惯性：`|Δ²P| ≤ a`；能证到什么：见顶那根 DIF ≤ 133a、DEA ≤ 161a；DEA 高于 161a 时下一根必续涨；峰值超过该界则见顶前柱子必先翻绿；去掉就出的反例：情形 F（c 逐笔加速到 3.33 后 5 根跌 40，九种口径全部判不背驰）」，并记「精确有理数验算通过：惯性界常数 133 与 161」，参数是 12/26/9、首值播种，核表示 `DIF_t = Σ k_j·ΔP_{t−j}`，`k_j = (25/27)^{j+1} − (11/13)^{j+1}`。验算脚本已丢失。请你：(a) 对照主干 `Chan.Hypotheses.InertiaHyp` 与 `Chan.Proxy.macdSeq`（`MacdParams.firstValue`）的定义，定三条界的陈述形状（「见顶那根」按哪个下标读、DIF 与 DEA 取 `macdSeq` 的哪个字段、`a` 是否就是 `InertiaHyp` 的 `cap`）；(b) 用精确有理数实算 133 与 161 是上确界、取整后的界还是近似值，给出能证的精确常数（若 133、161 本身不成立就照实写，给出成立的常数）；(c) 写成三条 `theorem … := by sorry` 签名加在修订件里，另给「去掉惯性」的反例见证（可照情形 F 的形状写，价格手给）。这几条出自你，会再交另一家族复核。
4. **第 5、6 项。** `crossing_in_quadratic_window`、`crossingWindowBound_satisfies_quadratic`、`crossing_in_closed_window`、`core_hit_in_window_of_step_le_width` 与三条对抗延拓陈述：逐个前提核是否可满足、是否恰好；写清每条是越沿式、落核式还是有时间上界的回到，与主干 D2 的否定结果（`thm_returnUnderBudget_refuted_all_deadlines`）放在一起读不矛盾的原因（例如步长不超过核宽的前提）；对抗延拓三条与主干 `wit_consol_refutes_divReturnsToCenterHyp`、`wit_trend_refutes_divReturnsToCenterHyp` 是否重复。
5. **第 7 项（门禁 14 的正仿射等变）。** 十三条等变与 `halfPeakArea` 陈述：在穷举里核每条的方向（有的只对正缩放、有的对平移也成立）、`0 < a` 的前提是否够、`divReturnsToCenterHyp_posAffine_iff` 对 `s'` 的约束是否恰好表达「仿射映射后的输入」；`mapRestoreAffine` 等辅助定义是不是正确的共轭映射。「依赖闭包不含结论谓词」这一格起草方说已用内核脚本实算为零依赖，核做法。
6. **见证文件。** 20 条见证逐条核：每个命名假设的满足与违反见证说明的是否就是所称的事；去假设反例是否真的只去掉了一个假设、其余前提仍成立；手给的输入是否写明。
7. **每条陈述的共性检查。** 有界穷举找反例（穷举域要包含字段乱填但仍合法的输入、空输入、单元素输入、边界下标）；前提是否可满足、是否有多余或缺少的前提；与票面对应项的意思是否相符；读数函数在缺省或越界时返回什么，结论是否只因缺省值才成立（那样就是空洞，记为与票面意思不符）。平凡战术探针：依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，记录哪个一步证完并判断是否空洞。
8. **见证文件。** 重跑内核，查 `#print axioms` 无 `sorryAx`，核对每条见证说明的是否就是名字与文档串所称的事；文档串有没有说得比陈述宽，手给的输入有没有写明是手给的。
9. **阻断清单封闭**：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名并让文件重新过类型检查。第 1 点查出「主干已有」不属实时，按「缺陈述」处理并给签名，不算对草稿的阻断，但要在回复第一行之后单列。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm51/`：`REPORT.md`（逐条表、穷举的界与实例数、探针、阻断与替换签名、建议追加的签名、观察）、脚本与日志；有替换或追加时放修订后的文件并给 SHA-256，没有就不改文件。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-cex-fm51"`，回复正文第一行写「可冻结 N 条，须改 N 条，须删 N 条，建议追加 N 条」，随后写每条阻断的完整替换签名、「主干已有」不属实的行、观察与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-cex-fm51/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `2663371682bef0190d9b2f47372d38bd724701f3`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。Mac 上同时可能有别的工位在 `/var/tmp/` 下工作，不碰别人的目录与挂载点。
- 依赖：不拷 7.3 G 的副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载，删除前确认没有挂载点。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与修订文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。不写入库证明。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
