# FM-32（#2670）陈述草稿的反例先行：任务书

你是票 #2670（FM-32，M12 笔）的非作者核验工位，只做「反例先行」，不写入库证明。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2670 （读票面全文）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。草稿不是你写的（起草方是 `gemini-4-neon`），不带起草方的结论，自己另做穷举与实算。

## 输入

- 分支 `pack/w4-stmts` 提交 `8ad2a9594647c0644f09829004ed243b8058a4c8` 的 `pack/w4-stmts/draft/Fm32Stmts.lean`（36 条 `theorem … := by sorry` 加辅助定义，SHA-256 `188ab3f9afe31142ee614f9403f7a44bfa6fe9e55dd63935c01ecbe64253375f`）与 `pack/w4-stmts/draft/Fm32Witnesses.lean`（15 条见证，证明体已写完，SHA-256 `8946a2752a8210c38f0f33dbd5413e91ef3a4f3d6b2bf63e0fb53dbc2f3f9e11`）。未审草稿。
- 起草报告：分支 `wip/fm-pre-research-mirror` 提交 `a026de91a3369ab39625d72e1ad69f44e097b88a` 的 `pre-research/fm-pre-w4-draft-fm32/REPORT.md`，含逐项对照主干的表。先读全文；它是待核对象，不是证据。
- 基线是主干 `93e86d558563463f1765b880ae1eb91b454ee6b6`。定义在 `formal_math/Chan/Defs/Base/Pen.lean`（上游 `Fractal.lean`、`Kline.lean`，在线语义 `formal_math/Chan/Defs/Path/History.lean`）；主干已有的相关证明在 `formal_math/Chan/Proofs/PenStateMachine.lean`、`PenInvariants*.lean`、`PenBridge.lean`、`PenSublist.lean`、`FractalBasics.lean`、`KlineBasicsDelay.lean`、`KlineBasicsSettled.lean`，审计线在 `formal_math/Chan/Audit/Separation/PenRuleSeparation.lean`、`formal_math/Chan/Audit/Math/MainlinePenRefutations.lean`。

## 要核的事

1. **「主干已有」的各行。** 起草方说第 1 项（解析输出满足 `ValidPenDecomp`）由 `Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp` 等完整覆盖，第 3 项（在线四态及转移）由 `Chan.Proofs.PenStateMachine` 一组定理完整覆盖，第 8 项核心由 `MainlinePenRefutations` 与 `Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule` 覆盖。读这些陈述本身核对，前提是否比票面多（例如是否只对 `klineNormalize` 的输出成立）。
2. **第 7 项（最小确认延迟），本任务最要紧的一项。** 起草方的结论与 FM-30、FM-31 都不同：三类读数在合并与原始两类历史上「无条件延迟真正无界」，理由是前缀上已有的读数在延拓后被抹除（归 `none` 或 `0`）；只在「全相邻成笔」子类上恢复延迟 1。FM-31 的反例先行查出过 6 条「无界」全是定义假象，所以这次请从严：对 13 条无界陈述逐条写出对每个 `k` 都成立的见证历史族，写明前缀上那个已有读数是什么、延拓后变成什么，并判断这是笔解析的真实回溯（已报出的笔被撤销或改写），还是读数起初不存在、计数只增、下标错轴、越界缺省这类假象。另外请自己穷举找有没有有限延迟的「已落定」读数（例如去掉末两笔、或按端点的原始来源末端定位）；起草方说去掉末一笔仍会被深层回溯改写，核这一点。「全相邻成笔」子类的定义是否自然、是否窄到平凡，6 条延迟 1 与 2 条端窗陈述在穷举里是否成立。
3. **第 2 项（已完成的笔不被改写）。** 5 条一般陈述：哪些是否定（去末一笔仍会被改写）、哪些是子类上的肯定；否定的见证是否就是真实回溯；子类是否与第 7 项同一个。
4. **第 4 项（分型边沿只是必要条件）。** 起草方说只在 `requireDisjointFractal = true` 时越过 `fractalEdge` 是必要条件，关闭时不是；两种开关下都不是充分条件。读 `fractalEdge` 与笔规则的定义，在小模型上核两种开关下的必要性与充分性。
5. **第 5 项（三条规则两两分离与最小例）。** 双向分离、单向包含与三条最小长度下界（合并 K 线不超过 5 根全空、原始不超过 6 根老新笔恒空、原始不超过 7 根六单位恒空）：下界要穷举到下界所需的全部长度核为严格；见证重跑。
6. **第 6 项（不存在只看当前 K 线就能判定笔端点的函数）。** 三条陈述的量词形式是否就是票面的意思（存在两个前缀共享最后一根而端点判定不同之类），前提 `[Nontrivial P]` 与 `fm32HasFourOrdered P` 是否恰好。
7. **第 8 项**：起草方两轮内没有找到成立的弱化唯一性条件并给了一条尖锐反例；重跑反例，并判断「限两轮封闸、只保留算法确定性并记录歧义见证」是否已照做。
8. **每条陈述的共性检查。** 有界穷举找反例（穷举域要包含字段乱填但仍合法的输入、空输入、单元素输入、边界下标）；前提是否可满足、是否有多余或缺少的前提；与票面对应项的意思是否相符；读数函数在缺省或越界时返回什么，结论是否只因缺省值才成立（那样就是空洞，记为与票面意思不符）。平凡战术探针：依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，记录哪个一步证完并判断是否空洞。
9. **见证文件。** 重跑内核，查 `#print axioms` 无 `sorryAx`，核对每条见证说明的是否就是名字与文档串所称的事；文档串有没有说得比陈述宽，手给的输入有没有写明是手给的。
10. **阻断清单封闭**：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名并让文件重新过类型检查。第 1 点查出「主干已有」不属实时，按「缺陈述」处理并给签名，不算对草稿的阻断，但要在回复第一行之后单列。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm32/`：`REPORT.md`（逐条表、穷举的界与实例数、探针、阻断与替换签名、建议追加的签名、观察）、脚本与日志；有替换或追加时放修订后的文件并给 SHA-256，没有就不改文件。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-cex-fm32"`，回复正文第一行写「可冻结 N 条，须改 N 条，须删 N 条，建议追加 N 条」，随后写每条阻断的完整替换签名、「主干已有」不属实的行、观察与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-cex-fm32/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `93e86d558563463f1765b880ae1eb91b454ee6b6`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。Mac 上同时可能有别的工位在 `/var/tmp/` 下工作，不碰别人的目录与挂载点。
- 依赖：不拷 7.3 G 的副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载，删除前确认没有挂载点。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与修订文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。不写入库证明。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
