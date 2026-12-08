# FM-50（#2669）陈述草稿的反例先行：任务书

你是票 #2669（FM-50，M18 无限走势与可观测性）的非作者核验工位，只做「反例先行」，不写入库证明。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2669 （读票面全文）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。草稿不是你写的（起草方是 `gemini-4-neon`），不带起草方的结论，自己另做穷举与实算。

## 输入

- 分支 `pack/w4-stmts` 提交 `71d887fd413ec160980edbc898dc7cf59bb67b6a` 的 `pack/w4-stmts/draft/Fm50Stmts.lean`（25 条 `theorem … := by sorry` 加辅助定义，SHA-256 `471885c7748ec95c202bd2d360e9806054bd822a179f5a1ed51332ee855a13fd`）与 `pack/w4-stmts/draft/Fm50Witnesses.lean`（12 条见证，证明体已写完，SHA-256 `6184a763653a6260c2044726c84ab01d77afbb82e62a9035491dd50e4646fd67`）。未审草稿。
- 起草报告：分支 `wip/fm-pre-research-mirror` 提交 `eb557ae63a4532358c6127526d826593745b541e` 的 `pre-research/fm-pre-w4-draft-fm50/REPORT.md`，含逐项对照主干的表。先读全文；它是待核对象，不是证据。
- 基线是主干 `93e86d558563463f1765b880ae1eb91b454ee6b6`。定义在 `formal_math/Chan/Defs/Limits/Liveness.lean`（相关的 `formal_math/Chan/Defs/Path/History.lean`）；主干已有的相关证明在 `formal_math/Chan/Proofs/DivergenceCloseout.lean`、`DivergenceLimitsBoundedTerm.lean`、`HistoryBasics.lean`，审计线在 `formal_math/Chan/Audit/Math/Fm84B37.lean`、`Fm84EmptyTower.lean`。

## 要核的事

1. **「主干已有」的各行。** 起草方说第 3 项两条由 `Chan.Proofs.DivergenceCloseout.weakSafety_imp_unbounded`、`weakSafety_exit_in_third_leg` 完整覆盖，第 5 项 B-37 的字面部分由 `Chan.Audit.Math.Fm84B37` 下的六条完整覆盖，第 4 项的两读法与基本蕴含大部分由 `Chan.Proofs.DivergenceLimitsBoundedTerm` 覆盖。读这些陈述本身核对，前提是否比票面多。
2. **第 1 项（可观测与最终稳定的基本引理）。** 18 条里每条在小模型上核（`InfPath P` 取 `Nat → Fin 2` 或 `Nat → Fin 3`，前缀取有限长度，用可判定的谓词族实算）；`prefixObservable_iExists` 一类对无限并的陈述，量词次序与可数性前提是否恰当；`eventuallyStable_iff_limitStable` 与主干 `Chan.Proofs.HistoryBasics` 里 `LimitStableTo` 的关系是不是直接换名（若是，就是与主干同题，记下来）。见证里「补集与可数交不封闭」两条反例重跑。
3. **第 2 项（新式 `DecompExistsSpec` 对一切规则成立）。** 读 `DecompExistsSpec` 的确切定义。起草方说它对一切规则无条件成立，靠 0 行空塔或 1 行单块塔。判断这条陈述是不是平凡（结论只因规格写得宽而成立），若平凡，写清它平凡在哪，并判断票面这一项是否本来就预期它平凡；不要求你另造更强的版本，但请给出一个更有内容的候选陈述（例如要求塔非空、或要求塔局部规范）在小模型上是真是假。
4. **第 3 项反方向。** `weakSafety_of_unbounded_of_immediate_registration` 的两个前提（价序无最小元、即时登记）是否可满足、是否恰好；默认九段进位规则上 `UnboundedWeakSafetySpec ∧ ¬ WeakSafetySpec` 的分离见证重跑，核它是规格级（对全部路径）还是只对一条路径。
5. **第 4 项（有界终结）。** 读 `BoundedTerminationSpec` 与 `BoundedTerminationPerLayer` 的量词次序，写出两读法的确切形式；四条陈述（两条界单调、共用界与有界按层界的充要刻画、零界不可行）在小模型上找反例；`not_uniform_boundedTermination_of_minThree_tower` 的前提是否可满足，起草方用默认九段进位规则给的两条见证（几何时钟 `3 ^ k`、非空单行塔）是否确实满足前提并推出结论。
6. **第 5 项（b）与第 6 项登记为未决的理由**是否属实：主干 `Chan/Defs/` 里有没有同级监控对象与实际终结次级震荡读取器；有没有 `InfPath P` 上的拓扑或稠密性定义。
8. **每条陈述的共性检查。** 有界穷举找反例（穷举域要包含字段乱填但仍合法的输入、空输入、单元素输入、边界下标）；前提是否可满足、是否有多余或缺少的前提；与票面对应项的意思是否相符；读数函数在缺省或越界时返回什么，结论是否只因缺省值才成立（那样就是空洞，记为与票面意思不符）。平凡战术探针：依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，记录哪个一步证完并判断是否空洞。
9. **见证文件。** 重跑内核，查 `#print axioms` 无 `sorryAx`，核对每条见证说明的是否就是名字与文档串所称的事；文档串有没有说得比陈述宽，手给的输入有没有写明是手给的。
10. **阻断清单封闭**：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名并让文件重新过类型检查。第 1 点查出「主干已有」不属实时，按「缺陈述」处理并给签名，不算对草稿的阻断，但要在回复第一行之后单列。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm50/`：`REPORT.md`（逐条表、穷举的界与实例数、探针、阻断与替换签名、建议追加的签名、观察）、脚本与日志；有替换或追加时放修订后的文件并给 SHA-256，没有就不改文件。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-cex-fm50"`，回复正文第一行写「可冻结 N 条，须改 N 条，须删 N 条，建议追加 N 条」，随后写每条阻断的完整替换签名、「主干已有」不属实的行、观察与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-cex-fm50/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `93e86d558563463f1765b880ae1eb91b454ee6b6`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。Mac 上同时可能有别的工位在 `/var/tmp/` 下工作，不碰别人的目录与挂载点。
- 依赖：不拷 7.3 G 的副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载，删除前确认没有挂载点。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与修订文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。不写入库证明。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
