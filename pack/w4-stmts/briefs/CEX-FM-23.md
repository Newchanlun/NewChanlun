# FM-23（#2668）陈述草稿的反例先行：任务书

你是票 #2668（FM-23，M8 同级别与不设上限对照实例）的非作者核验工位，只做「反例先行」，不写入库证明。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2668 （读票面全文）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。草稿不是你写的（起草方是 `gemini-4-neon`），不带起草方的结论，自己另做穷举与实算。

## 输入

- 分支 `pack/w4-stmts` 提交 `69f16c539018ef27675d27e45916ea967ff6f81a` 的 `pack/w4-stmts/draft/Fm23Stmts.lean`（25 条 `theorem … := by sorry` 加辅助定义，SHA-256 `3848319147d38f7509659808232d33b2b4d97feca168456defa9cf30439a5379`）与 `pack/w4-stmts/draft/Fm23Witnesses.lean`（11 条见证，证明体已写完，SHA-256 `8caef78b456fe7be914604bb50f5c280b7ed7d48603dae5dbb0fdc28de640f2f`）。未审草稿。
- 起草报告：分支 `wip/fm-pre-research-mirror` 提交 `3c64a937c96fee5e147e5f09234fde6837d6f20f` 的 `pre-research/fm-pre-w4-draft-fm23/REPORT.md`，含逐项对照主干的表。先读全文；它是待核对象，不是证据。
- 基线是主干 `93e86d558563463f1765b880ae1eb91b454ee6b6`。定义在 `formal_math/Chan/Defs/Level/SameLevel.lean`、`NoCap.lean`（接口在同目录 `Rule.lean`、`Tower.lean`、`Canonical.lean`）；主干已有的相关证明在 `formal_math/Chan/Proofs/InterfaceLaws.lean`、`CanonicalTowerBase.lean`、`CanonicalTowerExistence.lean`、`CanonicalTowerHistory.lean`、`LevelTowerBasics.lean`。

## 要核的事

1. **「主干已有」的各行。** 起草方说第 1a 项（同级别规则接口律）、第 2 项（规范塔若存在则唯一）、第 3a 项（不设上限规则的接口律）主干已完整覆盖，并说 `InterfaceLaws` 只含五项、不含延伸界。读 `Chan.Defs.Level.InterfaceLaws` 的定义与所引各条的陈述核对；起草方说主干 `ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct` 不是第 5 项要的东西，核这一判断。
2. **延伸界（第 1b、3b 项）。** 同级别规则的界 3 与一般界、正深度委托不设上限时的反面定理、不设上限规则不满足 `CarryBoundedProp` 与 `BlockLengthBounded` 的一般否定定理：读 `CarryBounded`、`CarryBoundedProp`、`BlockLengthBounded` 的定义，小模型上穷举找反例；12 段见证重跑。
3. **第 4 项（永久震荡）。** 起草方用 `AllExtendInitialCore`、`oscAltSeq`、`oscZigzag` 定了「永久震荡」的形状并说不设上限规则在这类输入上连深度 0 都不闭块、得唯一空塔。判断这个形状是否就是票面「永久震荡」的合理读法，有没有窄到只剩一族手构输入；三条一般定理在你的穷举里是否成立；对比见证（九段进位在同一输入上升级）重跑。
4. **第 5 项（三实例分块不同的最小例）。** 三种口径的严格下界定理（一般交替段列 4 段、共端折线 5 段、三者均非空 6 段）：下界是否确实是严格下界（再少一段时三个实例是否必有两个分块相同），穷举要覆盖到下界所需的全部长度；配对最小见证重跑。
5. **第 6 项两条负面结果。** 6a：现式一般空塔定理与旧式一般无塔定理各自的前提是否可满足、是否恰好（旧式一条带「后续存在成核位置」前提）；6b：「长度不超过 4 不闭块」与「现式旧式均为空塔」两条一般定理在穷举里是否成立，连续突破与跳空突破两条见证重跑。
6. **第 7 项（塔的移位）。** 不设上限规则两条（`DepthShiftRank`、`DepthShiftAgreement`）对每个 `k`；同级别规则不平移目标时的一般否定定理（对任意目标 `d`、委托 `sub` 与 `0 < k`），核它对 `d = 0`、`sub` 取静默规则等边界情形是否仍成立；平移目标且委托匹配的 7 条条件与特化定理，前提是否可满足、是否恰好，`k ≤ d`、`k = d`、`d < k` 三种情形各在小模型上核。
8. **每条陈述的共性检查。** 有界穷举找反例（穷举域要包含字段乱填但仍合法的输入、空输入、单元素输入、边界下标）；前提是否可满足、是否有多余或缺少的前提；与票面对应项的意思是否相符；读数函数在缺省或越界时返回什么，结论是否只因缺省值才成立（那样就是空洞，记为与票面意思不符）。平凡战术探针：依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，记录哪个一步证完并判断是否空洞。
9. **见证文件。** 重跑内核，查 `#print axioms` 无 `sorryAx`，核对每条见证说明的是否就是名字与文档串所称的事；文档串有没有说得比陈述宽，手给的输入有没有写明是手给的。
10. **阻断清单封闭**：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名并让文件重新过类型检查。第 1 点查出「主干已有」不属实时，按「缺陈述」处理并给签名，不算对草稿的阻断，但要在回复第一行之后单列。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm23/`：`REPORT.md`（逐条表、穷举的界与实例数、探针、阻断与替换签名、建议追加的签名、观察）、脚本与日志；有替换或追加时放修订后的文件并给 SHA-256，没有就不改文件。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-cex-fm23"`，回复正文第一行写「可冻结 N 条，须改 N 条，须删 N 条，建议追加 N 条」，随后写每条阻断的完整替换签名、「主干已有」不属实的行、观察与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-cex-fm23/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `93e86d558563463f1765b880ae1eb91b454ee6b6`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。Mac 上同时可能有别的工位在 `/var/tmp/` 下工作，不碰别人的目录与挂载点。
- 依赖：不拷 7.3 G 的副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载，删除前确认没有挂载点。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与修订文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。不写入库证明。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
