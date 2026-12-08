# FM-22（#2667）陈述草稿的反例先行：任务书

你是票 #2667（FM-22，M7 默认九段进位规则）的非作者核验工位，只做「反例先行」，不写入库证明。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2667 （读票面全文）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。草稿不是你写的（起草方是 `gemini-4-neon`），不带起草方的结论，自己另做穷举与实算。

## 输入

- 分支 `pack/w4-stmts` 提交 `5a58a1949e275feb0a1a73d96ed1fc588e8c8d87` 的 `pack/w4-stmts/draft/Fm22Stmts.lean`（12 条 `theorem … := by sorry` 加辅助定义，SHA-256 `e4bd960c50a37c774b2a58c53f17d6b97398edf95117ca96cd0bc83e7f524394`）与 `pack/w4-stmts/draft/Fm22Witnesses.lean`（8 条见证，证明体已写完，SHA-256 `092caeb91f69ffcfeab6effcab121ef537a3cb560c0b56ce9604c0595935f63e`）。未审草稿。
- 起草报告：分支 `wip/fm-pre-research-mirror` 提交 `7ee55a3ab8c01b76d719e68b02cbcc5c408e3d3d` 的 `pre-research/fm-pre-w4-draft-fm22/REPORT.md`，含逐项对照主干的表。先读全文；它是待核对象，不是证据。
- 基线是主干 `93e86d558563463f1765b880ae1eb91b454ee6b6`。定义在 `formal_math/Chan/Defs/Level/CarryNine.lean`（接口在同目录 `Rule.lean`、`Tower.lean`、`Canonical.lean`）。

## 要核的事

1. **「主干已有」的两行。** 起草方说第 1 项由 `Chan.Proofs.InterfaceLaws.carryNine_interfaceLaws`、`carryNine_default_interfaceLaws` 完整覆盖，第 7 项由 `Chan.Proofs.CanonicalTower.carry_det_param`、`carry_det` 完整覆盖。读这几条的陈述本身，判断是否确实说了票面那一项的意思（第 7 项问的是规则级唯一占优 `Chan.Defs.Level.DeterministicRule`），前提是否比票面多。
2. **第 2 项（延伸界）。** `carryNine_carryBounded` 与默认档的那条：界是多少、对哪些参数档成立，读 `CarryBounded`、`CarryBoundedProp` 与 `CarryNineParams.carryBound` 的定义核对；在小模型上穷举（方向交替段列，段数不超过你算得动的界，价格取少量值，八个参数档都跑）找反例；三条紧性与分离见证重跑并核它们是否就是名字所称的事。
3. **第 3 项（扫描器与离开下标）。** 三条等价陈述里「T 档」「F 档」各指 `firstBreakOrExpand?`、`firstOnlineBreakOrExpand?` 的哪个参数，等价的两边各是什么；穷举找反例，特别看起点、种子越界、段列为空、折线不交替时陈述是否因前提或读数缺省而空洞。起草方说复现了 109,225 条对拍基准，那不算证据，你自己另做。
4. **第 4 项（途径二）。** `earlyTimingPullback_implies_third_and_zZone_expansion` 与 `carryNine_upgrade_cases`：前提是否可满足（给满足全部前提的实例）、结论里的「正式第三类事件」用的是主干哪个声明、「按 `zZone` 为扩展关系」是哪个谓词；穷举找反例。
5. **第 5 项（标准上涨折线）。** `StandardUpPrices` 这个参数化定义是否就是票面「标准上涨折线」的合理读法，有没有窄到只剩一个形状、或宽到含了会升级的折线；两条陈述在你的穷举里是否成立。
6. **第 8 项（塔的移位）。** 三条陈述对全部参数档成立：自己读 `carryScore` 与 `carryNineRule` 的定义核对它们确实不读深度参数；`carryNine_local_canonical_restart_cuts_iff` 与主干 `Chan.Proofs.LevelTowerBasics.local_canonical_restart_cuts_iff` 的关系是不是直接特化。
7. **第 6、9 项登记为未决的理由**是否属实：仓内（`docs/`、`formal_math/sources/`、`evidence/`）有没有第 6 项所需的数据，自己再找一遍。
8. **每条陈述的共性检查。** 有界穷举找反例（穷举域要包含字段乱填但仍合法的输入、空输入、单元素输入、边界下标）；前提是否可满足、是否有多余或缺少的前提；与票面对应项的意思是否相符；读数函数在缺省或越界时返回什么，结论是否只因缺省值才成立（那样就是空洞，记为与票面意思不符）。平凡战术探针：依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，记录哪个一步证完并判断是否空洞。
9. **见证文件。** 重跑内核，查 `#print axioms` 无 `sorryAx`，核对每条见证说明的是否就是名字与文档串所称的事；文档串有没有说得比陈述宽，手给的输入有没有写明是手给的。
10. **阻断清单封闭**：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名并让文件重新过类型检查。第 1 点查出「主干已有」不属实时，按「缺陈述」处理并给签名，不算对草稿的阻断，但要在回复第一行之后单列。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm22/`：`REPORT.md`（逐条表、穷举的界与实例数、探针、阻断与替换签名、建议追加的签名、观察）、脚本与日志；有替换或追加时放修订后的文件并给 SHA-256，没有就不改文件。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-cex-fm22"`，回复正文第一行写「可冻结 N 条，须改 N 条，须删 N 条，建议追加 N 条」，随后写每条阻断的完整替换签名、「主干已有」不属实的行、观察与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-cex-fm22/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `93e86d558563463f1765b880ae1eb91b454ee6b6`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。Mac 上同时可能有别的工位在 `/var/tmp/` 下工作，不碰别人的目录与挂载点。
- 依赖：不拷 7.3 G 的副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载，删除前确认没有挂载点。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与修订文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。不写入库证明。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
