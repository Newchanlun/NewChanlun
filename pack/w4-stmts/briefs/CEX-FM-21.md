# FM-21（#2649）陈述草稿与主干对照的反例先行：任务书

你是票 #2649（FM-21，M6 级别规则、级别塔、规范形）的非作者核验工位，只做「反例先行」与对照复核，不写入库证明。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2649 （读票面全文）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。这是全图风险最高的一张票，起草方的结论是「票面十项里大半主干已有，只需新写 4 条陈述」，这个结论本身是本任务要核的第一对象。

## 输入

- 分支 `pack/w4-stmts` 提交 `29a9825972b92cadf0e53856c40ef88e01e0a573` 的 `pack/w4-stmts/draft/Fm21Stmts.lean`（4 条 `theorem … := by sorry` 加两个辅助定义 `DepthShiftRank`、`DepthShiftAgreement`，SHA-256 `9b2aa40707959e7b82189417a4765bb7d39379deb04134eaf12e90595f8e71bf`）与 `pack/w4-stmts/draft/Fm21Witnesses.lean`（8 条见证，证明体已写完，SHA-256 `a67e34b75512184104bd4cea41c1ccb10c98fb3a4c6ffe76b0986619d84e9e46`）。未审草稿。
- 起草报告：分支 `wip/fm-pre-research-mirror` 提交 `7a2ca5eed44e6b3be9a584812fb63d17e4e40208` 的 `pre-research/fm-pre-w4-draft-fm21/REPORT.md`，含逐项对照表与探针读数。先读全文；它是待核对象，不是证据，穷举与实算自己另做。
- 基线是主干 `10cd29857b1805699638177e05324c6cf152c2e5`。定义在 `formal_math/Chan/Defs/Level/`（`Rule.lean`、`Tower.lean`、`Canonical.lean` 与各规则实例）、`formal_math/Chan/Defs/Alt/CutChain.lean`、`formal_math/Chan/Defs/Limits/Liveness.lean`；主干已有证明在 `formal_math/Chan/Proofs/CanonicalTowerBase.lean`、`CanonicalTowerExistence.lean`、`CanonicalTowerHistory.lean`、`CutChainBasics.lean`、`DirectionReadersStructure.lean`、`InterfaceLaws.lean`、`RealEndpoints.lean`、`SameLevelSearchLead.lean`。

## 要核的事

1. **「主干已有」的每一行是否属实。** 对照表里标「已有」的各行（第 1、2a、3a、3b、3c、5、6b 项，以及第 4、8、9a 项里说已有的部分）：读所引主干定理的陈述本身，判断它是否确实说了票面那一项的意思，前提是否比票面多、结论是否比票面弱，所引全限定名与行号是否正确。逐行给结论：完整覆盖、覆盖但口径不同（写清差在哪）、不覆盖。不覆盖或口径差到改变意思的，写出还缺的陈述（给过类型检查的签名）。
2. **第 5、6 项：唯一性与存在性在现式下是否有内容。** 这是本任务最要紧的一项。起草方说现式局部规范塔切点唯一且不需要规则级唯一占优（`sameCuts_of_localCanonical`），存在性在唯一占优加三段下界下成立（`localCanonical_exists_unique`），票面记的负面结果（`sameLevelRule 0 noCapRule` 在 5→6→0→2→1 上没有规范塔）在现式下反转为「恰有一座空塔」。请自己核三件事：
   - 读 `IsLocalCanonical`、`IsCanonical`、`IsGlobalCanonical`、`IsGlobalCanonicalBy`、`CanonicalUniqueSpec` 的定义，写出各自的确切要求；确认唯一性定理确实不用唯一占优，说明原因（是谓词本身已把选择定死，还是别的）。
   - 票面那条折线在现式与旧式下各自实算一遍（内核），核对见证 `reported_prices_top_checks` 及起草方引用的 `badTop_no_legacy`、`emptyTower_unique` 是否确实给出所称结论。
   - 唯一性是否「为真但退化」：对三个规则实例（默认九段进位、同级别、不设上限，参数取主干已有定理用到的那些），在小规模方向交替输入上穷举，统计唯一的局部规范塔是空塔的输入占多少、其中有多少同时存在非空的合法塔（`ValidDecomp`）；给出最小的几个「有非空合法塔而规范塔为空」的输入。这组读数决定现式规范性是否回答了 M6 卡片要的「每个有限序列恰有一个规范分解」，照实报，不下价值判断。
3. **四条新陈述。** `realized_stage_alternates_iff_odd_nonlast`、`valid_tower_threefold_and_base_width`、`stage_segment_eq_direct_coarsen`、`local_canonical_restart_cuts_iff`：各自在小模型上有界穷举找反例（穷举域要包含字段乱填但仍合法的输入、空基底、单段基底、空塔、顶层与非顶层）；前提是否可满足、是否有多余或缺少的前提；与票面对应项（第 2、4、8、10 项）的意思是否相符。平凡战术探针：依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，记录哪个一步证完并判断是否空洞。
4. **第 10 项（塔的移位）。** `DepthShiftRank` 与 `DepthShiftAgreement` 两个候选定义是否自然、是否恰好是「层深一致」该有的意思，有没有更弱而仍够用的条件；`local_canonical_restart_cuts_iff` 的两个方向是否都需要所列前提。起草方的实例分类（九段进位与不设上限不读层深；同级别保持绝对目标参数时不一致，把目标平移后一致）自己重做探针核对，尤其核对它给的两个反例输入（9 段与 27 段交替折线）。不设上限规则在样本里没有「原后缀仍有行」的正深度重起：判断这是规则的性质还是样本不够，能证或能找到例子就写出来。
5. **第 7 项的形状。** 起草方给了两条静态读法的反例（`confirmation_flag_not_inherited`、`rightmost_completed_blocks_disjoint`），并说时间版与区间套版的陈述形状未定。判断：这两条反例针对的读法是否就是票面「高级别切点的确认不早于低级别」「区间套是层状结构的最右链」的自然读法，还是稻草人；用现行声明（含 `Chan/Defs/Path/History.lean` 的在线语义、`Chan/Defs/Limits/`）能不能写出一个有内容的陈述，能就给过类型检查的签名与小模型穷举结果，不能就写明缺哪个声明。
6. **第 8、9 项。** 分解不变量的候选清单是否有漏（票面举的例子是「哪些结论对全部合法分解都成立」）；两条反例（两棵满覆盖合法树、单段成块时高度无界）所用的规则 `freeExtension`、`singletonRule` 是手构的：核对它们是否确实满足或违反所称的接口律，见证的结论是否就是票面第 9 项那两句。
7. **见证文件。** 重跑内核，查 `#print axioms` 无 `sorryAx`，核对每条见证说明的是否就是名字与文档串所称的事，文档串有没有说得比陈述宽。
8. 阻断清单封闭：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名并让文件重新过类型检查。第 1、2 项查出「主干已有」不属实时，按「缺陈述」处理并给签名，不算对草稿四条的阻断，但要在回复第一行之后单列。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm21/`：`REPORT.md`（第 1 项的逐行结论；第 2 项的三件事与读数表；四条陈述的逐条表、穷举的界与实例数、探针；第 4 至 6 项的判断；阻断与替换签名；建议追加的陈述签名；观察）、脚本与日志；有替换或追加时放修订后的文件并给 SHA-256，没有就不改文件。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-cex-fm21"`，回复正文第一行写「可冻结 N 条，须改 N 条，须删 N 条，建议追加 N 条」，随后写：第 1 项里不属实或口径不同的行；第 2 项的读数；每条阻断的完整替换签名；第 4、5 项的判断；观察与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-cex-fm21/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `10cd29857b1805699638177e05324c6cf152c2e5`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。
- 依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办；Orb 盘空间不够拷独占副本时，把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 只读绑定挂载给本任务的 `formal_math/.lake/packages`，收尾卸载。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。不写入库证明。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
