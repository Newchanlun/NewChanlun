# FM-40c（#2651）：证明阶梯第一级任务书

你是票 #2651（FM-40c，M16c 三分量接口与不变性）的证明工位，做证明阶梯的第一级。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2651 。用简体中文。本任务不需要问主控问题：有不确定的地方照任务书写的默认做法办并在回复里说明；需要等待的事自己轮询，不要发起提问后停下等待。

## 冻结件

孤立分支 `pack/w4-stmts` 提交 `9a68d9f04d03e139ae249fa5e3e6c02ad42b098b`：

- `pack/w4-stmts/Fm40cFrozen.lean`：18 条 `theorem … := by sorry`（`price_shift_nonrest`、`price_posAffine_nonrest`、`price_mirror`、`scheduledSpeed_shift`、`scheduledSpeed_posAffine`、`scheduledSpeed_mirror`、`forceWeaker_strict_implies_nonStrict`、`makesNewExtreme_strictMono`、`progresses_strictMono`、`bounds_strictMono`、`touches_mapEmb`、`trendSide_mapEmb`、`matchesWindow_mapEmb`、`dip_readings_all`、`dip_positiveVariation_gap`、`dip_jump_in_every_neighborhood`、`impulseIn_posVar_linear_on_common_branch`、`impulsePre_posVar_linear_on_common_branch`）加辅助定义，SHA-256 `562394736aaed07e5e3271a712fd1c0e87c6cbedbde5384c2a12a44b10a1eff2`。入库为 `formal_math/Chan/Proofs/ForceSpecBasics.lean`，命名空间照文件。
- `pack/w4-stmts/Fm40cWitnesses.lean`：35 条见证与 1 条辅助定理，证明体已写完，SHA-256 `f746672d9dac0e33089a86041320331ad9d0cc642a79373db8dc6eb31f612d76`。入库为 `formal_math/ChanTest/ForceSpecWitnesses.lean`；它导入的是草稿模块名 `Fm40cStmts`，把那一行导入改成 `Chan.Proofs.ForceSpecBasics`，其余一个字都不改，并在回复里写明改了哪一行。
- `pack/w4-stmts/Fm40cOnlineWitness.lean`：反例先行工位另写的一条闭见证 `observed_entry_can_flip_online`（同一分析接口给出有效帧、比较窗不变时，严格保序换价使 `DivOnline` 由真变假），SHA-256 `ab33a7013a67a64ac0f5939f5d427762c442c97e0d8ee4bf01d157ea888fcbe9`。这是草稿体例（非 `module` 文件，命名空间 `IndependentOnline`）。附加任务：把它的内容并进 `formal_math/ChanTest/ForceSpecWitnesses.lean` 的末尾，放在命名空间 `ChanTest.ForceSpecWitnesses` 里，导入按入库文件的体例改写；`observed_entry_can_flip_online` 的陈述一个字不改，与见证文件里已有的声明重复的辅助定义（例如 `hinge`）不重复定义、直接用已有的，其余辅助定义照抄，重名的加后缀 `Online`。并进去之后编不过且两轮内修不好，就不并，在回复里写明卡在哪里；这一项不影响其余交付。

取法：`gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/<文件>?ref=9a68d9f04d03e139ae249fa5e3e6c02ad42b098b" -H "Accept: application/vnd.github.raw" > <文件>`；核对 SHA-256，对不上就停下报告。

两份报告都在分支 `wip/fm-pre-research-mirror`，先读：起草报告 `pre-research/fm-pre-w4-draft-fm40c/REPORT.md`（提交 `18942645bada1c297d120294480edc2b2f04853b``，有逐条陈述写之前的实算与证明思路的线索）；非作者反例先行 `pre-research/fm-pre-w4-cex-fm40c/REPORT.md`（提交 `3f519020ee2733c248684114c9a848cc33a12eef``，有三条谓词的确切读法、54 格核对表与各条的穷举结果）。

提示。前六条是对窗口与历史全称的等变或不变陈述：先展开 `evalForce`、`readSamples`、`ForceRecipe.atWindow` 看读数怎么由势函数的采样列算出，主干 `Chan.Proofs.StructImpulseBasics` 里已有采样列层面的 `readSamples_shift`、`readSamples_scale` 等引理可以直接用，缺前驱或读不出值的分支要单独处理。六条形态陈述多半是把 `StrictMono` 或 `OrderEmb` 穿过 `List.map` 与比较，主干 `Chan.Proofs.InterfaceLaws` 里换价的 `*_mapEmb` 引理是同类写法。带参数回吐量 `e` 的三条不能指望 `decide`，按报告里的闭式逐项算。两条分片线性照主干 `Chan.Proofs.StructImpulseBasics.impulseZero_posVar_linear_on_common_branch` 的证法，报告说它们可由该定理与同文件第 356 行附近的定理组合得到。

## 铁规

1. 每条定理与判例的名字、绑定元（名字、次序、显隐）与类型须与冻结件逐条一致；辅助定义的定义体照抄。可以加 `private` 辅助引理；入库文件里不加冻结件以外的公开声明。文件头的 `module`、`public import`、`@[expose] public section` 与 `variable` 行照冻结件，按需增加 `import`（只导入用到的子模块，不写 `import Mathlib`）。辅助定义放 `@[expose] public section`，定理放 `public section`，写法照 `formal_math/Chan/Proofs/` 里现有文件。
2. 证不出不改陈述。每条至多认真试两轮；仍证不出就不放进入库文件（入库文件里不得有 `sorry`），在回复里按「不可证报告」写：定理名、卡住的子目标（贴 Lean 的目标状态）、试过的策略、是否怀疑陈述为假（给反例候选与它的 `decide` 结果）。
3. 禁用 `axiom`、`sorry`、`admit`、`native_decide`、`unsafe`、`extern`、`implemented_by`、`partial`、局部 `set_option linter`、`#eval`。Mathlib 名称先 `#check` 再用。
4. 只新增上面两个入库文件，并在需要时把它们登记进对应的聚合入口（照现有 `Chan/Proofs`、`ChanTest` 文件是怎么被 `formal_math/Chan.lean` 等入口导入的来做，先读入口再动）。不改 `formal_math/Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`、`Chan/Audit/`、`statement-lock.json`、`formalization.yaml`、`HISTORY.md`、`lakefile.toml`、`lake-manifest.json`、`lean-toolchain`，不改主干已有的证明与测试文件，不碰 `formal_math/` 以外的文件，严禁触碰旧目录 `formal/`。
5. 文档串：冻结件里已有的照抄；新写的只用一两句如实转述该声明的前提与结论。不写概括句，不写「全部」「均」「仅当」「最小」「主干已有」「本 PR」这类词，不新增课行号。充分条件不写成必要条件，带前提的不写成无条件。

## 检出与分支

- 你在 Mac（Apple Silicon）上，起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不要在里面做任何写操作。工作目录自己建：在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-l1-fm40c/` 里做无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），之后全部在这个克隆里做。不下载整仓压缩包。
- 只读且不得修改：主检出（也不得在其中 `git fetch` 或建工作树）、`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不跑 `cargo`、`rustc`。
- 基线是主干 `10cd29857b1805699638177e05324c6cf152c2e5`，冻结陈述导入的模块都已在主干。从这个提交建分支 `proof/fm-w4-fm40c`，在上面做。只新增两个入库文件。
- 提交身份一律 `-c user.name="逢亮" -c user.email="221749430+xy7365527-lang@users.noreply.github.com"`。提交说明用中文，首行形如 `proof(formal_math): #2651 力度配方的平移、正仿射与镜像判定，严格档与非严格档，保序非仿射反例，结构冲量的回吐量公式`，末行写 `作者模型：gemini-4-neon。`。每证完一条就提交一次；任务可能被打断后续跑，续跑时先清点检出与任务目录里已有的东西再接着做。
- 完成后把分支推到 `origin`。不开 PR，不合入，不评论或改动任何 issue 与 PR。

## 编译

- 先 `df -h` 写进回复。在 OrbStack 的 Linux 里用 Lean 4.36.0。依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办；空间不够拷独占副本时把只读金源用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂给本任务的 `formal_math/.lake/packages`，在回复里写明用的是哪一种，收尾卸载并清理（删除前确认没有挂载点）。Lake 若要写依赖目录或开始编译 Mathlib，立刻中止并报告。严禁从源码编译 Mathlib。
- 外置盘 `/Volumes/AgentStorage` 空间紧：上面只放任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm40c`（报告、日志、脚本），构建产物放 Orb 原生盘。
- 开发时用 `lake build --wfail <目标模块>` 循环。交卷前在分支头上跑一次全包 `lake build --wfail`（内存紧就把 `LEAN_NUM_THREADS` 调到 4 或更低），退出码须为 0。本任务不跑七步闸门。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；后台任务没结束前不结束回合。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-l1-fm40c"` 并回报镜像提交。

## 回复

直接写在回复正文里（主控跨机读不到 Mac 的路径）：逐条表（定理名、结果、证明行数、第几轮）与统计（18 条里证出几条，见证文件过了几条，附加见证并进去没有）；每条未证出项的不可证报告；分支名、头提交、你自己那几个提交的 SHA、两个入库文件各自的行数、见证文件改了哪几行、全包 `lake build --wfail` 的退出码、依赖方式、镜像提交。最后一行写 `RESULT: proof/fm-w4-fm40c，<头 SHA>，证出 <数>/18，lake build --wfail 退出 <码>`。所有输出不用破折号，不用装饰性表情符号，不打印任何凭据。
