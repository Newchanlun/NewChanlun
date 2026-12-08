# FM-40b（#2625）冻结前的增量反例先行：任务书

你是票 #2625（FM-40b）的非作者核验工位，只核上一轮专审工位（Mac `gpt-6.2-astra`）自己新写的那部分，通过后主控冻结。票面：https://github.com/Newchanlun/NewChanlun/issues/2625 。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 输入

- 本分支 `pack/w4-fm40b` 的 `r3/StructImpulseBasics.lean`（60 条 `theorem … := by sorry`，SHA-256 `ac9c27fc5cbfc328e6c3e4ac70da259d5c348f229c32462c9d82ffd4da335a5b`，入库路径 `formal_math/Chan/Proofs/StructImpulseBasics.lean`）与 `r3/StructImpulseWitnesses.lean`（23 条判例，证明体已写完，SHA-256 `3f086c158e0e5cbc79187f4330d9077a1db7ccacedf485dada8873be1901f7a4`，入库路径 `formal_math/ChanTest/StructImpulseWitnesses.lean`，它导入前一个模块）。主控已在本机把两个文件放到入库路径上编过。
- 专审报告：分支 `wip/fm-pre-research-mirror` 提交 `33fc458abce17f57b809ad3bb8acf904599732b0` 的 `pre-research/fm-pre-w4-shape-fm40b/REPORT.md`。先读它，但不要拿它的结论当证据：你的检查要自己做。
- 基线：主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`。

## 核验对象（只这些）

证明文件第五节「端点三难」里新写或改写的部分：
- 定义 `EndpointReading`、`WindowLocal`、`CutAdditive`、`SingleZero`、`sumSingles`、`compensated`。
- 定理 `endpoint_trilemma`（改写）、`cutAdditive_all_singles_zero`、`single_scopes_agree_on_local`、`inside_profile`、`sumSingles_profile`、`incoming_profile`、`fixed_rest_profile`、`compensated_profile`、`incoming_at_first`、`incoming_same_value_iff`。

判例文件里专审工位新增的 13 个声明：`inside_cut_fails_both`、`summed_singles_separate`、`incoming_separates_scopes`、`fixed_rest_fails_both`、`compensated_zero_separates`、`raw_unimodal_positive_peak_is_insufficient`、`common_branch_nontrivial`、`dip_formula_closed`、`uniform_gap_closed`、`caseBPathReadings`、`caseCPathReadings`、`caseB_original_comparators`、`caseC_original_comparators`。

## 对每条定理

1. 有界穷举找反例。读数 `F : ℚ → ImpulseWindow → ℚ` 这类函数参数用小值域函数表枚举（自己定界并写进报告，不要照抄专审用的界）；窗用 1 至 3 段、小有理数价格、两种历时，包含字段乱填但仍合法的输入。四条带全称参数的 `…_profile`（对任意 `k`、`d`、`test` 或 `s`）要对参数的每个取值分别检查：尤其 `¬ CutAdditive`、`¬ SingleZero test`、`¬ WindowLocal` 这些否定式，对每个参数取值都要有具体的违反实例，给不出实例的参数取值就是反例候选。
2. 平凡战术探针：依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，记录哪个一步证完，并判断是否空洞。
3. 读陈述：三个谓词是否就是总计划那句话的三条要求（「只依赖段内、相邻可加、单笔取零，三条同时成立时力度恒为零。由此区分 `L_in`、`L_pre`、`L_zero` 三种读数」）；`SingleZero` 用 `Option` 参数把两种口径并列是否写对了（`none` 查所有来速，`some s` 只查 `u = s w.first`）；`endpoint_trilemma` 对任意 `test` 成立这一点，与 `cutAdditive_all_singles_zero` 说的「`none` 口径下局部性是冗余前提」是否自洽；`CutAdditive` 里后窗以前窗末段速度为来速，是否就是 `impulsePre` 的左闭约定。
4. 阻断清单封闭：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名并让文件重新过类型检查。

## 对 13 个判例声明

各自说明的是否就是文档串或名字所称的事；输入窗是否合法且由价格经主干定义算出；`caseB`、`caseC` 两条用到 `Chan.Proxy.macdSeq`，核对它们比较的确是同一价格列上的结构读数与红柱和。重跑内核并查 `#print axioms` 无 `sorryAx`。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-delta-fm40b/`：`REPORT.md`（逐条表、界与实例数、每个参数取值的违反实例、探针结果、阻断与替换签名、观察）、脚本与日志；若有替换，放修订后的两个文件并给 SHA-256。没有阻断就不要改文件。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-delta-fm40b"`，回复正文第一行写「可冻结」或「有阻断」，随后写统计、每条阻断的完整替换签名、观察与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-delta-fm40b/`：无 blob 稀疏浅检出基线提交（`git clone --filter=blob:none --no-checkout --depth 1 https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`，`git fetch --depth 1 origin 37cb70ab3d02c490e6c244e5d694de530c5bad6b pack/w4-fm40b`），把两个文件放到上面写的入库路径再编。`/var/tmp/fm-pre-w4-shape-fm40b/` 或 `/var/tmp/fm-pre-w4-cex-fm40b/` 若还在且构建产物可用，核对检出的是基线后可以复用来省冷编。不下载整仓压缩包。收尾清理自己建的目录。
- 依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办。Lake 若要写金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。不写入库证明。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
