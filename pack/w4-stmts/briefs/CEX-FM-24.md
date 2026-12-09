# FM-24（#2695）陈述草稿的反例先行：任务书

你是票 #2695（FM-24，M9 走势类型）的非作者核验工位，只做「反例先行」，不写入库证明。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2695 （读票面全文）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。草稿不是你写的（起草方是 `gemini-4-neon`），不带起草方的结论，自己另做穷举与实算。

## 输入

- 分支 `pack/w4-stmts` 提交 `41624b532a9866fc1f4cd33afa6a537b23679ac3` 的 `pack/w4-stmts/draft/Fm24Stmts.lean`（25 条 `theorem … := by sorry` 加辅助定义，SHA-256 `9a623006ce01a82e9e1c336a449df33593799b069044b2f3e8338da8d6006a73`）与 `pack/w4-stmts/draft/Fm24Witnesses.lean`（17 条见证，证明体已写完，SHA-256 `8667e7da06962026ea25c4029c898526286203cba37ba51782d111ec835582e2`）。未审草稿。
- 起草报告：分支 `wip/fm-pre-research-mirror` 提交 `441e764b4484b9a85cebd051759566d8af799473` 的 `pre-research/fm-pre-w4-draft-fm24/REPORT.md`，含逐项对照主干的表。先读全文；它是待核对象，不是证据。
- 基线是主干 `df15b54b2ff28dc41614e80c141cd0f662aa8b10`。定义在 `formal_math/Chan/Defs/Level/TrendType.lean`（上游 `Center/`、`Level/` 同目录文件）；主干已有的相关证明在 `formal_math/Chan/Proofs/DirectionReadersStructure.lean`、`SecondPointCandidatesMirror.lean`（两处私有的 `classifyTrend_dual`）、`CenterBasics.lean`，审计线 `formal_math/Chan/Audit/Math/LiteralRefutations.lean`（B-23）。

## 要核的事

1. **「主干已有」与「主干缺」的判断。** 起草方说第 5 项（B-23）由 `Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral` 覆盖，第 4 项只有两处私有定理、缺公开版。读这些陈述本身核对。
2. **第 1 项（`classifyTrend` 有值的充要条件）。** 读 `classifyTrend` 的定义，在小模型上穷举（中枢列长度 0 到 4，核与外缘取少量值，方向两种）核 7 条充要与无值定理；起草方给的「全向下成核仍判上涨」见证说明 `classifyTrend` 不看成核段方向，核实并判断各条陈述与文档串有没有把这一点写反。
3. **第 2 项。** 起草方用零中枢完成块否证了「每个完成块恰属一类」的无前提版：核这个见证是否就是票面那句话的自然读法的反例（零中枢的完成块在现行声明下是否合法、是否会真的出现）。
4. **第 3 项（趋势至少五段）。** 起草方的结论是更强的紧界：一般段列与 `AltSeq` 至少 6 段、共端 `Zigzag` 至少 7 段。核「段」的读法是否就是票面的意思；三条一般定理在穷举里是否成立、三条紧性见证是否真紧；票面写「五段」而实际是六、七，这个差异要在报告里写清来源。
5. **第 4 项（对偶）。** `finishedDual` 是起草方新构造的，核它是不是 `Finished` 的合理对偶（段方向、价格取反、核与外缘是否随之变换），6 条对偶定理在穷举里是否成立。
6. **第 6、7 项。** `finished_decomp_exists_iff`（有限段列的存在性充要条件）、`classifyTrend_isSome_imp_len_ge_three`、`next_classified_block_exists_of_canSeed`（交替性的有限条件版）、两条「第三个与第一个重叠」定理与 `classifyTrend_eq_none_of_adjacent_expandsWith`：逐条穷举，核前提是否可满足、是否恰好，与票面原话是否相符；交替性完整版登记为形状未定的理由是否属实。
8. **每条陈述的共性检查。** 有界穷举找反例（穷举域要包含字段乱填但仍合法的输入、空输入、单元素输入、边界下标）；前提是否可满足、是否有多余或缺少的前提；与票面对应项的意思是否相符；读数函数在缺省或越界时返回什么，结论是否只因缺省值才成立（那样就是空洞，记为与票面意思不符）。平凡战术探针：依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，记录哪个一步证完并判断是否空洞。
9. **见证文件。** 重跑内核，查 `#print axioms` 无 `sorryAx`，核对每条见证说明的是否就是名字与文档串所称的事；文档串有没有说得比陈述宽，手给的输入有没有写明是手给的。
10. **阻断清单封闭**：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名并让文件重新过类型检查。第 1 点查出「主干已有」不属实时，按「缺陈述」处理并给签名，不算对草稿的阻断，但要在回复第一行之后单列。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm24/`：`REPORT.md`（逐条表、穷举的界与实例数、探针、阻断与替换签名、建议追加的签名、观察）、脚本与日志；有替换或追加时放修订后的文件并给 SHA-256，没有就不改文件。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-cex-fm24"`，回复正文第一行写「可冻结 N 条，须改 N 条，须删 N 条，建议追加 N 条」，随后写每条阻断的完整替换签名、「主干已有」不属实的行、观察与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-cex-fm24/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `df15b54b2ff28dc41614e80c141cd0f662aa8b10`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。Mac 上同时可能有别的工位在 `/var/tmp/` 下工作，不碰别人的目录与挂载点。
- 依赖：不拷 7.3 G 的副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载，删除前确认没有挂载点。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与修订文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。不写入库证明。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
