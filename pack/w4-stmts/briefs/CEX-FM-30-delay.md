# FM-30（#2623）「最小确认延迟」陈述的反例先行：任务书

你是票 #2623（FM-30）追加项「最小确认延迟」的非作者核验工位，只做「反例先行」，不写入库证明。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2623 （追加项在评论 7502982497）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 输入

- 本分支 `pack/w4-stmts` 的 `pack/w4-stmts/draft/Fm30DelayStmts.lean`（4 条 `theorem … := by sorry` 加四个读数的辅助定义，SHA-256 `df3c838f6b95c91353d074db38aac66edfe1c4e6c8e69ed0f0cd7d3a0125febc`）与 `Fm30DelayWitnesses.lean`（4 条见证，证明体已写完，SHA-256 `cbb72769e487d2563d8196e92c953db28d6fb60b3889e0d1c257a59b2ec67c18`）。未审草稿。
- 起草报告：分支 `wip/fm-pre-research-mirror` 提交 `cc17460423be082d9fc2b5d3fe339341205ae327` 的 `pre-research/fm-pre-w4-draft-fm30-delay/REPORT.md`。可以读，但不要拿它的穷举当证据，自己另做。
- 它们导入 `Chan.Proofs.KlineBasics`，在分支 `proof/fm-w4-batch1` 提交 `25f7bebb53895d491a4618eede89bb391db47676` 上。`Chan.Defs.Path.DelayedCausal` 在 `formal_math/Chan/Defs/Path/History.lean` 第 49 行。

## 四条陈述

1. `fm30DelayOwnerAt_causal_zero`：原始 K 线所属的合并项下标，延迟 0 就因果。
2. `fm30DelayRangeAt_unbounded`：指定合并项的值域，对每个 `k` 都不满足 `DelayedCausal`（价格域至少两个值）。
3. `fm30DelaySpanAt_unbounded`：指定合并项的闭来源跨度，对每个 `k` 都不满足（价格域非空）。
4. `fm30DelayOutputCount_unbounded`：整列输出根数，对每个 `k` 都不满足（价格域至少两个值）。

## 要核的事

1. **`DelayedCausal` 的读法。** 自己读 `History.lean`，写出 `DelayedCausal f k` 对 `f : History A → Nat → B` 的确切要求，核对起草报告的读法（比较同一观察下标 `i` 在完整历史与 `h.take (i+k+1)` 上的读数，前提 `i+k < h.length`）。
2. **四个读数函数是否写对了，尤其越界时返回什么。** 这是本任务最要紧的一项。三条「无界」的否定结论，是来自「一根已经存在的合并项后来被改写」（真的延迟无界），还是来自「该下标的合并项起初不存在、后来才出现」或「越界的默认值与真值不同」这类定义上的假象。对每条否定陈述：找出对每个 `k` 都成立的见证历史族，写明被改写的是哪一根已有合并项、改写前后各是什么；如果否定只能靠越界默认值成立，这条陈述就是与票面意思不符，记为阻断。另外判断：把读数改成「只在该下标已存在时比较」之后结论是否仍然成立，写进报告。
3. **第 1 条的肯定结论。** 对小有限线性序（至少 `Fin 2`、`Fin 3`、`Fin 4`）、两种初始方向策略、长度不超过 6 或 7 的全部历史穷举 `DelayedCausal … 0` 的可判定版本，界与个数写进报告。专门构造：首对就包含、连续包含链、包含链之后反向、等值 K 线、单根与空历史。再核对「归属下标」零延迟与「值域、来源跨度无界」是否自洽（归属不变而所属合并项的值域仍会变，这两件事为什么不矛盾）。
4. **价格域前提是否恰好。** `Nontrivial P` 与 `Nonempty P` 是否必要：单点价格域上第 2、4 条是否确实失败（给出为什么），空价格域上第 3 条是否确实失败；有没有把前提写强了。
5. **策略参数。** 四条都对任意 `InitIncludePolicy` 全称，两种策略分别检查。
6. 平凡战术探针：依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，记录哪个一步证完并判断是否空洞。
7. 四条见证：重跑内核，查 `#print axioms` 无 `sorryAx`，核对它们说明的是否就是名字所称的事。
8. 阻断清单封闭：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名并让文件重新过类型检查。

票面这一项问的是「使 `DelayedCausal` 成立的最小延迟与再少一步不行的见证，或延迟无界的见证」。请另外判断：四条合起来是否回答了这个问题，有没有更贴近「规范化输出何时不再被改写」的自然读数没被覆盖（例如「除最后一根以外的合并项」的值域是否有有限延迟），有就写进「观察」并给出你的穷举结果，不必替起草方写陈述。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm30-delay/`：`REPORT.md`（逐条表、界与实例数、每条否定陈述的见证族与被改写的合并项、探针、阻断与替换签名、观察）、脚本与日志；有替换时放修订后的文件并给 SHA-256，没有阻断就不改文件。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-cex-fm30-delay"`，回复正文第一行写「可冻结 N 条，须改 N 条，须删 N 条」，随后写每条阻断的完整替换签名、第 2 项的判断、观察与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-cex-fm30-delay/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `25f7bebb53895d491a4618eede89bb391db47676`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。
- 依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办；Orb 盘空间不够拷独占副本时，把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 只读绑定挂载给本任务的 `formal_math/.lake/packages`，收尾卸载。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。不写入库证明。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
