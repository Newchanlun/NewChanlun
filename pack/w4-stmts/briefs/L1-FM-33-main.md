# FM-33（#2696）主配置补充陈述：证明阶梯第一级任务书

你是票 #2696（FM-33，M13 线段）的证明工位，做一条补充陈述的证明阶梯第一级。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2696 。用简体中文。不向主控提问后等待；需要等待的事自己轮询。

## 背景

FM-33 的冻结陈述里，主配置那条「线段被确认破坏当且仅当存在反向后继段」（`fm33_segmentTrace_main_confirmed_iff_has_successor`）被证明工位在内核里证否：手给的 8 笔整数链含一笔零长笔，主配置下唯一的一段已被确认破坏却没有后继段。非主配置那条加了「各笔严格正宽」前提 `hpos` 后已证出（`fm33_segmentTrace_nonmain_confirmed_iff_has_successor`）。主控冻结了一条补充陈述：主配置加同样的 `hpos`。反例先行与复核两轮在严格正宽域上对四种配置都没有找到反例，主控另在严格交替的整数顶点列（9 至 11 个顶点、价位 0 到 5）上搜过主配置，也没有反例。它仍是待证目标。

## 冻结件

孤立分支 `pack/w4-stmts` 提交 `8d97388ace44040321a1133cbff3b62539bc96bf`：

- `pack/w4-stmts/Fm33MainSuppFrozen.lean`：1 条 `theorem … := by sorry`（`fm33_segmentTrace_main_confirmed_iff_has_successor_of_pos`），SHA-256 `7f5875b1dfb755f2c0346a54837de32726b8b0943b046461bbee4381ab99662f`。入库为 `formal_math/Chan/Proofs/SegmentBasicsMain.lean`。
- `pack/w4-stmts/Fm33MainRefutation.lean`：证否见证 `refute_fm33_segmentTrace_main_confirmed_iff_has_successor`，证明体已写完，SHA-256 `171544f310bccf867f0906d981139ba0bd896c9ce706cbcb7d2b3b71e4c8fac7`。入库为 `formal_math/ChanTest/SegmentBasicsMainRefutation.lean`，一个字都不改（编不过且只是导入问题时只改导入行，在回复里写明）。

取法：`gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/<文件>?ref=8d97388ace44040321a1133cbff3b62539bc96bf" -H "Accept: application/vnd.github.raw" > <文件>`；核对 SHA-256，对不上就停下报告。

提示。先读分支 `proof/fm-w4-fm33`（头 `e17a2a25bb430e867c638d4c641eae5bce8df562`）上 `formal_math/Chan/Proofs/SegmentBasics.lean` 里非主配置那条的证明，以及主干 `formal_math/Chan/Proofs/SegLandMain.lean` 里 `segmentTrace .main` 的展开（`walkMain`、`editConfirmOnce`）与已有的 `segmentTrace_main_wellformed` 一类引理。反例的机制是：确认之后 `editConfirmOnce` 把后三笔拼成一笔，拼出的笔若零长，`segmentOfPens` 不能接成下一段。在 `hpos` 下要说明拼出的笔不会让后继段缺失（或者说明为什么仍能接出下一段）。如果你发现在 `hpos` 下仍有反例（例如三笔正宽却拼成零长笔），停下，给出反例的内核见证，写不可证报告，不要硬证。

## 铁规

1. 定理名、绑定元与类型与冻结件逐字一致；可以加 `private` 辅助引理；入库文件里不加冻结件以外的公开声明；文件头照冻结件。
2. 证不出不改陈述，至多认真试两轮；仍证不出就不放进入库文件，写不可证报告（卡住的子目标、试过的策略、是否怀疑为假并给反例候选与 `decide` 结果）。
3. 禁用 `axiom`、`sorry`、`admit`、`native_decide`、`unsafe`、`extern`、`implemented_by`、`partial`、局部 `set_option`、`#eval`。
4. 只新增上面两个入库文件，不改任何已有文件，不碰 `formal_math/` 以外，严禁触碰旧目录 `formal/`。

## 检出、编译与回复

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得写入、不得在其中 `git fetch` 或建工作树。工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-l1-fm33main/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），从提交 `e17a2a25bb430e867c638d4c641eae5bce8df562` 建分支 `proof/fm-w4-fm33main`，在上面做。依赖把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载；不得从源码编译 Mathlib。`lean`、`lake` 照 `scripts/fm_env.sh` 找。
- 提交身份 `-c user.name="逢亮" -c user.email="221749430+xy7365527-lang@users.noreply.github.com"`，提交说明用中文，末行写 `作者模型：gemini-4-neon。`。完成后推分支到 `origin`，不开 PR，不评论 issue 与 PR。
- 交卷前在分支头上跑两个新模块的 `lake build --wfail` 与 `#print axioms`，不必全包构建。任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm33main` 放报告与日志，收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-l1-fm33main"`。
- 回复正文写：结果（证出或不可证报告全文）、证明行数、分支头、两个新文件行数、`#print axioms` 结果、镜像提交。最后一行写 `RESULT: proof/fm-w4-fm33main，<头 SHA>，证出 <数>/1`。所有输出不用破折号，不用装饰性表情符号，不打印任何凭据。
