# FM-33（#2696）陈述草稿的反例先行：任务书

你是票 #2696（FM-33，M13 线段）的非作者核验工位，只做「反例先行」，不写入库证明。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2696 （读票面全文）。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。草稿不是你写的（起草方是 `gemini-4-neon`），不带起草方的结论，自己另做穷举与实算。

## 输入

- 分支 `pack/w4-stmts` 提交 `009b46f7567674b31be6ea598712550e87623483` 的 `pack/w4-stmts/draft/Fm33Stmts.lean`（35 条 `theorem … := by sorry` 加辅助定义，SHA-256 `877eeadd52014db803e93be02de80086a6d3bc39ea52eb3e6ba7d8d661cfe699`）与 `pack/w4-stmts/draft/Fm33Witnesses.lean`（15 条见证，证明体已写完，SHA-256 `c04e29ceab06f72de71e5a9d155b64a29074e376db4ae22f5b47802068761c30`）。未审草稿。
- 起草报告：分支 `wip/fm-pre-research-mirror` 提交 `978dc94c4dd5f8c3677c28830b0d9d5d050a05ad` 的 `pre-research/fm-pre-w4-draft-fm33/REPORT.md`，含逐项对照主干的表。先读全文；它是待核对象，不是证据。
- 基线是主干 `df15b54b2ff28dc41614e80c141cd0f662aa8b10`。定义在 `formal_math/Chan/Defs/Base/Segment.lean`（上游 `Pen.lean`、`Fractal.lean`、`Kline.lean`，在线语义 `formal_math/Chan/Defs/Path/History.lean`）；主干已有的相关证明在 `formal_math/Chan/Proofs/SegLand*.lean`、`PenBasics.lean`，判例在 `formal_math/ChanTest/SegLandCases.lean`、`SegLandWitnesses.lean`，审计线 `formal_math/Chan/Audit/Separation/SegmentRuleSeparation.lean` 等；先读 #2474、#2517 的关票评论。

## 要核的事

1. **「主干已有」的各行。** 起草方说第 1a 项（输出方向交替）由 `parseSegments` 的类型与 `SegLand` 一组定理完整覆盖，第 5a 项主配置已有燃料无关确定性。读这些陈述本身核对，写清覆盖到哪个配置（主配置还是全部四种配置）、带什么前提。
2. **第 4 项两条可真可假的命题，本任务最要紧的一项。** 起草方把两条都判为假：(a) 不同起点的划分永不合流，用的是三价周期 6 的波 `[0, 1, 0, 2, 1, 2]`，同向起点 0 与 6 的切点分别恒落在模 12 的两组余数上；(b) 端点标准化之后不再是折线，用的是一条 16 笔链，起草方说不是字面版那条六笔链（附录禁止借用）。请自己独立构造与穷举核对：(a) 的切点周期是否真的对任意长度都成立（陈述是一族还是单点，量词是否写对），有没有别的起点对会合流，命题的自然读法是否就是被否证的这一种（例如是否该允许起点同向、是否该只看已确认段）；(b) 的两段是否都已确认、标准化的定义取的是哪一个、断链发生在哪里，这条链是否独立于字面版六笔链。
3. **第 3 项（未决链有界）。** 起草方定位到 `fm33Case2SecondStack`，在 `Fin (M + 1)` 上给紧界 `2M + 1`（一般区间）与 `2M - 1`（正宽几何笔），在 `[0, 1] ⊂ ℚ` 上任意长。核这个栈是否就是票面「第二种情况的未决链」的对应物，两个界在穷举里是否成立且紧，稠密序反例是否在现行声明上构造。
4. **第 7 项（最小确认延迟）。** 起草方用了累积确认时钟 `fm33ConfirmedWithClock` 这个新读数，结论：笔列级合法笔链延迟 0；全相邻成笔子类上延迟 1；一般历史上已确认段在任意延迟之后可被撤销（经 `parsePens` 的全局极值退栈）。核 `fm33ConfirmedWithClock` 的定义是否自然、是不是起草方为了得到结论而造的读数；无界的各条是不是真实撤销而不是读数起初不存在、计数只增、下标错轴；FM-32 的强形式陈述当初写死截断点出过错，核这里的强形式陈述是否用了「存在不小于 `k` 的延迟」的写法。
5. **第 5b 项（线段被破坏当且仅当被另一线段破坏）。** 起草方说在四种配置 626,508 次实测中零末段已确认，并写了两条充要陈述：核陈述里的「破坏」「另一线段」各对应哪个声明，充要的两个方向是否都在穷举里成立。
6. **第 2、5c、6 项**逐条穷举，核前提是否可满足、是否恰好。
8. **每条陈述的共性检查。** 有界穷举找反例（穷举域要包含字段乱填但仍合法的输入、空输入、单元素输入、边界下标）；前提是否可满足、是否有多余或缺少的前提；与票面对应项的意思是否相符；读数函数在缺省或越界时返回什么，结论是否只因缺省值才成立（那样就是空洞，记为与票面意思不符）。平凡战术探针：依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，记录哪个一步证完并判断是否空洞。
9. **见证文件。** 重跑内核，查 `#print axioms` 无 `sorryAx`，核对每条见证说明的是否就是名字与文档串所称的事；文档串有没有说得比陈述宽，手给的输入有没有写明是手给的。
10. **阻断清单封闭**：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名并让文件重新过类型检查。第 1 点查出「主干已有」不属实时，按「缺陈述」处理并给签名，不算对草稿的阻断，但要在回复第一行之后单列。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm33/`：`REPORT.md`（逐条表、穷举的界与实例数、探针、阻断与替换签名、建议追加的签名、观察）、脚本与日志；有替换或追加时放修订后的文件并给 SHA-256，没有就不改文件。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-cex-fm33"`，回复正文第一行写「可冻结 N 条，须改 N 条，须删 N 条，建议追加 N 条」，随后写每条阻断的完整替换签名、「主干已有」不属实的行、观察与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-cex-fm33/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `df15b54b2ff28dc41614e80c141cd0f662aa8b10`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。Mac 上同时可能有别的工位在 `/var/tmp/` 下工作，不碰别人的目录与挂载点。
- 依赖：不拷 7.3 G 的副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载，删除前确认没有挂载点。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与修订文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。不写入库证明。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
