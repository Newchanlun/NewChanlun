# FM-34（#2709）修订与追加陈述的复核与合稿：任务书

你是票 #2709（FM-34，M14 基底实例四种）的复核与合稿工位。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2709 。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 背景

起草稿 21 条陈述、12 条见证（`gemini-4-neon`）。非作者反例先行（Claude Opus 5.5，本机）的结论：17 条可冻结，0 反例；删去 4 条（`baseInterface_localCanonical_carry_eq`、`baseInterface_localCanonical_nocap_eq`、`baseInterface_three_pow_rows_le`、`baseInterface_dir_eq_iff_parity`），理由是票面第 3 项写明「把核心定理改写成对任意基底的版本不在本票」，这四条正是这种改写，且都是把主干对任意 `AltSeq` 的定理代入 `(b.build x).seq`、一个 `exact` 证完；追加 1 条 `proxy_fine_macd_ne_coarse_macd`（第 5 项：细周期 MACD 参数放大不等于粗周期 MACD 的否证，首值播种口径）；另改了若干文档串（把「真实端价」改回与 `Seg` 文档串一致的说法、第 15 至 18 条指向主干定理），并移出了没有陈述用到的辅助定义 `baseLevelOfTower`。见证文件不改。主控的裁定：采纳删除、追加与文档串修改。删除、追加与修改出自 Claude，还没有经过非作者核验；你是 Gemini 家族的独立进程，请从严另做。

## 输入

- 修订件：分支 `pack/w4-stmts` 提交 `ef17bcbe894310b87b03dd0c3724e291d8938f9a` 的 `pack/w4-stmts/draft/Fm34Stmts.revised.lean`（18 条，SHA-256 `29aa99d565cabe20ccffa657cfd495197d509a55eb4e85573b1bf2029770d9e9`）。起草稿在提交 `e400f91cabebafbc9be948b8d3ab3648a1becdf5` 的 `pack/w4-stmts/draft/Fm34Stmts.lean`、`Fm34Witnesses.lean`（见证 SHA-256 `27af09e04ac5ba48106ef32a4b612c66c64961387918a1e5a9cfd9bdf8d339a4`）。
- 反例先行报告：提交 `ef17bcbe894310b87b03dd0c3724e291d8938f9a` 的 `pack/w4-stmts/cex-local/fm34/REPORT.md`。先读全文，它是待核对象，不是证据。起草报告在分支 `wip/fm-pre-research-mirror` 提交 `c6681b2dd902a72b4924b4575e012939df541eb9` 的 `pre-research/fm-pre-w4-draft-fm34/REPORT.md`。
- 基线是主干 `8852fec33e6a2750b45f803e6a93bb354efb75fe`。定义在 `formal_math/Chan/Defs/Base/Instance.lean`，代理读数在 `formal_math/Chan/Proxy/`。

## 第一件：非作者核验

1. **删去的 4 条。** 核对它们确实只是主干对任意 `AltSeq` 的定理代入 `(b.build x).seq`（读主干原定理的签名对比），删去后第 3 项的「四实例直接套用」各条仍能独立成立（不依赖被删的 4 条），票面第 3 项没有因此缺项。
2. **追加的 `proxy_fine_macd_ne_coarse_macd`。** 读 `macdSeq`、`MacdParams.firstValue`、`coarseClose` 的定义，在小模型上实算找反例；前提 `hk`、`hOrder` 是否可满足、是否恰好；它是否就是票面第 5 项「把 1 分钟 MACD 参数调大等于大周期图不成立」在首值播种口径下的否证；反例先行说 `atZero` 播种下同一对路径在 900 组参数里有 226 组不分离，核这一点，并判断首值播种这个限制要不要写进陈述或文档串。
3. **文档串修改与 `baseLevelOfTower` 的移出。** 核修订件相对起草稿除删 4 条、加 1 条外只改了文档串与移出这一个定义；被移出的定义确实没有被任何陈述或见证用到；第 4 项「级别名按哪个函数读」在移出后是否仍有着落（在见证里）。
4. **第 2 项。** 反例先行说 `BaseInterface` 只有 `Input`、`build` 两个字段、没有接口律，「满足接口」只在类型层成立。核这一点，供主控登记。
5. 平凡战术探针：对追加的 1 条依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`。
6. 阻断清单封闭：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名。

## 第二件：合稿

1. `Fm34Stmts.lean`（命名空间 `Chan.Proofs.BaseInstanceBasics`）：以修订件为准，18 条 `theorem … := by sorry`；第一件查出阻断的用你的替换签名。
2. `Fm34Witnesses.lean`（命名空间 `ChanTest.BaseInstanceWitnesses`）：照起草稿，一个字不改。文档串不在本任务改（另有文字预审）。
3. 两份文件在主干基线上过类型检查；见证文件 `#print axioms` 无 `sorryAx`；交付文件里没有 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`、`#eval`。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm34/`：`Fm34Stmts.lean`、`Fm34Witnesses.lean`、`REPORT.md`（第一件的逐条表、界与实例数、阻断与替换签名；第二件的合稿清单；观察；两份文件的 SHA-256）、脚本与日志。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-rev-fm34"`，回复正文第一行写「修订与追加：可冻结 N 条，须改 N 条，须删 N 条；合稿共 N 条陈述、N 条见证」，随后写每条阻断的完整替换签名、第 1 至 4 点的判断、观察、两份文件的 SHA-256 与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-rev-fm34/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `8852fec33e6a2750b45f803e6a93bb354efb75fe`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。Mac 上同时可能有别的工位在 `/var/tmp/` 下工作，不碰别人的目录与挂载点。
- 依赖：不拷 7.3 G 的副本，直接把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂到本任务的 `formal_math/.lake/packages`，收尾卸载，删除前确认没有挂载点。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。只编用得到的模块。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志与修订文件。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 交付文件里禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`、`#eval`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。一般陈述保留 `by sorry`，见证的证明体要写完。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
