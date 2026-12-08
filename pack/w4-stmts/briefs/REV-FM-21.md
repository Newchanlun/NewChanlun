# FM-21（#2649）追加陈述的复核与合稿：任务书

你是票 #2649（FM-21，M6 级别规则、级别塔、规范形）的复核与合稿工位。仓库 `Newchanlun/NewChanlun`，票面 https://github.com/Newchanlun/NewChanlun/issues/2649 。用简体中文。不向主控提问后等待；拿不准的照你的判断做并写进「观察」。

## 背景

起草稿有 4 条陈述与 8 条见证。非作者反例先行（另一个工位）的结论：4 条可冻结，无阻断；主干对照查出一处实质缺口（票面第 2 项的衔接交替：主干定理要求先成功提取带账本的分解，不能直接覆盖没有账本的已实现几何层）；建议追加 4 条陈述，并另写了两个闭见证。主控的裁定：采纳 4 条追加与两个见证。这 4 条追加是反例先行工位写的，还没有经过非作者核验。本任务把核验与合稿做完，交出可以冻结的两份文件。

## 输入

分支 `pack/w4-stmts` 提交 `1482ee4262347c39cd37efac943cb1d32ffd28d7`：

- `pack/w4-stmts/draft/Fm21Stmts.lean`（起草稿，SHA-256 `9b2aa40707959e7b82189417a4765bb7d39379deb04134eaf12e90595f8e71bf`）、`pack/w4-stmts/draft/Fm21Witnesses.lean`（起草稿的见证，SHA-256 `a67e34b75512184104bd4cea41c1ccb10c98fb3a4c6ffe76b0986619d84e9e46`）。
- `pack/w4-stmts/draft/Fm21StmtsRevised.lean`（反例先行工位的修订件：原 4 条不变，加 4 条追加与辅助定义 `cutPresent`，SHA-256 `c2d8c08eab6e3eed9cf5a5c4d31eb22b5d109707fa4951b889ae02e71df52998`）。
- `pack/w4-stmts/draft/Fm21Joined.lean`（闭见证：不设上限规则在一条 24 段共端折线上，首行 `[0,4,9,14,18,23]`，从第一层重起仍切出原始坐标 `[0,18]`，SHA-256 `3a2d0699637df5f6794d099e84c2705e0a294caf57ac5b1b8e44a4a7afe6d645`）、`pack/w4-stmts/draft/Fm21TwoTimes.lean`（闭见证：一条满足接口律的手构规则上，同一原始切点在上层首次报真早于下层，SHA-256 `b224de6db1c2f45ff5f3615f420827e2dc23d26c731c4145b02ff895eabd8672`）。这两个是草稿体例。
- 反例先行报告：分支 `wip/fm-pre-research-mirror` 提交 `9d2d8234ae176e61c8d47e4b4e1c7046bd396276` 的 `pre-research/fm-pre-w4-cex-fm21/REPORT.md`；起草报告：同分支提交 `7a2ca5eed44e6b3be9a584812fb63d17e4e40208` 的 `pre-research/fm-pre-w4-draft-fm21/REPORT.md`。先读全文；它们的穷举是待核对象，不是证据。
- 基线是主干 `10cd29857b1805699638177e05324c6cf152c2e5`。定义在 `formal_math/Chan/Defs/Level/`、`formal_math/Chan/Defs/Alt/CutChain.lean`、`formal_math/Chan/Defs/Path/History.lean`；主干已有证明在 `formal_math/Chan/Proofs/CanonicalTowerBase.lean`、`CanonicalTowerExistence.lean`、`CanonicalTowerHistory.lean`、`CutChainBasics.lean`、`DirectionReadersStructure.lean`、`InterfaceLaws.lean`。

## 第一件：对 4 条追加陈述做非作者反例先行

`realized_stage_seam`、`confirmed_present_cut_descends`（辅助定义 `cutPresent`）、`parent_has_unique_rightmost_descendant`、`empty_canonical_iff_all_valid_empty`。

1. 逐条自己另做有界穷举找反例。穷举域要包含：空基底、单段基底、空塔、只有一层的塔、顶层与非顶层、字段乱填但仍合法的输入；`realized_stage_seam` 要在各规则实例（默认九段进位、同级别、不设上限）与手构规则上都试，下标取到边界（`k+1` 是顶层、`i+1` 是该层最后一段）；`parent_has_unique_rightmost_descendant` 要包含相邻层与隔层、父块在行首与行尾。界与个数写进报告。
2. `confirmed_present_cut_descends`：它对任意快照函数 `snap` 全称。读 `Chan.Defs.Path.Confirmed` 的定义，写出陈述的确切意思；判断它是不是只靠「同一座塔里切点逐级嵌套」就成立（那样它的内容就是嵌套加上对延拓的全称，写明这一点），前提 `hpos` 与 `hstable` 是否都用得上，`lo ≤ hi` 的层号是从 0 起还是从 1 起、与 `t.cuts` 的下标是否一致，`cutPresent` 在该层不存在时返回假是否会让结论在边界上出错（例如 `hi` 超出塔高时前提不可满足，`lo` 超出塔高而 `hi` 没有是否可能）。再判断它是否回答了票面第 7 项「高级别切点的确认不早于低级别」：对照反例先行报告给的 `TwoTimes` 见证（按规则的 `confirmed` 标志读时上层可以早于下层），两种「确认」读法各是什么，陈述的文档串有没有把这一点说清。
3. `empty_canonical_iff_all_valid_empty`：两个方向各自找反例；`emptyTower` 取自哪里；它与反例先行报告的读数表（规范塔为空的输入里没有一例另有非空合法塔）是否一致；等价式里的「合法」是 `ValidDecomp`，对「非零起点有候选」的输入它说了什么、没说什么。
4. `realized_stage_seam` 与主干 `Chan.Proofs.DirectionReadersStructure.tower_seam_alternates` 的关系：前者是否确实不需要账本，两者在都适用的输入上结论是否一致。它与起草稿的 `realized_stage_alternates_iff_odd_nonlast` 合起来是否覆盖票面第 2 项两句。
5. 平凡战术探针：对 4 条依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`。
6. 阻断清单封闭：有反例、前提不可满足、与票面对应项意思不符、类型检查不过。有阻断的给完整替换签名。

## 第二件：合稿

1. `Fm21Stmts.lean`（命名空间 `Chan.Proofs.LevelTowerBasics`）：原 4 条与 4 条追加，共 8 条 `theorem … := by sorry`，加辅助定义。原 4 条与它们的辅助定义、文档串一个字不改。第一件查出阻断的，用你的替换签名。文件体例照起草稿。
2. `Fm21Witnesses.lean`（命名空间 `ChanTest.LevelTowerWitnesses`）：原 8 条见证照留，一个字不改；把 `Fm21Joined.lean` 与 `Fm21TwoTimes.lean` 的内容并进来，放在同一命名空间里，导入按文件体例改写，定理的陈述不改，辅助定义照抄，与已有声明重名的加后缀。给这两条见证各写一两句文档串：如实转述，写明输入与规则是手给的，不说得比陈述宽。反例先行报告里若指出原见证的文档串有说宽的地方，照它给的替换句改，并在报告里列出改了哪几处。
3. 两份文件在主干基线上过类型检查；见证文件 `#print axioms` 无 `sorryAx`；交付文件里没有 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`、`#eval`。

## 产出

- 任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm21/`：`Fm21Stmts.lean`、`Fm21Witnesses.lean`、`REPORT.md`（第一件的逐条表、界与实例数、第 2 至 4 点的判断、阻断与替换签名；第二件的合稿清单；观察；两份文件的 SHA-256）、脚本与日志。
- 收尾运行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-w4-rev-fm21"`，回复正文第一行写「4 条追加陈述：可冻结 N 条，须改 N 条，须删 N 条；合稿共 N 条陈述、N 条见证」，随后写每条阻断的完整替换签名、第 2 至 4 点的判断、观察、两份文件的 SHA-256 与镜像提交 SHA。

## 环境与纪律

- 你在 Mac（Apple Silicon），起始目录是共享主检出 `/Users/silencehan/Projects/NewChanlun`：不得在里面做任何写操作，也不得在其中 `git fetch` 或建工作树。先 `df -h` 写进报告。
- 工作目录在 OrbStack Linux 的 `/var/tmp/fm-pre-w4-rev-fm21/`：无 blob 稀疏克隆（`git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git`，`git sparse-checkout set formal_math scripts`），检出提交 `10cd29857b1805699638177e05324c6cf152c2e5`。草稿文件用 `gh api "repos/Newchanlun/NewChanlun/contents/<路径>?ref=<提交>" -H "Accept: application/vnd.github.raw"` 取。不下载整仓压缩包。收尾清理自己建的目录。
- 依赖照基线 `formal_math/verification/runner/README.md`「Mac 并行闸门：依赖副本放在 Orb 原生文件系统」一节的「普通构建」办；Orb 盘空间不够拷独占副本时，把只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 只读绑定挂载给本任务的 `formal_math/.lake/packages`，收尾卸载。Lake 若要写金源或开始编译 Mathlib，立刻中止并报告。不跑七步闸门。OrbStack 里 `lean`、`lake` 不在默认 `PATH` 上，照 `scripts/fm_env.sh` 找工具链，不另装。
- 外置盘只放报告、脚本、日志。只读且不得修改：`/Users/silencehan/.sandcastle-host/acceptance-2104.0P7t5f/worker-env-fix`、金源、旧缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`。不触碰旧目录 `formal/`。不跑 `cargo`、`rustc`。
- 禁用 `native_decide`、`axiom`、`unsafe`、`implemented_by`。不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。一般陈述不写入库证明（保留 `by sorry`），见证的证明体要写完。交付文件里不用局部 `set_option`。
- 不推业务分支，不开 PR，不评论或改动任何 issue 与 PR；唯一允许的推送是镜像同步脚本。
- 每条 shell 命令短而单一用途，多行脚本先写成文件再运行；不对自己任务目录以外的路径写 `rm -rf`。后台任务没结束前不结束回合。
- 所有输出用简体中文，不用破折号，不用装饰性表情符号，不打印任何凭据。
