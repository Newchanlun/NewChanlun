# Lean 研究库

要查某个主线声明有哪些研究结果，不必读 Lean 源码。先在仓库根目录加载工具链，再查台账：

```sh
source scripts/fm_env.sh
python3 -I formal_lab/tools/lab.py status --decl Chan.Defs.Alt.Seg --topic Units2493 --json
```

`--decl` 按陈述中实际出现的声明全名匹配，可与 `--topic`、`--kind proved|refuted|open` 和 `--stale` 组合。加 `--json` 得到 JSON 数组。

要按传递依赖查某个主线常量改动会影响哪些台账条目，运行 `impact`：

```sh
python3 -I formal_lab/tools/lab.py impact Chan.Defs.Level.hasExpansionAfter [--json] [--proofs] [--topic T]
```

默认只看每条条目的陈述（定理类型或命题定义体，与陈述摘要同一口径），计算其常量闭包时穿透 `Chan.*`、`ChanDyn.*`、`ChanLab.*` 与 `ChanLabTools.*` 下的定义值（含 `def`、`abbrev`、结构投影及编译器生成的辅助常量），不下钻 Mathlib、`Init`、`Std` 与 `Lean`。加 `--proofs` 会把证明体（成对条目的 `_proved`、`_refuted` 证明体及闭包内定理证明体）也算进闭包。查询沿用 `admit` 与 `stale` 的受信副本与封存做法，目标常量不存在时报错并退出非 0。文本输出沿用 `status` 列序并追加「经由」列（陈述直接引用且闭包包含目标常量的名称），`--json` 在每条记录中附加 `via` 数组。

[NT-16 反向价格子句](ChanLab/Proved/Signal/NT16Price/README.md)：第 74 笔首次读到同一报价点的正式三买，点后却只有更低报价。另用 75 笔见证区分同一点首读、全塔首读与回试块确认。

[NT-17 技术段反例](ChanLab/Proved/Signal/NT17Technical/README.md)演示如何从一个公开 import 读取已否证的命题：从原 K 解析出的段界 71 已确认跌转涨，却对任意力度都没有三类点。

[总量够了，整手为什么仍然放不下？](ChanLab/Proved/JointLots/README.md) 用十个方向和总股数判定共同分配；末拍容量从 9 加到 10，三行就能同时交足。

[Fund G11：触价后的实际清仓与毛亏界](ChanLab/Proved/Fin/FundPriceExit/README.md)给出单重正股的公开入口。用同样的价格、不同的分片配额，可直接比较卖清后的毛回款、含费亏损和未卖完的余股。

[单重期权与正股：在同一条路径上比实际退出亏损](ChanLab/Proved/Fin/OptionExit/README.md)。从公开入口读取两本买卖账，区分本路径、任意非负回款和有限联合支持的少亏判据。

[固定两股原价，换权重后重读两枢](ChanLab/Proved/Fin/Xidx/FixedWeights.md)：3/5 时等权的段界已变，19/25 仍是向上扩展；可以输入任意区间内的有理权重重算。

[同一张报价票，在另一条带上重建分型与笔](ChanLab/Proved/Base/QueryCertificate/README.md)：原 K 与分型在任意已见窗可验，笔票有精确适用域；111 拍实例显示同一组笔跨度怎样得到不同的段与两枢读数。

[在笔票之后核对技术段](ChanLab/Proved/Base/SegmentCertificate/README.md)：同样的笔跨度，局部词可区分原生单次编辑净删零笔还是两笔；需要整张目标段表时，再核对有限价档。

[从板块沿实际返回的路径读到个股](ChanLab/Proved/Fin/SectorDescent/README.md)：只验成员叶；同一根与两个板块的整带，仍可能只能在一例走到丙、另一例走到丁。

[用两拍原价点名或重分组](ChanLab/Proved/Fin/Regroup/README.md)：给定树可取股名与每条父子比价；询问所有编制时，搜索能返回可回放的严格全败树。

[从三档原始区间窗读段空](ChanLab/Proved/Base/TernaryResidual/README.md)：低带整周期恰占 12 个后缀等价类；十周期再接 [1,2] 得到轨道外的第 13 个可达类。

[检验混合入口，再用五态读段空](ChanLab/Proved/Base/MixedEntry/README.md)：合格前史逐根交接，S₁₀ 延拓恰分五类；可回放任意两个不同全域代表的分离串，包括把下界提高到 136 的点 1。

[同一份 S₁₆ 行情，取早五类、取晚一类](ChanLab/Proved/Base/QuietPrefix/README.md)：从实际三档行情验接手证书；两份七帧前史虽都有一行向下开放段，同续点 0 后却一有一空。

[用路径条码数穿越和折返](ChanLab/Proved/PathH0/README.md)：[3,0,3] 没有正长有限条，折返仍为 3；两条七点路径有限条相同，穿越次序却不同。

## 依赖与首次构建

先在 `formal_math/` 准备钉选的 Mathlib 预编译依赖，按[主线普通构建说明](../formal_math/verification/runner/README.md#mac-并行闸门依赖副本放在-orb-原生文件系统2579)使用独占副本。研究包共用 `formal_math/.lake/packages`，不再下载另一份。正常检出已有 Lake 生成的清单；首次新建清单时，在依赖已齐备后运行：

```sh
(cd formal_lab && MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail ChanLab ChanLabTools)
```

该开关跳过 Mathlib 的更新后取缓存钩子。两个包的 `lake update` 不得并发，同一份依赖副本也不要同时写入。

## 入库：登记一个可查的陈述

| 已有材料 | 放在哪里 | 源码形状 |
| :--- | :--- | :--- |
| 已证结果、能证明路径有别的分离见证 | `ChanLab/Proved/<主题>/` | 独立定理，或 `X : Prop` 与 `X_proved : X` |
| 对一个具名陈述的反例，包括反例先行和对撞找到的否定见证 | `ChanLab/Refuted/<主题>/` | `X : Prop` 与 `X_refuted : ¬ X` |
| 不可证报告标为研究项的陈述 | `ChanLab/Open/<主题>/` | 只写 `X : Prop`，不附证明 |
| 暂不升格的预研 Lean 件 | 按上述三类分流 | 票面留台账条目及陈述摘要 |

每个 Lean 文件从 `module` 开始，定义放 `@[expose] public section`，定理放 `public section`。只导入所需的 Mathlib 子模块，定理库不导入 `ChanLabTools` 或 `ChanExplore`。未决条目得到证实或否证时，把文件移到对应目录并补上定理，`X` 定义逐字保留。

期权定价、希腊值、敞口与保证金这类缠论结构之上的金融扩展，放在扩展层 `ChanLab/<形态>/Fin/<子题>/`，台账 `topic` 写 `Fin`。扩展层可以导入结构层，反过来不行：扩展层之外的研究模块导入 `ChanLab.<形态>.Fin.…` 时，模块头报 `IMPORT_EDGE`（#2748）。扩展层结论不得引作原典依据，也永不升进 `formal_math`；带基本面或市场行为前提的结论（例如权证安全底线）同样只落扩展层。

只需从段列序型推出整塔同构时，直接导入 `ChanLab.Proved.Signal.StructIso`。[调用对照](ChanLab/Proved/Signal/StructIso/Migration.md)给出两份七字段证书的换证方法、贪心定理的参数顺序，以及同价折点下两种来源坐标的差别。

在 `ledger.jsonl` 为每条独立定理或具名陈述加一行，手填以下五项：

```json
{"name":"ChanLab.Seed.OneEqualsZero","topic":"Seed","source":"#2633","search_bound":"自然数 0 与 1","note":"只用于演示已否证形态。"}
```

`name` 是 Lean 全名；成对条目登记 `X`，不重复登记后缀定理。未决和已否证条目把搜索范围写进 `search_bound`；没有开展有限搜索时留空。随后运行：

```sh
python3 -I formal_lab/tools/lab.py admit
python3 -I formal_lab/tools/lab.py admit --check
```

第一条运行严格构建，检查实际 Lean 环境、模块导入、条目形态和台账，一致后写回现算字段。第二条不写台账，适合提交前和 CI。绿行是 `LAB GREEN OK <条目数>`，红行以 `LAB RED` 开头。

定理库不得写构建期会执行代码的结构：`meta` 声明与 `meta import`、`initialize`、`#eval`、`#guard`、`run_cmd` 一类命令、`elab`、`macro`、`syntax`、`notation` 一类语法扩展、`native_decide`、`unsafe`、`implemented_by`、`extern`，以及 `init`、`command_elab`、`tactic` 一类注册执行代码的属性。文本门报 `TEXT_COMPILE_TIME_CODE`，模块头报 `META_IMPORT`，构建后环境里标为 `meta` 的声明报 `ENV_META`。`admit` 在构建前把 `tools/`、台账、主线 `statement-lock.json` 和包配置复制到工作树外并记下 SHA-256，审计程序从副本运行；构建后工作树里的这些文件有任何改动、新增或删除，报 `TOOLS_TAMPERED` 并停止审计。`stale` 构建后做同样的核对。

这些检查的定位是拦住工位的失误写法，不防故意在构建期执行的代码（用户 2026-12-09 定，#2665）。研究库代码与审计在同一信任域里构建：能在编译期执行的代码不止上面列出的结构，例如 `import Lean` 后在项里写 `by_elab`，或把它放进字符串插值，就能做任意文件读写，可以改写工作树外的受信副本，也可以写出伪造的 `.olean`，而审计导入 `.olean` 时不重新核对证明。上面的禁用清单列不全，哈希比对只核工作树里的原文件，二者都只是尽力而为。所以 `LAB GREEN` 的意思是「没有发现常见的失误写法」，不是对抗性保证。研究库结论本来就不构成主线依据，升格到主线时由 `formal_math` 的闸门重新构建与核验。#2665 两轮独审的绕过做法与复现记录见该 PR。

`refs_locked`、`refs_unlocked` 与 `refs_local` 区分主线受锁、主线未受锁和研究库局部引用。`refs_local` 不计编译器生成的辅助常量，按其定义值穿透分类。后两类都为空才标 `pure: true`。陈述摘要对定理类型或命题定义体编码，忽略绑定名和源位置，不包含证明体。`base_commit` 记录该条目首次入库、或其现算字段发生变化时，最近改变 `formal_math/` 的提交（不计 README 指针）。主线前进而条目未变时它保持原值，`admit --check` 只要求它是当前检出的祖先提交。建议检出完整提交历史（可用无 blob 的部分克隆）；浅历史若截断了从 `HEAD` 到任一台账基线的祖先链，检查会对相应条目报 `LEDGER_COMPUTED`，补全历史后重跑即可。条目是否仍能对着当前主线编过，由 `admit` 的严格构建与 `stale` 判定。

### 合并台账

几张研究库 PR 同时往 `ledger.jsonl` 加行，追平时按行文本合并会冲突，而 git 内置的 `union` 会打乱按 `name` 的排序、留下重名行。改用按 `name` 的三方合并：

```sh
git config merge.chanlab-ledger.driver "python3 -I formal_lab/tools/lab.py merge-ledger %O %A %B"
```

`formal_lab/.gitattributes` 已把台账指给这个驱动，配置一次后 `git merge` 自动调用；没配置时 git 退回默认文本合并。也可以手工运行 `lab.py merge-ledger <共同祖先> <本侧> <对侧> [--out <文件>]`，共同祖先必须是 `git merge-base` 的结果，不能拿主干现状代替，否则对侧缺的行都会被当成删除。

一侧与共同祖先相同时取另一侧。两侧都改了同一行时，手填字段不同写冲突标记、退出非 0；共同祖先有这一行、两侧手填字段相同而只差现算字段时取本侧，打出 `LAB MERGE RECOMPUTE`。共同祖先没有这一行而两侧新增的内容不同，即使手填字段相同也算冲突，因为两侧可能在不同模块里各自新增了同名声明。删除的行逐条打出 `LAB MERGE DELETE`。结果按台账规范次序输出；无论是否打出 `RECOMPUTE`，合并后都要运行 `lab.py admit` 重算现算字段，提交前运行 `admit --check`。

## 检查主线变化及生成任务书提示

切换主线版本后逐模块重建，不删除条目：

```sh
python3 -I formal_lab/tools/lab.py stale
```

失败模块的条目设为 `stale: true` 并列出，其他条目恢复 `false`；发现过期仍退出 0。要进一步筛选，运行 `status --stale`。想把落位和自查口径交给实施工位时，运行：

```sh
python3 -I formal_lab/tools/lab.py brief
```

夹具用 `python3 -I formal_lab/tools/lab.py selftest` 运行。夹具只在临时隔离的研究包中构建，生产库不纳入它们。

研究库的结论不构成主线依据。升格沿用主线 `decl` 与 `proof` 角色 PR，并经非作者独立评审。

## CI

`.github/workflows/formal-lab.yml` 的 `formal-lab` 检查依次运行 `lab.py admit --check`、`lab.py selftest` 与 `sm.py selftest`。触发时机有三种：改动 `formal_lab/` 的 PR；`main` 上改动研究库的推送；每日定时（UTC 19:17）。它用普通 `pull_request` 事件，不带机密，也不进 `formal-math.yml` 的受信门。

它不是分支保护必需检查。合入改动 `formal_lab/` 的 PR 前，合入者核对同一 head 上它已通过（见 `.agents/playbooks/shipping.md`）。主线 `formal_math/` 的 PR 不触发它：研究库条目因主线改动编不过，只算过期，不挡主线。`main` 上的定时运行变红时，先运行 `lab.py stale` 标出过期条目，再决定修复还是保留过期标记。

## 小模型工具

怀疑「共端交替就足以保证每三段都有公共交」时，先找一条能被 Lean 内核核验的反例。加载工具链并准备好上面的预编译依赖后，在仓库根目录运行：

```sh
python3 -I formal_lab/tools/sm.py falsify --pred ChanLabTools.SmallModelSamples.allTriplesOverlap --len 3..7 --out /tmp/sm-overlap.json
```

也可以先比较两个计算口径。下面查找中枢核下沿与波动区间下沿首次不同的折线：

```sh
python3 -I formal_lab/tools/sm.py separate --a ChanLabTools.SmallModelSamples.coreLow --b ChanLabTools.SmallModelSamples.hullLow --len 3..7 --out /tmp/sm-separation.json
```

想同时观察多个谓词时，生成一张真值表。首行记录空间、段数、行数、主线源码提交和词汇表摘要；后续各行按规范价位序列的字典序排列。值数组 `v` 与表头的 `columns` 严格同序。

```sh
python3 -I formal_lab/tools/sm.py table --space zigzag --len 6 --out /tmp/sm-table.jsonl
```

`zigzag` 只枚举首段向上或向下、相邻严格升降交替的共端折线；同一序型只取稠密排名代表。表上的规律只适用于指定长度。表头用 `backed` 标出环境中是否存在词汇表所列的保序不变定理。凡使用未背书列的读数都是启发式；工具只核对 `backed_by` 的声明名在环境里存在，自定义词汇表里该定理的陈述是否对得上这一列须人工核对；证伪和分离也不自动为调用方谓词证明保序不变性。找到的具体反例或分离见证由内核另行核验。本段不含一般段表与动力学命题。

### 把跨长度、跨位置的规律写成命题

要找「位置 i 不成核时，下一位置会怎样」这类规律，运行：

```sh
python3 -I formal_lab/tools/sm.py mine --len 3..8 --out /tmp/sm-mine
(cd formal_lab && lake env lean /tmp/sm-mine/Candidates.lean)
```

每个对象是一条折线和其中一个位置。只有前件、后件的窗口都在折线内才计数；越界既不算真也不算假。默认前件至多两个文字，支持至少 20 个对象且覆盖两个长度。可用 `--max-premises`、`--min-support` 调整。

先读 `basis.jsonl` 选择待证明的命题。相等文字按共同适用域比较，类内以有背书、正文字、词汇优先级、较小偏移的顺序选代表。普通等价式只列从代表出发的边，方向交替另列。蕴含换成等价类代表，再比较平移、上下对偶、逆否。只有实测合格的规则可当规范形；无合格零偏移写法的保留原偏移，标为 `shift_only`。同组的 `support` 和 `support_by_length` 取支持最大的原写法，`backed`、`span` 则描述生成的陈述。

按前件数升序、支持数降序、文本序逐条留下尚不能由已保留规则推出的蕴含。推理只实例化实测成立且窗口不超出待推陈述的规则；原偏移实例无法复用该推理时保留规范形，不套用超出原窗口的推导。原始全集仍在 `candidates.jsonl`，`canonical_id` 指向规范形，`derived_from` 列出前向推理所用规则。方向交替的推理 ID 见 `classes.json`。

`Candidates.lean` 只为基生成可类型检查的命题定义。探针一次导入环境并初始化共用的定理索引，再依次独立尝试 `decide`、`simp`、引入变量后 `simp_all`、引入变量后 `exact?`。首个内核校验通过的战术记入 `probe`；`probe_ms` 记录每次实际经过的毫秒，`probe_timeouts` 记录超限，`exact_theorems` 记录证明项直接引用的主线证明名。可用 `--decide-seconds`、`--simp-seconds`、`--intro-seconds`、`--exact-seconds` 调整各自的墙钟预算，默认 20、20、20、60 秒。

`--raw` 跳过约简，以原口径输出全部候选的 Lean 定义与原探针字段。建议另用一个输出目录，以免和先前的基文件混淆。`always.json` 列出全部常值文字，即在自身全部适用对象上取值恒定的文字，恒假项以否定恒真形式列入。每条带 `support`、`support_by_length` 和布尔字段 `qualified`；`qualified` 标明是否达到支持数不少于 `--min-support`、覆盖至少两种长度的门槛，未达门槛的照样列出。常值文字不论是否达到门槛，都不参加等价类，也不作规则的前件或后件。`objects.tsv` 首行是背书标志数组，其余每行是段数、序型键和按位置排列的真值位图；位图最高位对应词汇表第一列。`summary.json` 汇总数量与耗时。

候选只在指定搜索范围内没有反例，还不是定理。`backed: false` 表示至少一个属性没有保序不变背书，该候选是启发式。候选交证明工位证出并入研究库后才算数。

`--local <文件>` 可替换 `tools/smallmodel/local.json`，也可重复传入多个文件按顺序拼接（属性重名报错）。`--import <模块全名>` 可重复传入，作用到对象表、`Candidates.lean` 文件头和探针三处，用于引入研究库的定义与背书定理。每个属性的 `lean` 项写为 `fun xs i => decide (命题)`，用同一命题求值和生成 Lean 陈述。主线自身返回 `Bool` 的定义以 `= true` 写成命题。用非负左闭右开的 `span: [lo, hi]` 声明逻辑读取范围，位置合法条件为 `i + hi ≤ xs.length`。属性的否定会自动加入。可用整数 `priority` 指定代表的优先级（越小越靠前），用 `dual` 指定同偏移的对偶文字（例如 `Up+0` 的 `!Up+0`），用 `"universe": 0` 标明只在 `Type 0` 上定义的规则（生成 `∀ {P : Type}`）；省略时分别为 0、自对偶和宇宙多态 `Type u`。只使用受信的本地属性文件，`backed_by` 的定理是否与属性匹配仍须人工核对。

### 就级别出题

出题工具的对象是「一条共端折线加其中一个位置 `i`」，所有属性只读 `i` 起的有界窗口（`span`）。有界窗口让候选命题可以借序型约化在有限段数内证完；整条折线的读数（如整塔深度或整条折线的一级块数）没有有界窗口，只能挖出猜想而无法自动约化证明，因此不接入出题工具。

`formal_lab/tools/smallmodel/tower.json` 在窗口 `(xs.drop i).take w`（`w ≤ 8`）上按三条主线块规则（默认九段 `carryNineRule CarryNineParams.default`、无上限 `noCapRule`、0 级同级别 `sameLevelRule 0 (carryNineRule CarryNineParams.default)`）定义 24 个有界窗口塔属性，均镜像不变（`dual` 取自身），并由 `ChanLab.Proved.Tower.RowInvariance` 的无前提保序不变定理背书：

- **第一块存在**（`*HasW*`）：窗口内 `walkRow … [] 0` 非空，即存在第 0 层第一块。
- **第一块长度**（`*Len3W*`、`*Len5W*`）：第一块块长（按段数计，即 `walkRow … [] 0` 的首元）等于 3 或 5。
- **第一块已确认**（`CarryConfW7+0`、`CarryConfW8+0`）：九段规则下 `confirmedRow` 非空，即第一块已确认。
- **窗口加长一段不变**（`*StableW*`）：窗口 `w` 与 `w+1` 上 `walkRow … [] 0` 的首元相等（`head? = head?`，两边均无块也算相等）。
- **跨规则一致**（`CarryEqNoCapW6+0`、`CarryEqSame0W6+0`）：两条规则在 6 段窗口上的第一块首元相等（两边均无块也算相等）。

`noCapRule` 定义在 `Type 0` 上，`tower.json` 中涉及它的 8 个属性标有 `"universe": 0`，对应候选命题自动渲染为 `∀ {P : Type}`，其余保持宇宙多态 `∀ {P : Type u}`。

`tower.json` 与 `tower_wider.json` 的属性都标有 `"memo": true`：对象表只对这些属性把同一位置重复出现的塔首元（三条规则在 `(xs.drop i).take w` 上的 `walkRow`、`confirmedRow` 首元，以及默认九段规则的 `widerConfirmedRow` 首元）共享求值，7 段及以上再按（位置，窗口稠密序型）缓存。依据是这些首元在严格保序嵌入下不变（分别由 `ChanLab.Proved.Tower.RowInvariance` 与 `ChanLab.Proved.Tower.WiderInvariance` 证明）；同一位置的窗口里每段的 `source` 也相同。`memo` 按白名单校验：命题里须有可共享的塔首元，塔首元之外只许出现 `=`、`≠`、`some`、`none`、`true`、`false`、数字、`.isSome`、`.isNone`、括号与逻辑连接，塔首元窗口不超过 `span` 上界且不超过 14，否则载入即报错。自己的属性不要标 `memo`，按原样逐对象求值。

在仓库根目录加载工具链后，主控可直接运行：

```sh
python3 -I formal_lab/tools/sm.py mine \
  --len 3..8 \
  --local formal_lab/tools/smallmodel/local.json \
  --local formal_lab/tools/smallmodel/tower.json \
  --import ChanLab.Proved.Tower.RowInvariance \
  --out /tmp/sm-tower-mine
(cd formal_lab && lake env lean /tmp/sm-tower-mine/Candidates.lean)
```

需要覆盖 `span = [0, 8]`（如 `CarryStableW7+0`、`CarryConfW8+0`）的两长度门槛时，把 `--len 3..8` 改为 `--len 3..9`（对象表耗时更长）。

`formal_lab/tools/smallmodel/tower_wider.json` 在同一窗口体系（`w ≤ 8`）上补充默认九段规则的 7 个更宽确认属性，均镜像不变（`dual` 取自身）、标有 `"memo": true`，并由 `ChanLab.Proved.Tower.WiderInvariance` 的保序不变推论背书：

- **第一块经更宽条件确认**（`WiderConfW4+0`、`WiderConfW5+0`、`WiderConfW6+0`、`WiderConfW7+0`、`WiderConfW8+0`）：在位置 `i` 起的 4 至 8 段窗口上，`widerConfirmedRow 0 ((xs.drop i).take w)` 非空，即第一块满足原确认条件或首三段成核且第 4 段即脱核的 3 段极短脱核块条件。窗口 4 至 7 与 `tower.json` 的 `CarryStableW4+0` 至 `CarryStableW7+0` 一一对齐，窗口 7 与 8 与 `CarryConfW7+0`、`CarryConfW8+0` 一一对齐。
- **更宽确认但原条件不确认**（`WiderOnlyW7+0`、`WiderOnlyW8+0`）：在位置 `i` 起的 7 段或 8 段窗口上，`widerConfirmedRow` 非空且原 `confirmedRow` 为空（跨首元合取由 `widerConfirmedRow_and_confirmedRow_mapEmb` 背书），专门区分更宽确认新增覆盖的情形。

联合局部词汇、原塔属性与更宽确认属性出题，在仓库根目录加载工具链后可直接运行：

```sh
python3 -I formal_lab/tools/sm.py mine \
  --len 3..9 \
  --local formal_lab/tools/smallmodel/local.json \
  --local formal_lab/tools/smallmodel/tower.json \
  --local formal_lab/tools/smallmodel/tower_wider.json \
  --import ChanLab.Proved.Tower.RowInvariance \
  --import ChanLab.Proved.Tower.WiderInvariance \
  --out /tmp/sm-tower-wider-mine
(cd formal_lab && lake env lean /tmp/sm-tower-wider-mine/Candidates.lean)
```

若预算较紧、只做快速验证，可把 `--len 3..9` 改为 `--len 3..8`（此时 `span = [0, 8]` 的属性只覆盖长度 8 一档，不满足默认的两长度门槛）。

读结果时注意两点：

- 每个塔属性都是把位置 `i` 当作新起点、以空历史 `past = []` 在切片 `(xs.drop i).take w` 上独立走出的第一块，等同于后缀窗口规范塔第 0 层的第一块；它不带 `i` 之前的既往切点，与整条折线规范塔在位置 `i` 处的切法不是一回事。
- 稳定性定理（`widerConfirmedRow_stable` 与原 `confirmedRow` 稳定性）只管已完成段列的前缀延长；表尾那段如果还在延伸（端点继续移动），不属于前缀延长。在线计算时只能把后面已出现下一段的已完成段交给确认条件，不要对仍在延伸的末段直接套用稳定性结论。

### 接入自己的性质或词汇

- 在 `ChanLabTools/` 或 `ChanLab/` 暴露 Lean 定义。证伪的输入类型为 `List (Seg Nat) → Bool`；分离的两个函数须同返回类型，返回类型提供 `DecidableEq` 和 `ToJson`。可加 `--import <模块全名>` 只加载指定模块，多个模块可重复该选项。
- 证伪和分离会跑完范围内各长度，报告实际判定数、命中数，以及先按长度、再按键字典序选出的见证。退出码 0 表示扫描跑完，不表示性质成立；不加 `--out` 时，结果是标准输出最后一行 JSON。有命中时，`witness.file` 指向与输出同目录的 Lean 文件（未指定输出时写当前目录）；在 `formal_lab/` 可用 `lake env lean <见证文件绝对路径>` 复核。
- `falsify --emit <主题>` 将发现的反例写入已否证区，登记搜索界并运行 `lab.py admit`。入库件不能依赖工具模块；工具定义会被展开并核对与原谓词定义等价，不能无损导出的依赖会报错。独立见证文件仍可使用原谓词核验。
- `table --vocab <文件>` 可改用自己的词汇表。每列记录 `id`、`lean`、`type`、`backed_by` 与 `note`；`lean` 是接收段表的 Lean 项，类型可为 `bool`、`nat`、`option_nat`，后者用 JSON `null` 表示无值。只用受信的本地 Lean 文件和词汇表。默认列的下标从 0 开始，覆盖至 10 段的成核位置；自定义列可读取更多位置。窗尾采用右开下标，超界列按列注释读。
- 用 `python3 -I formal_lab/tools/sm.py selftest` 核对计数、两类搜索、见证、背书标记和确定性。


### 证明完成后，检查每个前提能不能删

```sh
python3 -I formal_lab/tools/sm.py drop --module Chan.Proofs.AltBasics --len 1..7 --out /tmp/alt-drop.jsonl
```

结果按定理全名和绑定下标排序。下标从 0 开始，包含类型和实例的原始绑定位置，但只给非类型类的命题前提判定。用 `--theorem <定理全名>` 可只输出一个定理，判定仍会追踪所选模块内的调用；不指定 `--module` 时只扫描 `Chan.Proofs` 的证明项，不搜反例。公开与私有定理分别计数。

| 状态 | 怎样判定 |
| :--- | :--- |
| `redundant` 多余 | 证明不需要此前提，后续绑定类型与结论也不依赖它。 |
| `necessary` 必要 | 其余前提成立，此前提和结论都不成立。见证在输出旁的 `DropWitnesses/`，经 Lean 内核复核。 |
| `undecided` 未决 | 证明使用此前提，尚无反例。`searched` 写实际搜索界；只扫证明项时为 `null`。 |
| `unsupported` 不支持 | 缺证明体，或前提依赖、定理形状、实例合成、求值、见证复核未过；看 `detail`。 |

多余分两种：证明项未出现此前提时，`via` 为 `null`；每次出现都只把前提原样传给另一条定理的多余参数时，`via` 列出被调定理全名、参数下标和参数名。表头的 `redundant_direct` 和 `redundant_forwarded` 分别计数。工具只追踪原样传参，经 `have` 改写再传不追踪。

删参时，把同一 `group` 的前提和对应调用实参一起删。组名为最底下直接未用的「定理全名#绑定下标」；若多条根经同一个调用者相连，则按定理全名和下标取最小的一条命名。单删下游参数可能留下调用者的未使用形参，被 `--wfail` 拦下。

反例搜索只在 `zigzag` 空间内运行：价格取 `Nat`，枚举各长度的稠密序型，下标取 `0..n`。独立段参数从同一折线各段选取，中枢从主线窗口计算。见证按长度、价位键、参数下标排序；无反例的结果是启发式，不能推广到一般段表。默认到 7 段，同一定理的前提共用一次扫描，墙钟上限默认 120 秒，可用 `--timeout` 调整。`--timings <文件>` 单独记录耗时，不改变结果文件内容。

加 `--emit <主题>` 可把多余、必要、有搜索读数的未决结果分别送入 `Proved`、`Refuted`、`Open`，并运行 `lab.py admit`。空传的多余项暂不入库，`emit_detail` 会说明原因：加强证明需要引用同组中已去掉前提的版本。直接未用的前提照常入库；如果原证明项不能在研究库重精化，只登记为未决。

必要条目优先保留原价格宇宙。如果提升后的实例不能通过内核求值，就入库原加强陈述在宇宙 0 的实例，名称加 `_u0`。一个宇宙中的反例已足以否证原命题族。如果陈述无法重精化，仍保留独立见证和入库失败原因，不妨碍同批的其他条目。
