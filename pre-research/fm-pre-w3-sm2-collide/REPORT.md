# #2596 整段三阶段节奏，w3-sm2 对撞记录

## 环境与揭示

工作目录为 `fm-pre-w3-sm2-collide`，创建前不存在。开始时 AgentStorage 可用 8.0 GiB。按规定先同步乙方，镜像提交 `9449bb93292a8ae4d7db6a374eb05e5202389093`。乙方位于任务目录的 `repo` 子目录，分支 `blind/w3-sm2-n`。已读 #2596 及指定的两条封存评论。

| 对象 | 提交 | 本次实际读取的 SHA-256 |
|---|---|---|
| 引文包 | `b81c03a9229956bc19ee227ddfda660c72cd4421` | `4eb3f395afb896eb08889549605a3de9f12b2f649c579d19eb301c1ca65be0b5` |
| 甲 | `6bb1364425cdb1ff38f1c9dbc10959c5f1d4bec4` | `024602874dccd1f830280d29c0fd933a0cdd8854900141c1046b38ed71d79ffc` |
| 乙 | `defed60a8272c5ff094ac15e483ce49fa4699365` | `1950d69e9ed681b84480b998fc159e91eae003781a8f0a014125fd0a2fcbe7c8` |

## 三处读法

| 原文未定处 | 甲（TimelineF.lean） | 乙（TimelineN.lean） |
|---|---|---|
| 首点前 | 无锚无阶段，30、39、44 至 45 行 | 相同，35、53、60 至 65 行 |
| 旧构造仍形成时再现一类点 | 同侧、反侧均由最近点接管，29、35 至 36 行 | 相同，36、45 至 46、54 行 |
| 未来一类点 | 锚选择只检查不晚于观察切点的点，28、35 至 36 行 | 相同，37、45 至 46、55 行 |

两稿都保留原段表与整份账本交给固定起点读取器；“不看未来的点”是选锚前缀性质，不等于任意改动后缀数据时早先的一类点必不变。力度函数的参数含整份分解。

## 四个公开定义全域逐点等价

证明在 `Comparison.lean`。两个命名空间 F、N 隔离，只有命名空间与字段记号消歧变动。原件另存。OrbStack Linux aarch64，Lean 4.36.0，金源经两步 bind 挂载为 ro，只编译当前工程 Rhythm 所依赖的 Chan 模块，没有编译依赖库。

| 定义 | 结论 | 在 Lean 中使用的等式 |
|---|---|---|
| `Decomposition.reorigin?` | 等价 | `Collide.reorigin_eq`，`rfl` |
| `firstPointAt` | 等价 | `Collide.first_eq`，对换起点的 Option 两分 |
| `rhythmAnchor?` | 等价 | `Collide.anchor_eq`，`List.getLast?_filter` |
| `rhythmTimeline?` | 等价 | `Collide.timeline_eq`，代入锚相等；Option.bind 与 match 逐支相同 |

域为任意宇宙的线序价格、任意带证分解、任意力度函数、任意切点（含越界，第一类点判定另含任意方向）。没有分离路径，没有分离片段，也没有由两稿分离而触发的三类归因或新增候选。两稿在每一处未说之点共享一个读法；四个全域定理不证明这是原文唯一容许的读法。

## 搜索域和统计

价格取 Nat，主干判定不变。采用 #2617 头 `7171ee197302ab0a101903ffd29b2ff4ec73a53e` 的 `hand?`、`segs` 及三个单完成块价格模板；另造有两个真实 `Finished` 证书的 `two?`。两块的 marks 为 [0,8,18]（同侧）或 [0,8,19]（反侧），每个完成块有两个按时间不交的中枢。两块模板的连接段与前后实际端点来自同一条交替方向的价格列。第二块在首次回试处，分别取严格离开、刚好触核；每份都取深度 0、1，原价、64 减原价。全部候选都通过分解构造器：12 份单块加 16 份双块。没有把早先多个起点的读数误算为多份分解。

每份对两个恒定力度函数各查一次；每次扫描从 0 到段数的全部切点，两侧分别换起点后调用主干 `firstPoint`。a、b、c 按分解计，不按命中切点数计；b 在后点处查**前点的同侧**结局，c 必须严格位于前后两个点之间，不能把末点之后的尾部计入。

| 力度 | 分解 | 至少一个一类点 | a 至少两个 | a 同侧 | a 反侧 | b 旧构造未决 | c 真正夹在两点间的中间区段 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 恒真 | 28 | 28 | 16 | 8 | 8 | 8 | 8 |
| 恒假 | 28 | 0 | 0 | 0 | 0 | 0 | 0 |

这是 28 份不同的分解、56 个分解与力度的组合。每种双块关系各有 4 份 b、4 份 c。举例：`cross false` 在 8 一买、19 一卖，旧底在 19 仍 forming；`spaced` 在相同两点之间于 14 已 completed，18 读中间，19 读顶。逐点探查结果在 `scan.log`，计数与价格对偶对拍另由 `Finite.lean` 的 `decide +kernel` 核验。

## 共用候选的结构性质与建议

没有哪一个未说之点产生了稿间分离，因此不创设第三份定义。两稿共享的候选是「首点前无阶段，最近可见一类点接管，未来的一类点不参加选锚」。下表的定理用甲方命名空间书写；由四个逐点等价定理，逐条转移到乙方。

| 性质 | 甲 | 乙 | 证据与准确范围 |
|---|---|---|---|
| P1 预设起点无关 | 已证 | 已证 | `origin_independent`（声明命名空间 Collide）：任意原分解、任意合法新起点与任意切点；重设到待测点会覆盖原起点。 |
| P2 固定读取器一致 | 已证 | 已证 | `fixed_read` 和 `anchor_bounds`：有锚 o 时 o ≤ cut ≤ 段数，重设一定成功，恰好读主干值。 |
| P3 后来的一类点不改变当前读数 | 已证 | 已证 | `Causal.lean:event_prefix`：两分解的段表、价格端点读数、中心列表与深度相同；只要求两侧一类点在 k ≤ cut 相同，不要求之后相同，也不要求力度函数、原起点、完成块表或 marks 相同。特别地固定分解只改力度使未来的点加减，见 `timeline_prefix`。 |
| P4 首点起到末尾有阶段 | 已证 | 已证 | `covered` 对包括末切点的全部区间成立。非空前缀必有锚；同一切点不能两侧皆真，否则同一收笔方向须既向上又向下（`side_exclusive`）。 |
| P5 若要求底顶之间必有一个中间切点 | 有反例 | 有反例 | 交替价格列的第 18、19 切点，底直接到顶；其价格对偶顶直接到底。见下方内核见证。 |
| P6 对偶价格与对称力度 | 界内成立未证 | 界内成立未证 | 基线有 `IsDualDecomp`（两份已给分解之间的关系，`DirectionReadersStructure.lean:73`），没有找到从任意单份分解直接构造其完整价格对偶的函数。按题意以相同深度的 x 与 64−x 组成 14 对；两种恒定力度、每个合法切点均满足底顶互换、中间及无值不变，有限命题已内核证明。一般的成对分解与对偶相容力度未证。 |
| P6 不约束力度并在对偶侧原样使用 | 有反例 | 有反例 | 价格阈值力度可在原价认出一买、镜像侧不认一卖。不是读数器单方缺陷。 |
| P7 单一类点退化 | 已证 | 已证 | `single` 只假定恰有一个一类点，逐点等于以该点为起点的主干读数，包括首点前及越界。 |

P5 在合法切点间出现的有阶段有序对恰好是 {底、中、顶} × {底、中、顶} 全九对。若把无值也算状态，另有（无,无）、（无,底）、（无,顶），合共十二对。恒假只有（无,无）。P3 不是关于任意价格后缀更换的在线性定理：既有力度接口可读整份分解。例如 `Witnesses.lean` 的 `lookAhead` 读第 13 段出口，前 8 段完全相同也可令切点 8 的一类点资格改变，使读数变为无值；此时 P3 所要求的前缀事件相同已不成立。

**取舍与归类。** 在两个封存候选内，三项选择均只有一种；两两一致域为全部合法类型的输入（也包括自然数越界观察），并非只有不重叠样本才一致。第 1 点的“无阶段”与 P7 相容；第 3 点的事件因果性由 P3 保证；第 2 点的最近点接管同时满足 P1 至 P4 和 P7，但不满足“反侧之间至少一个中间切点”。若把后者定为硬条件，第 2 点两稿同时淘汰，不剩幸存者。若仅把 P5 当成描述阶段转移，或不要求离散切点必须采到中间，则两稿都保留，不需要为它们参数化。P6 全称版应先约束力度的价格对偶行为；不能用一个不对称力度的反例选择甲或乙。

引文 108:36 提到中间过程，并未指定离散切点间至少有一次读中间。108:14 描述单次构造的终点，未指定两个独立一类点的构造重叠时哪个作为全局读数。零条稿间分离路径，因而“某方反引文”“真歧义导致分离”“双方反引文”均无已发生的稿间路径可归类。共同反例区分的是两稿与一种加强的引文读法。建议记录四项等价，但在下一步反例审查单列“反侧能否直接切换”；不要以盲写一致来代替这一语义裁定。

## 两稿逐项审阅

| 项目 | 甲 | 乙 |
|---|---|---|
| 原件单独编译 | 退出码 0 | 退出码 0 |
| 定义与签名 | 四个公开 `def`，无辅助声明；返回类型依接口顺序为 `Option (Decomposition P)`、`Bool`、`Option Nat`、`Option Rhythm`；显式力度，任意宇宙线序 | 完全相同。参数换行、局部命名不同，不改变签名 |
| 实现差异 | 换起点用有界性证明；点判定用 Option.any，锚用 reverse.find?，阶段用两层 bind | 换起点定义相同；点判定及阶段用模式匹配，锚用 filter 后 getLast?。后者在列表上构造所有命中，甲倒序查到首个命中就停止查谓词；无运行时间基准 |
| 可计算及端点 | 函数有界遍历并返回 Bool 或 Option，不要求价格可枚举。超段数依次为 none、false、none、none。cut = 段数合法；前缀无点则无锚无阶段；旧构造有结局且没有新点时读中间 | 相同。乙显式列出的“有锚但重设为 none”在 `anchor_bounds` 下不可达；甲 bind 里同一分支也不可达。不会因两侧同时真返回垃圾值，见 `side_exclusive`、`covered` |
| 引文、文档串 | 第 14、22、31、41 行的 108:14 及第 32、42 行的 108:36，六处逐字匹配引文包；换起点、侧别、接管、边界与函数体相符。第 28 行的未来不影响应按 P3 的事件读法理解 | 第 15、39、57 行的 108:36，第 25、38、56 行的 108:14，六处逐字匹配。第 53 行“截断段表内”若按实现描述则不准确：实际只截候选下标，不截传给 firstPoint 的段表、账本或力度参数。第 36 行的“避免……永久锁死”是接管的理由，不是对未来必有新点的保证；第 50、51 行对主干委托、深度分派和左闭右开读法相符 |
| 导入及主干变更 | 首命令 module；仅 public import Chan.Defs.Signal.Rhythm；定义在 @[expose] public section 及约定命名空间。没有复制主干判定体，也没有改主干已有文件。GitHub 比较为基线上新增唯一目标文件、前进一提交 | 相同的 module、导入、公开区与委托。乙的父提交是本地仅收 formal_math 的基线快照，不是主干提交本身；该提交只新增目标文件。将乙工作树已有 formal_math 文件与指定主干解包逐文件比较（排除 .lake 与新增稿），无差异 |

两稿均未使用引文包禁用的声明、求值方式或选项。甲对最近点的搜索不会让未来的点先入选；乙同样只从范围 0 到 cut 过滤。两者均没有多出公开声明或静默补阶段。

## 可直接编译的共同反例及对照

没有稿间分离片段。以下 `Witnesses.lean` 全文给出 P5 直跳、两点间真实中间区、缺少力度对偶条件及不应误读为在线性的四项内核判例。其依赖 `Fixtures.lean` 的构造器与 `RhythmWitnesses.lean` 的价格模板均在同目录。每个 Option.get 均附构造器成功的证明。

```lean
import Fixtures
open W ChanTest.RhythmWitnesses Chan.Defs.Signal
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def cross (dual : Bool) : Decomposition Nat :=
  (two? (priceList false true dual) 0 1).get
    (by cases dual <;> decide)

example :
    hits (cross false) j = [(8,.up),(19,.down)] ∧
    oldAt (cross false) j 8 .up 19 = some .forming ∧
    F.rhythmTimeline? (cross false) j 18 = some .bottom ∧
    F.rhythmTimeline? (cross false) j 19 = some .top ∧
    F.rhythmTimeline? (cross true) j 18 = some .top ∧
    F.rhythmTimeline? (cross true) j 19 = some .bottom := by decide +kernel

def spaced := (two? (priceList false false false) 0 1).get (by decide)
example :
    hits spaced j = [(8,.up),(19,.down)] ∧
    oldAt spaced j 8 .up 14 = some .completed ∧
    F.rhythmAnchor? spaced j 18 = some 8 ∧
    F.rhythmTimeline? spaced j 18 = some .middle ∧
    F.rhythmTimeline? spaced j 19 = some .top := by decide +kernel

def sideByPrice : StrengthJudge Nat := fun d _ _ _ =>
  (d.prices? 0).any fun ab => decide (ab.1 < 20)
def dualFail := (hand? (failPrices.map (64-·)) 8 0).get (by decide)
example :
    F.rhythmTimeline? buyFail sideByPrice 8 = some .bottom ∧
    F.rhythmTimeline? dualFail sideByPrice 8 = none := by decide +kernel

def lookAhead : StrengthJudge Nat := fun d _ _ _ =>
  (d.prices? 13).any fun ab => decide (ab.2 = 24)
example :
    (cross false).steps.take 8 = spaced.steps.take 8 ∧
    F.rhythmTimeline? (cross false) lookAhead 8 = some .bottom ∧
    F.rhythmTimeline? spaced lookAhead 8 = none := by decide +kernel

```

## 复核与运行信息

指定主干 `47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295` 的归档只取 `formal_math/` 与 `scripts/fm_env.sh`，解包后移除压缩件。乙方揭示镜像树内已查到 6893 字节原件，路径为 `pre-research/fm-pre-w3-sm2-blind-n/repo/formal_math/Chan/Defs/Signal/RhythmTimeline.lean`。

`Comparison.lean:117,120,126,130` 是四个逐点等价定理；`Properties.lean` 与 `Causal.lean` 是全域性质证明。四项具体见证、计数和有限价格对偶对拍、全部相邻转移与 b/c 同侧反侧分项分别在 `Witnesses.lean`、`Finite.lean`、`MoreFinite.lean`，三者均通过普通 Lean 内核求值。两份封存原件、合并到不同命名空间的对比文件、这些证明与判例都在指定 Linux 工具链编译成功。构建产物 7.1 MiB，金源已卸载。未跑七步闸门。

在此 Mac 的同一金源布局下，复跑入口为任务目录中的 `orb bash recheck.sh`；脚本自挂载并在退出时卸载。跨机可在任意匹配的 Lean 4.36.0 环境中，用上述指定基线与现成 Mathlib 依赖依次编译 `Comparison`、`RhythmWitnesses`、`Fixtures`、`Properties`，再检查 `Causal` 和三份判例文件。本次报告及证据位于孤立镜像的 `pre-research/fm-pre-w3-sm2-collide/`。
