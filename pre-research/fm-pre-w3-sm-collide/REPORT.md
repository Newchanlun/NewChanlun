# #2596 第二、三组：两份封存稿的对撞

基线 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`。乙方揭示镜像 `b93094c1921554685cce704b1c513709d7584590`。封存稿未修改。引文包、甲稿、乙稿按字节核对的 SHA-256 分别为：

```text
cc3f573219b034c28d27f74aba72ef8399053f1498583e815c02f8a2d83332ca  PACK.md
d6d48f225d2a0bf4e12d479a9bfbb01c22c998c7875449fb6c475bd09034a3a6  RhythmF.lean
961c93e817b4d10674fc19f4c5329f12cd2c351589e9d08030bc3d245f039ade  RhythmN.lean
```

引文包提交 `33beaa8cff286eb555e4b0421f9ed602b04b5098`，甲方头 `89db04794a54b70eb5aa702c689c63664f97c7dd`，乙方头 `95c1ce9d68fa92c10d63bcd1d1210a1b16d82934`（7643 字节）。Mac 根卷可用约 10 GiB，不足 12 GiB，Orb 的 /var/tmp 可用约 11 GiB。按任务例外挂载只读金源，Orb 中本任务 packages 的挂载选项为 ro,relatime。工具链为 aarch64 Linux Lean 4.36.0。

## 逐对结论

| 定义 | 结论 | 内核证据（formal_math/Collide.lean 的 Collision 命名空间） |
|---|---|---|
| `ConstructionOutcome` | 等价 | `outLeft`、`outRight`（162、163 行）：两方向复合都是恒等。 |
| `constructionOutcome?` | 等价 | `outcomeEq`（286 行）：对任意分解、力度、方向、切点，甲的结果经 `Option.map outF` 等于乙的结果。 |
| `inConstruction` | 等价 | `insideEq`（314 行）：两方的 Bool 逐点相等。 |
| `Rhythm` | 等价 | `rhLeft`、`rhRight`（168、169 行）：两方向复合都是恒等。 |
| `rhythmAt?` | 等价 | `rhythmEq`（332 行）：两方的可选阶段经 `Option.map rhF` 逐点相等。 |

**结论：五对都等价，无分离，无未定。** 结论量化到任意宇宙层的线序价格、任意持证分解、任意力度函数及任意自然数切点，不靠有限搜索推广。两稿一致的是“以当前 origin 为锚的阶段读数”；是否把它用作所有有效切点的全局阶段，仍需主控明确。

## 引文包五个未说之点

甲、乙行号分别指任务根目录的 `RhythmF.lean`、`RhythmN.lean`。

| 未说之点 | 甲方 | 乙方 |
|---|---|---|
| 谁是所引发的中枢 | 取账本顺序中首个 `origin ≤ z.start` 的同级枢。三类点须以该枢为当时最近已确立枢。22 至 32 行。 | 同样取首个，不取最新一个。33 至 35、45 至 52 行；没有这个枢时直接返回构造中。 |
| 首个三类点当刻 | 起点含、终点不含；终点当刻已经完成或失败。35 至 48、52 至 54 行。 | 同一左闭右开读法，25、45 至 60 行。扫描比甲多看起点，但起点不可能已经确立新枢。 |
| 深度零 | 正式三类点与类三类点取布尔或；由主干互斥深度门，在零深度只可能读到类三类点。26 至 32 行。 | 显式按深度分派：零深度类三类点，正深度正式三类点。26、36 至 44 行。 |
| 尚无一类点 | 两侧起点均无一类点，则无阶段。42、62 至 71 行。 | 同样无阶段。28 至 31、69 至 83 行。两方都只检查固定起点，不查此前或此后是否另有一类点。 |
| 结局至下一起点之间 | 已结束且切点有效，返回中间。62 至 71 行。不改起点就继续返回中间。 | 同为中间。69 至 83 行。下一次一类点不会由这个函数自动找出。 |

## 为什么三处写法不同却没有分离

1. **扫描多出的起点。** 主干 `Phase.lean:138` 的 `recent` 要求新枢同时满足 `origin ≤ z.start`、`z.start + 3 ≤ cut`。`cut = origin` 时无解。所以甲扫描 `(origin,cut]`，乙扫描 `[origin,cut]`，都读到同一个首事件。证明为 `recentOrigin`、`eventOrigin`、`scanBounds`。
2. **同刻三买和三卖。** 甲若两侧同真会按所问侧返回完成；乙会跳过该切点。主干的三买要求回试段向下，三卖要求同一回试段向上（`Chan/Defs/Center/Center.lean:112,119` 的买卖事件及其相邻定义）。`thirdAtDisjoint`、`thirdDisjoint` 证明同真不可达；`rawOr`、`rawIf` 证明两种深度分派都读同一 `thirdPoint`；`scanF` 将首次命中的两种列表扫描对齐。
3. **两侧构造都有值。** 甲在进行中优先底、再顶；乙的最后分支会返回 `none`。两侧同时有值要求同一锚点既一买又一卖。证明 `firstExclusive` 由主干 `firstPointWith_main_eq` 和 `firstPoint_buy_sell_disjoint` 得出互斥，不限于规范塔。

没有甲乙输出不同的输入，三种分离归类均无实例，也没有分离片段。下文的 `fixedOrigin` 改变了输入起点，展示双方共有的接口边界，不能把它记作甲乙分离。

## 各稿的接口与问题

* **甲方。** 两个枚举各派生 `DecidableEq`（15 至 17、58 至 60 行）；三个读取函数的返回类型依次是 `Option ConstructionOutcome`、`Bool`、`Option Rhythm`。有两个额外公开辅助定义：`Decomposition.inducedCenter?` 返回 `Option (Center P)`；`inducedThird` 返回 `Bool`。前者没有观察时刻参数，直接调用可看见账本中尚未在当前切点确立的未来枢，也不检查一类点；它本身不是实时信号。五个固定接口内部有 `recent` 和一类点门，没有把这个未来枢提前判成事件。`constructing/failed/completed` 对应乙的 `forming/failed/completed`；阶段构造子都是 `bottom/middle/top`。
* **乙方。** 枚举同样有 `DecidableEq`（17 至 19、65 至 67 行），三个返回类型与甲一致，不额外公开辅助定义。`hasThird` 和 `hit` 是局部绑定。`inConstruction` 用 `==`，甲用可判定的命题等号转 Bool（甲 54、乙 60 行），结果相同。51 行忽略同一切点三买三卖同真，83 行拒绝两侧都有结局，两种分支均由上述互斥排除。71、73 行的“尚未出现”“下一次”不能当作跨起点扫描的承诺。
* **无值与信息丢失。** 两稿都在 `cut < origin`、`cut > steps.length` 或起点不是所问侧的一类点时给出无结局。末切点等于长度时不越界。有效起点尚无引发枢或尚无首事件时给出构造中，不是无值。`inConstruction = false` 不能区分无值、失败和完成，要区分时读 `constructionOutcome?`。节奏在越界或起点两侧均非一类点时无值。相对于固定锚点的这份合同，未发现可达的额外垃圾值。
* **引文与模块。** 两方都以 `module` 起首，唯一导入是 `public import Chan.Defs.Signal.Points`，定义在 `@[expose] public section` 的 `Chan.Defs.Signal` 内，价格类型均为 `Type u`。逐条核过代码，均直接调用主干 `firstPoint` 及四个三类点读取器，未复制其定义体。对全文档串逐字比对：甲的 `108:14` 在 14、21、27、39、51 行，`108:36` 在 57、64 行；乙分别在 16、27、57、74 行及 64、75 行。全部与引文包第二节一致，两稿均无包中禁用的命令。对应博文第 14、36 行在第 44 行正文界之前，不含注者标记或行内注。

## 有限搜索与阳性对照

小域是价格 `{0,1,2}`、段数 1 至 12 的全部严格交替共端折线，共 3,184 条；每段来源跨度为 `[i,i+1]`，端价为相邻两个价格。每条各跑三条规则，方向策略均取 `firstSegment`。用 `rank` 的占优尾端生成切点，逐层粗化；每座塔均检查 `ValidDecomp` 和 `IsCanonical`。每层包括塔顶都经 `Decomposition.ofTowerStage?` 提取。账本在各完成块和尾部以从左到右首个不重叠的成核三段取枢，并实际构造 `Finished` 和 `StageLedger` 证书；不声称枚举同一塔的所有可能账本。

一份“含起点分解”是一个固定来源、规则、层、账本与 `origin` 的输入实例，不跨规则或来源按值去重。每层枚举 `origin = 0,…,steps.length`，每个起点都跑恒真和恒假力度、买卖两侧、`cut = 0,…,steps.length + 1`。阳性按分解计，只要任一侧在任一力度下有一类点就计一次。一个“读数”是一个（含起点分解，力度，观察切点）组合，同时核对节奏及两侧的结局、是否在构造中。

| 来源 | 塔数 | 认证层或直接账本数 | 含起点分解 | 有一类点 | 读数组合 | 不一致 |
|---|---:|---:|---:|---:|---:|---:|
| 小域 `carryNineRule CarryNineParams.default` | 3,184 | 5,912 | 41,816 | 0 | 959,984 | 0 |
| 小域 `sameLevelRule 0 noCapRule` | 3,184 | 6,352 | 49,728 | 0 | 1,070,320 | 0 |
| 小域 `noCapRule` | 3,184 | 3,184 | 36,360 | 0 | 927,248 | 0 |
| 补充：79 段共端规范塔的指定深度 1 层 | 1 | 1 | 10 | 1 | 220 | 0 |
| 补充：直接手工构造，2 个深度零、2 个深度一 | 不适用 | 4 | 58 | 4 | 1,800 | 0 |
| **总计** | **9,553** | **15,453** | **127,972** | **5** | **2,959,572** | **0** |

小域三规则共 15,448 个层账本、127,904 份含起点分解；无提取失败，**域内一类点阳性确为零**。补充塔用基线 `ChanTest.Fm2555TrendReachabilityWitnesses.joined79DecT`：整数价的 79 段严格交替共端折线，`carryNineRule` 取 `seeded / mayIncludeFirst / searchLead=true`。塔在基线已有规范性证明；本次直接调用现行 `firstPoint`，切点 9、恒真力度得到一买。统计日志中补充项的 `towers := 0` 表示未在小域生成器中新造塔，是对一座既有塔的指定层作观察。

人工补充使用只许可 `(0,8)` 块的测试规则，收笔方向取段的方向，不把它们计为规范塔。13、14 段的两条自然数折线与各自的价格镜像都有证书；起点均为 8。深度零买侧在切点 13 由类三卖转为失败，在另一条路径的切点 14 由类三买转为完成；深度一卖侧镜像在相同切点分别经正式三买失败、经正式三卖完成。合计三个一买、两个一卖，全部来自恒真力度，恒假力度无阳性。`formal_math/Hands.lean:63` 的 `handBoundaries` 用 `decide +kernel` 固化阳性和终点。搜索源在 `formal_math/Search.lean`、`formal_math/HandCounts.lean`，原始统计在 `search.log`、`handcounts.log`。

## 给主控的口径建议

五对可以按等价交棒。若声明要表达 `108:36` 的“任何走势”在任一有效切点都有底、中间或顶，先决定由谁定位或更新一类起点。两稿都把这件事留给调用方。有具体区别：同一条 14 段折线及账本，同一恒真力度，观察切点均为 8；起点取 0 时甲乙都无阶段，起点取 8 时甲乙都返回底。证据是 `formal_math/Hands.lean:79` 的 `fixedOrigin`（`by decide`）。这是引文包第 4 项容许而非已经裁定的选择，不宜把“本起点不是一类点”解释成“历史上没有出现一类点”。

## 复核入口

完整同文件证明为 `formal_math/Collide.lean`。生成时只把两份封存稿的定义置于独立的 `Chan.Defs.Signal.F`、`Chan.Defs.Signal.N`，并把甲的辅助字段点记法展开为对同一函数的显式应用；根目录的两个原件保留封存字节。第 154 行之后是对应函数、辅助引理和逐点证明。没有第三份业务定义，没有入库证明。Orb 的普通构建只构建本项目模块并读取预编译依赖；未跑七步闸门。

任务结束时卸载本任务的只读绑定。若要在本机任务目录复跑，先在 Orb 把 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以 `bind,ro` 挂到本任务的 `formal_math/.lake/packages`。在同一基线、依赖已准备的 `formal_math/` 内可依次运行：

```sh
lake build --wfail Chan.Proofs.DirectionReadersCoupling ChanTest.Fm2555TrendReachabilityWitnesses
lake env lean -o .lake/build/lib/lean/Collide.olean Collide.lean
lake env lean -o .lake/build/lib/lean/Hands.olean Hands.lean
lake env lean --run Search.lean
lake env lean --run HandCounts.lean
```

本次实际编译与执行在任务独占的 `.lake/build` 写结果，以上同文件证明、手工见证和两次搜索均退出 0。
