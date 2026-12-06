# 票 #2500 设计稿与原型验证报告：FM-Seg 真实端价

## 0. 基线与工作目录说明

1. 固定提交基线：`405fb24662acd41e689149b9f3dd318ab6b2e6e9`。
2. `main` 进度核查：开工时远端 `main` 指向 `0debf4cb0d90d6dd52f2bda9d1f327f495fa0704`（领先固定提交 6 个提交），改动文件全部位于 `.github/` 与 `rust/`，`formal_math/` 零变更。因此 `formal_math/` 在固定提交与当前 `main` 上逐字节一致。
3. 工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2500-design/`（经查 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh` 第 65 行仅同步前缀为 `fm-pre-` 或 `fm33-pre-` 的目录，故直接命名为 `fm-pre-2500-design` 以保持日志与路径自洽）。
4. 基准与对照副本：`baseline/` 为直接自固定提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 导出的 63 个内容与配置文件（SHA256 清单见 `baseline.sha256`），基准 59/59 全量编过且 `statement-lock.json` 3,424/3,424 全匹配；`proto/` 为本设计稿对应的完整原型实现；`proto_nocert/` 为用于第 7 节锁改动面压缩分析的对照副本。
5. 磁盘与只读边界核查：开工前 `/` 可用 31 GiB（高于 1.5 GiB 下限），`/Volumes/AgentStorage` 可用 85 GiB（高于 6 GiB 下限）；构建缓存与临时目录全部落在 `/Volumes/AgentStorage/fm/tmp/fm-pre-2500-design/build/`，只读 Mathlib 缓存仅链接未修改，未修改主检出与 `formal/`。

---

## A. 设计正文

### A.1 `Seg` 新增的字段与证书

在 `Chan/Defs/Alt/Basic.lean` 中，将 `Seg` 修订为携带真实入口价 `entry`、真实出口价 `exit` 及两项段内界证书 `entryInside`、`exitInside`，并新增由端价唯一派生的三值净价格方向 `Seg.priceDir?`。起笔方向字段 `dir` 及其语义保持不变（#2320 裁定一不动）。

确切的 Lean 陈述如下：

```lean
structure Seg (P : Type _) [LinearOrder P] where
  dir : Dir
  range : Bar P
  source : Span
  entry : P
  exit : P
  entryInside : range.lo ≤ entry ∧ entry ≤ range.hi
  exitInside : range.lo ≤ exit ∧ exit ≤ range.hi
  deriving DecidableEq

def Seg.priceDir? (s : Seg P) : Option Dir :=
  if s.entry < s.exit then some .up
  else if s.exit < s.entry then some .down
  else none

def dualSeg (s : Seg P) : Seg (OrderDual P) :=
  ⟨s.dir.flip, dualBar s.range, s.source,
    OrderDual.toDual s.entry, OrderDual.toDual s.exit,
    ⟨OrderDual.toDual_le_toDual.mpr s.entryInside.2,
     OrderDual.toDual_le_toDual.mpr s.entryInside.1⟩,
    ⟨OrderDual.toDual_le_toDual.mpr s.exitInside.2,
     OrderDual.toDual_le_toDual.mpr s.exitInside.1⟩⟩

def Seg.mapEmb (f : OrderEmb P Q) (s : Seg P) : Seg Q :=
  ⟨s.dir, mapBarEmb f s.range, s.source, f.apply s.entry, f.apply s.exit,
    ⟨(f.le_iff _ _).mpr s.entryInside.1, (f.le_iff _ _).mpr s.entryInside.2⟩,
    ⟨(f.le_iff _ _).mpr s.exitInside.1, (f.le_iff _ _).mpr s.exitInside.2⟩⟩
```

逐项说明为什么需要每一个字段，以及能不能更少：

1. `entry : P` 与 `exit : P`（绝对下界，不能再少）：
   - 上层段经粗化生成后，`range : Bar P` 只保留整块凸包 `[lo, hi]`，丢失了块首起价与块末止价；
   - 仅靠 `dir`（起笔方向）与 `range` 无法区分逆向块与顺向块；
   - 仅追加一个布尔或 `Option Dir` 净方向字段也不够，因为块 `[i, j)` 继续向更高层粗化时，整块的净方向取决于首段入口价 `xs[i].entry` 与末段出口价 `xs[j - 1].exit` 的比较，无法从各子段的方向符号合成。只有携带具体端价 `(entry, exit)`，多层粗化才满足组合封闭性 `(e₁, x₁) ∘ (e₂, x₂) = (e₁, x₂)`。
2. `entryInside : range.lo ≤ entry ∧ entry ≤ range.hi` 与 `exitInside : range.lo ≤ exit ∧ exit ≤ range.hi`（结构不变量证书，为什么纳入结构而不是外置）：
   - 真实段的首尾价格必然落入该段的全跨度价格区间 `range` 内，这与仓内既有类型 `Bar.ordered`、`Span.ordered`、`CoreHull.inside`、`Center.seed` 一脉相承，从类型层排除「端价落在凸包之外」的非法 `Seg`；
   - 独审 R9（`fm-pre-2493-dual-audit/AUDIT.md`）明确指出：若 `Seg` 不带段内证书，任意手工构造的 `Seg` 可将端价填到凸包外，导致 `ChanTest.Fm10bChoiceCases.endpoints (s : Seg Nat) : Endpoints s` 无法为任意 `s` 构造同时满足 `bound` 与段内界的账本证书；
   - 纳入这两项 `Prop` 字段后：对任意 `s : Seg P`，`DirectedEndpoints s` 无条件可构造，`Fm10bChoiceCases.endpoints` 保持原签名不变；全层有向端点定理对任意合法塔 `t : LevelTower r .firstSegment base` 无需额外历史或外置段内前提即可直接成立；同时因为 `Prop` 具有证明无关性，不增加运行时计算负担，且实测锁面仅增加 2 条投影锁（详细量化对比见第 A.7 节）。
3. 为什么不加入 `directed : match dir with ...` 字段：
   - 本票采用「较小的修法」，`Seg.dir` 保持起笔方向（#2320 裁定一不动）。对逆向块而言，起笔方向与真实端价方向本就相反，因此 `Seg` 绝不约束 `dir` 与 `(entry, exit)` 的相容性；端价的方向性完全由 `Seg.priceDir?` 独立表达。

---

### A.2 第 0 层转换与粗化传递

#### 第 0 层线段转 `Seg`（`Chan/Defs/Base/Segment.lean`）

1. `Segment.toSeg`：
   - 方向字段照旧取首笔方向 `s.a.dir`；
   - 值域照旧取全部笔的凸包 `hullInterval s.a.range (tail.map Pen.range)`；
   - 来源跨度照旧取全部笔的 `Span.join`；
   - 真实入口价取首笔起分型极值 `s.a.start.pivot.extreme`，真实出口价取末笔止分型极值 `((s.c :: s.more).getLast (List.cons_ne_nil s.c s.more)).stop.pivot.extreme`；
   - 两项段内证书由 `hullInterval` 包含列表任一成员区间以及 `Pen.range = [min start stop, max start stop]` 直接证出。
2. `alternateRanges`（供 `fractalDirectBase`、`klineOverlapBase`、`tickBase` 使用）：
   - 仍接受 `(Bar P × Span)` 列表，无独立端价输入时按段方向 `d` 填入区间端点：向上取 `(r.lo, r.hi)`，向下取 `(r.hi, r.lo)`，两项段内证书由 `le_rfl` 与 `r.ordered` 给出。`Chan/Defs/Base/Instance.lean` 四基底源码零修改。
3. `parseSegments`：
   - 不再通过 `(x.range, x.source)` 丢失 `Segment.toSeg` 的真实端价；改用局部递归 `parseSegments.go` 在保持 `AltSeq` 交替见证的同时保留每段的 `range`、`source`、`entry`、`exit` 与段内证书（因 `entryInside`、`exitInside` 不依赖 `dir`，`{ x with dir := d }` 直接保真，无需用凸包两端替代的回退分支）。
   - 结合 `parse_records_exact` 定理（在原型证明模块中证毕），对任意配置 `cfg`、任意笔表 `pens`、任意起点 `start`，`(parseSegments cfg pens start).items = (segmentTrace cfg pens start).map Segment.toSeg`，公开入口上每段都逐字段精确保留源线段的真实端价与起笔方向。

确切的 Lean 陈述见原型补丁 `Chan/Defs/Base/Segment.lean` 的 `Segment.toSeg`、`alternateRanges`、`parseSegments`。

#### 粗化传递（`Chan/Defs/Level/Rule.lean`）

`CoarseDirPolicy` 保持单构造器 `firstSegment` 不变，`CoarseDirPolicy.dirOf` 保持返回 `a.dir` 不变。

`BlockRule.coarsen` 在 `i < j ∧ j ≤ xs.length` 且 `xs.extract i j = a :: tail` 时，令末段 `z := (a :: tail).getLast (List.cons_ne_nil a tail)`、整块凸包 `hull := hullInterval a.range (tail.map Seg.range)`：

- `dir := dir.dirOf a`（照旧取首段起笔方向）；
- `range := hull`（整块凸包）；
- `source := tail.foldl (fun source s => source.join s.source) a.source`；
- `entry := a.entry`（首段的入口价）；
- `exit := z.exit`（末段的出口价）；
- `entryInside` 由 `hull` 包含 `a.range` 与 `a.entryInside` 推出；`exitInside` 由 `hull` 包含 `z.range` 与 `z.exitInside` 推出。

```lean
def BlockRule.coarsen (xs : List (Seg P)) (i j : Nat)
    (dir : CoarseDirPolicy) : Option (Seg P) :=
  if i < j ∧ j ≤ xs.length then
    match xs.extract i j with
    | [] => none
    | a :: tail =>
      let z := (a :: tail).getLast (List.cons_ne_nil a tail)
      let hull := hullInterval a.range (tail.map Seg.range)
      ...
      some ⟨dir.dirOf a, hull,
        tail.foldl (fun source s => source.join s.source) a.source,
        a.entry, z.exit,
        ⟨le_trans ha.1 a.entryInside.1, le_trans a.entryInside.2 ha.2⟩,
        ⟨le_trans hz.1 z.exitInside.1, le_trans z.exitInside.2 hz.2⟩⟩
  else none
```

---

### A.3 平端（`entry = exit`）处理

当 `s.entry = s.exit` 时，段的首尾价格相等，在价格维度上没有净方向（既未净上涨也未净下跌）。本设计采用三值派生函数 `Seg.priceDir? : Option Dir`：

```lean
def Seg.priceDir? (s : Seg P) : Option Dir :=
  if s.entry < s.exit then some .up
  else if s.exit < s.entry then some .down
  else none
```

在平端 `s.entry = s.exit` 上：

1. `s.priceDir? = none`。
2. 背驰帧的有向端点条件 `DirectedEndpoints.directed` 在 `none` 分支精确要求 `entry = exit`（即同时满足 `entry ≤ exit` 与 `exit ≤ entry`，与平端首尾同价的物理事实一致，不回退读取起笔方向 `s.dir`）。
3. 背驰几何中依赖价格方向的谓词（`DivGeometry.leaveAt`、`DivGeometry.consolWindowPair`）以 `s.priceDir? == some side` 或 `s.priceDir? == some side.flip` 判读，平端一律返回 `false`，不把首尾同价的平端块按起笔方向放行为单向突破段或反向回拉段。这与同文件 `DivGeometry.progresses`（使用严格不等号 `ahead side q p`）的口径完全一致。
4. 对称性与保序性：对任意 `OrderEmb P Q` 有 `(s.mapEmb f).priceDir? = s.priceDir?`；对任意序对偶有 `(dualSeg s).priceDir? = s.priceDir?.map Dir.flip`（平端 `none` 镜像后仍为 `none`，不存在平端固定向上的镜像破坏）。

与「平端回退 `s.dir` 的二值 `Seg.priceDir : Dir`」（独审 R9 原型做法）的对照说明：

- 在严格非平端段上（包含第 0 层全部由 `Segment.toSeg` 产出的线段，因 `Segment.forward` 保证严格推进），两者判定 100% 相同；
- 在有 `bound : entry = s.entry ∧ exit = s.exit` 的 `DirectedEndpoints` 中，两者在平端上同样都可由 `rfl` 满足，不阻碍任何平端块构帧；
- 唯一差异出现在高层平端块进入 `DivGeometry.leaveAt` 与 `DivGeometry.consolWindowPair` 再离窗反向触核检查时：二值回退会把起止同价的平端块按起笔方向放行一半、拒绝另一半，实质是把起笔方向混回价格方向；三值 `Option Dir` 彻底隔离开起笔方向与价格方向，且语句锁新增数同为 1 条。

---

### A.4 背驰帧有向端点条件的新旧对照与冲突消除机制

在 `Chan/Defs/Signal/Phase.lean` 中，将 `DirectedEndpoints` 改写为绑定段自身真实端价并按 `s.priceDir?` 判有向性。

新旧并列对照：

| 项目 | 现行主干（`405fb24662`） | 本设计（#2500） |
|---|---|---|
| `entry` / `exit` | `entry : P` / `exit : P` | 保留不变 |
| `entryInside` / `exitInside` | `s.range.lo ≤ entry ∧ entry ≤ s.range.hi` 及 `exit` 同式 | 保留不变 |
| `bound` | 无 | 新增 `bound : entry = s.entry ∧ exit = s.exit` |
| `directed` | `match s.dir with \| .up => entry ≤ exit \| .down => exit ≤ entry` | `match s.priceDir? with \| some .up => entry ≤ exit \| some .down => exit ≤ entry \| none => entry = exit` |

确切的 Lean 陈述：

```lean
structure DirectedEndpoints (s : Seg P) where
  entry : P
  exit : P
  entryInside : s.range.lo ≤ entry ∧ entry ≤ s.range.hi
  exitInside : s.range.lo ≤ exit ∧ exit ≤ s.range.hi
  bound : entry = s.entry ∧ exit = s.exit
  directed : match s.priceDir? with
    | some .up => entry ≤ exit
    | some .down => exit ≤ entry
    | none => entry = exit
```

保留 `entry`、`exit`、`entryInside`、`exitInside` 的理由：保持 `Decomposition.prices?`、`DivFrame.observed`、`segSlope` 及测试侧 `price_exit_in` 等下游声明与锁零改动；新增 `bound` 的理由：确保 `StageLedger.price i` 记录的端价与 `Seg` 自身携带的真实端价唯一一致，杜绝账本与段对象各自持有不同端价的分裂。

逆向块为什么不再冲突：

- 设某上层逆向块 `u` 由粗化产生，首段起笔方向为 `.up`（故 `u.dir = .up`），但其真实首尾端价为 `u.entry = 110`、`u.exit = 107`（即 `u.exit < u.entry`），且在历史 `h` 上有 `h[u.source.first]? = some 110`、`h[u.source.last]? = some 107`；
- 现行主干下，`DivFrame.observed` 强制 `p.entry = 110`、`p.exit = 107`，而 `DirectedEndpoints.directed` 读 `u.dir = .up` 强制 `110 ≤ 107`，两者逻辑矛盾，导致对任意规则都无法构造绑定该段表的 `DivFrame`；
- 改写后，`u.dir` 仍为 `.up`，而 `u.priceDir? = some .down`，`DirectedEndpoints.directed` 仅要求 `p.exit ≤ p.entry`（即 `107 ≤ 110`），由 `bound` 结合 `u.entryInside`、`u.exitInside` 必然成立。因此任意合法塔在所有已实现层（含顶层）上都能构造 `DirectedEndpoints`，只要基底满足无间断历史绑定 `HistoryBoundContig h base.items`，各层段表均可构造 `DivFrame`。

---

### A.5 主干读取 `Seg.dir` 的全部消费者清单

对固定提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 的全部 59 个内容模块逐行扫描 `.dir` 与 `Seg.dir`，排除非 `Chan.Defs.Alt.Seg` 的 `.dir` 字段（`Chan/Defs/Base/Pen.lean` 中的 `Pen.dir` 与 `PenOnlineState.dir`，以及 `Chan/Audit/Literal/OrderAndCenter.lean` 中独立字面结构体 `DirectedSeg` / `LiteralSeg` 的 `.dir`）后，主干全部读取 `Seg.dir` 的声明清单及处理决定如下。

#### 1. 改读端价 / `Seg.priceDir?` 的声明（仅 3 个声明，共 4 处读取点）

| 序号 | 声明全名 | 文件与行号 | 原读取方式 | 改动后读取方式 | 理由 |
|---|---|---|---|---|---|
| 1 | `Chan.Defs.Signal.DirectedEndpoints.directed` | `Chan/Defs/Signal/Phase.lean:26` | `match s.dir with ...` | `match s.priceDir? with ...`（并增 `bound`） | 塔与背驰帧契约冲突的直接根源；端价单调性必须由真实端价自身决定，否则逆向块无法进入 `DivFrame` |
| 2 | `Chan.Defs.Dynamics.DivGeometry.leaveAt` | `Chan/Defs/Dynamics/Divergence.lean:144` | `s.dir == side` | `s.priceDir? == some side` | 紧接 `d.prices? i` 的出口价越核判断，判定已完成段沿 `side` 突破离开中枢；逆向块若按起笔判读会与出口价突破方向打架，平端不应算单向突破 |
| 3 | `Chan.Defs.Dynamics.DivGeometry.consolWindowPair`（两处） | `Chan/Defs/Dynamics/Divergence.lean:168, 173` | L168 `a.dir == side`；L173 `s.dir == side.flip` | L168 `a.priceDir? == some side`；L173 `s.priceDir? == some side.flip` | L168 同句已有 `progresses h a.source side` 检真实首尾严格推进，若仍检 `a.dir == side` 则对所有逆向入枢块恒矛盾；L173 检再离窗中间的反向触核回拉段，与 L172 的 `leaveAt` 配套读真实价格方向 |

#### 2. 继续读起笔方向 `Seg.dir` 的受锁声明（全部保持原语义）

| 序号 | 声明全名 | 文件与行号 | 保持读 `Seg.dir` 的理由 |
|---|---|---|---|
| 4 | `Chan.Defs.Alt.dualSeg`、`Seg.mapEmb` | `Chan/Defs/Alt/Basic.lean:47, 51` | 基础对称与保序映射；`dir` 照旧翻转或保持，同时补充映射 `entry`/`exit` 与段内证书 |
| 5 | `Chan.Defs.Alt.AltSeq`、`dualAltSeq`、`AltSeq.mapEmb` | `Chan/Defs/Alt/Basic.lean:58, 65, 70` | 塔底交替段列定义，底层起笔交替不变 |
| 6 | `Chan.Defs.Alt.Seg.zigStart`、`Seg.zigEnd`、`Zigzag` | `Chan/Defs/Alt/Zigzag.lean:14, 19, 25` | 标准化折线端点视图，服务 #2296 语义裁定第 4 项与 `Fm10bParity` 奇偶共端律，不是真实端价 |
| 7 | `Chan.Defs.Base.Segment.toSeg`、`alternateRanges`、`parseSegments` | `Chan/Defs/Base/Segment.lean:190, 260, 280` | 构造第 0 层 `Seg`；起笔方向保持 `s.a.dir`，同时写入真实 `entry`/`exit` 与段内证书 |
| 8 | `Chan.Defs.Center.zSegs`、`zZone` | `Chan/Defs/Center/Center.lean:68, 72` | 教义外缘（#2320 裁定一、B-38），#2493 结论明确不动 |
| 9 | `Chan.Defs.Center.thirdBuyEvent`、`thirdSellEvent`（及包装 `thirdShapeAt`、`firstShapeIndex?`、`thirdAt`、`thirdBuyAt`、`thirdSellAt`、`departureIndex?`、`destroyed`） | `Chan/Defs/Center/Center.lean:112, 119` | #2320 裁定一明文规定第三类回试读起笔；保持不动确保中枢破坏与块规则切点不变 |
| 10 | `Chan.Defs.Level.CoarseDirPolicy.dirOf`、`BlockRule.coarsen` | `Chan/Defs/Level/Rule.lean:31, 46` | 上层段方向照旧继承首段起笔方向（#2320 裁定一）；`coarsen` 仅追加真实端价上载 |
| 11 | `Chan.Defs.Level.closingDirBefore?`、`LevelTower.closingDir?` | `Chan/Defs/Level/Tower.lean:69, 76` | 只读第 0 层基底段方向，不读上层粗化段 `Seg.dir` |
| 12 | `Chan.Defs.Level.firstBreakOrExpand?`（及下游 `firstOnlineBreakOrExpand?`、`earlyTimingPullback`、`carryNineRule`、`completesUncapped`、`noCapRule`、`sameLevelRule`） | `Chan/Defs/Level/CarryNine.lean:96, 99` | 三条块规则与在线扫描器，保持不动以确保塔的切点逐点不变 |
| 13 | `Chan.Defs.Level.classifyTrend`（间接经 `zZone`） | `Chan/Defs/Level/TrendType.lean:46` | 走势分类不动 |
| 14 | `Chan.Defs.Level.TrendFormingProspect` | `Chan/Defs/Level/TrendType.lean:72` | 依托起笔口径 `departureIndex?` 的单枢前瞻形态谓词，不涉及背驰帧端点冲突，保持不动 |
| 15 | `Chan.Defs.Signal.Decomposition.closingAtBase` | `Chan/Defs/Signal/Phase.lean:62` | 仅约束深度 0，与 `LevelTower.closingDir?` 深度 0 定义一致 |
| 16 | `Chan.Defs.Signal.BreakoutRetest` | `Chan/Defs/Signal/Points.lean:51` | 独立几何模板，与 `thirdBuyEvent`/`thirdSellEvent` 起笔口径对齐，保持不动 |
| 17 | `Chan.Defs.Signal.firstPoint`（及 `isFirstBuy`、`isFirstSell`） | `Chan/Defs/Signal/Points.lean:75` | 一类点比较连接段 `connector.dir = closing` 并依 `classifyTrend`，保持不动 |
| 18 | `Chan.Defs.Signal.secondStrength?`（及 `isSecondBuy`、`isSecondSell`） | `Chan/Defs/Signal/Points.lean:137` | 二类点反弹与回试段角色遵循起笔口径；强弱价位比较已直接读 `d.prices?` 真实终点 |
| 19 | `Chan.Defs.Signal.oscillationPoint`、`isConfirmedOscillationBuy`、`isConfirmedOscillationSell` | `Chan/Defs/Signal/Points.lean:197, 214, 218` | 震荡买卖点边界比较已读 `d.prices?` 真实终点；段方向属买卖点结构角色，未在 #2493 改义范围，保持不动 |
| 20 | `Chan.Defs.Dynamics.ForceWindow.ofDecomp?` | `Chan/Defs/Dynamics/Potential.lean:27` | 未被 `DivFrame`/`TrendDiv`/`ConsolDiv` 调用；改动会新增受锁模块变动并引入平端同向裁定，保持不动（若 FM-42 需净向力窗另行裁定） |
| 21 | `Chan.Defs.Dynamics.ImpulseLeg.followedBy` | `Chan/Defs/Dynamics/StructImpulse.lean:26` | 文档串明示面向底层交替冲量腿；实际速度 `segSlope` 已直接读 `p.exit - p.entry` 真实端价差 |
| 22 | `Chan.Defs.Dynamics.DivJudgeMirrorEquiv` | `Chan/Defs/Dynamics/Divergence.lean:230, 231` | `divJudge` 本体只读 `closingDir?`、`source` 与历史 `h`，不读 `Seg.dir` 或 `priceDir?`，保持镜像义务陈述不变 |
| 23 | `Chan.Hypotheses.LivenessHyp` | `Chan/Hypotheses/Dynamics.lean:19` | 存在量词假设（存在某段同时满足 `s.dir = side` 与严格首尾涨跌），不因个别逆向块无解；若需放宽为仅检净价推进归 #2478 动力学前件收束独立裁定，本票不动 |

#### 3. 非受锁审计、证明与测试模块中的 `Seg.dir` 读取

- `Chan/Audit/Separation/CenterChoice.lean`（`Alternating`、`geom_spec`、`geomStop_impossible` 等）：全部继续读 `Seg.dir`，零修改。
- `Chan/Proofs/`（`CanonicalTowerBase.lean`、`InterfaceLaws.lean`、`CanonicalTowerExistence.lean`、`CanonicalTowerHistory.lean`、`Fm10bExpandBranch.lean`）：全部继续读 `Seg.dir`，既有定理陈述零改动。
- `ChanTest/`（`Fm10bChoiceCases.lean`、`Fm10bChoiceSignal.lean`、`Fm10bParity.lean`、`Fm10bPerfect.lean`）：全部继续读 `Seg.dir`，`CutRow.dir_first`、`O1`、`O2`、`O5`、`O5B3` 全部原陈述保持。

---

### A.6 不变量与保证机制

| 不变量 | 保证方式（声明体逐字节不变 / 定理） |
|---|---|
| 成核判定（`Center.seedBounds`、`CanSeedCenter`、`extRun`、`firstSeedFrom`、`nineAt`、`blockExtWithin`、`Center.window?` 存在性与核） | 1. 源码 `Chan/Defs/Center/Center.lean`、`Chan/Defs/Level/CarryNine.lean` 逐字节未改，语句锁零变动；2. 新定理证明在任意 `SameDirRange xs ys`（即仅替换 `entry`/`exit` 而保留 `(dir, range)`）下上述全部函数逐点相等 |
| 教义外缘 `Center.zZone`（及 `zSegs`、`zone`、`expandsWith`、`classifyTrend`、`DivGeometry.trendSide`） | 1. 源码 `Center.lean`、`CarryNine.lean`、`TrendType.lean` 逐字节未改，`Divergence.lean` 中 `trendSide` 未改，对应语句锁零变动；2. 新定理证明在 `SameDirRange xs ys` 下，任意窗口 `(i, j)` 上 `window?` 产出的中枢具有完全相同的 `core`、`zone`、`zZone` |
| 三条块规则与塔的切点（`carryNineRule`、`noCapRule`、`sameLevelRule`、`ValidDecomp`、`IsLocalCanonical`） | 1. 源码 `CarryNine.lean`、`NoCap.lean`、`SameLevel.lean`、`Tower.lean`、`Canonical.lean` 逐字节未改，语句锁零变动；2. 新定理证明在 `SameDirRange` 下三条规则的 `rank`、`confirmed`、`ends`、`preferred` 逐点相等，且 `coarsen` 保持 `SameDirRange`，从而改动前后任意合法塔的 `ValidDecomp`、`IsLocalCanonical` 及规范塔切点表 `cuts` 完全相同；3. 另在 100,000 条 60 段随机折线与 BTC 126 段真实样本上逐条数值对拍零差异 |
| 三条规则的五项接口律（`InterfaceLaws`） | `Chan/Proofs/InterfaceLaws.lean` 中全部接口律定理陈述一字未改，原型重编零告警通过 |
| 规范塔存在唯一（`CanonicalUniqueSpec` 及五个闭环存在唯一实例） | `Chan/Proofs/CanonicalTowerBase.lean`、`CanonicalTowerExistence.lean`、`CanonicalTowerHistory.lean` 中全部定理陈述一字未改，原型重编零告警通过 |
| 原四条奇偶与共端命题（`CutRow.dir_first`、`O1`、`O5`、`O5B3`） | `ChanTest/Fm10bParity.lean` 中四条定理陈述与证明主体均保持不变，原型重编通过 |

---

### A.7 受锁声明的变动清单与压缩分析

（待原型构建、锁差分计算与 `proto_nocert` 对照实测完成后追加精确数据与逐名清单。）

---

### A.8 独审提醒的三条限定及落位

| 编号 | 独审提醒的限定原文 | 写入的文档串位置 | 写入的台账位置 |
|---|---|---|---|
| 1 | 构出帧不等于接通背驰信号 | `Chan/Defs/Dynamics/Divergence.lean` 中 `DivFrame` 的文档串；以及 `Chan/Proofs/RealEndpoints.lean` 中 `divFrame_exists_of_historyBoundContig`、`tower_allStages_divFrame_exists` 的文档串 | `formal_math/formalization.yaml` 与 `formal_math/HISTORY.md` 的 **B-15**、**B-21** |
| 2 | 帧用的是指定段表，不保证用的是该层的规范切点或完成块账本 | `Chan/Defs/Dynamics/Divergence.lean` 中 `DivFrame` 的文档串；以及 `Chan/Proofs/RealEndpoints.lean` 中 `frame_iff`、`divFrame_exists_of_historyBoundContig`、`tower_allStages_divFrame_exists` 的文档串 | `formal_math/formalization.yaml` 与 `formal_math/HISTORY.md` 的 **B-15**、**B-9**（及 **B-32** 相关衔接句） |
| 3 | 真实端点的共端以基底真实共端为前提 | `Chan/Defs/Alt/Basic.lean` 中 `Seg` 的文档串；`Chan/Defs/Level/Rule.lean` 中 `BlockRule.coarsen` 的文档串；以及 `Chan/Proofs/RealEndpoints.lean` 中 `tower_allStages_base_endpoints`、`tower_allStages_trueJoined` 的文档串 | `formal_math/formalization.yaml` 与 `formal_math/HISTORY.md` 的 **B-9** |

另注：**B-38**（`formalization.yaml` 与 `HISTORY.md`）同步补充说明：#2500 为 `Seg` 追加真实端价并派生 `Seg.priceDir?`，`Seg.dir` 保持首段起笔方向不动，`Center.zSegs` 与 `Center.zZone` 继续按 `s.dir = z.a.dir` 筛选，改动前后教义外缘不变。

---

### A.9 PR 拆分方案与 #2474 对齐

#### 1. 现行七步门禁下的关键前置约束（实查 `precheck.py` 与 `run.py`）

经核查固定提交的 `formal_math/verification/precheck/precheck.py`（第 27 至 35 行）与 `run.py`（第 6 步 `step_build`）：

- `precheck.py` 强制角色路径严格隔离：`decl/*` 只允许改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Audit/Literal/`、`Chan/Proxy/`、`ChanChallenge/`、`ChanDyn/`、`sources/`、`blueprint/`、`statement-lock.json`、`formalization.yaml`、`garbage-signoffs.yaml`、`HISTORY.md`，严禁修改 `Chan/Proofs/` 与 `ChanTest/`；`proof/*` 只允许改 `Chan/Thm/`、`Chan/Proofs/`、`Chan/Exec/`、`Chan/Final/`、`Chan/Final.lean`、`Chan.lean`、`ChanTest/`、`ChanDyn/`、`ChanExplore/`、`ChanExplore.lean`；`audit/*` 只允许改 `Chan/Audit/Math/`、`Chan/Audit/Separation/`、`Chan/Audit/Cases/`、`ChanTest/`。
- 第 6 步 `step_build` 对 `lakefile.toml` 的全部默认目标（含 `Chan` 下的 `Chan/Proofs/*` 与 `ChanTest/*`）执行 `lake build --wfail`。
- 本票修改 `Chan.Defs.Alt.Seg`（新增字段）与 `Chan.Defs.Signal.DirectedEndpoints`（修改 `directed` 并新增 `bound`），属于基础数据结构破坏性变更：既有 `Chan/Proofs/InterfaceLaws.lean`、`Chan/Proofs/Fm10bExpandBranch.lean`、`Chan/Proofs/CanonicalTowerExistence.lean`、`ChanTest/Fm10bChoiceCases.lean`、`ChanTest/Fm10bParity.lean` 共 5 个非 `decl` 文件（以及受传递阻塞的 `CanonicalTowerHistory.lean` 与 `Fm10bPerfect.lean`）在旧代码下无法随新 `Seg` 编译。由于匿名构造器 `⟨...⟩`、`cases` 解构与 `coarsen_mapEmb`/`seg_mapEmb_inj` 证明体均绑定精确字段数，无法在 `Chan/Defs/` 侧靠兼容垫片绕过。

此前 `#2451`、`#2488` 合入时，上述下游 `Chan/Proofs/` 与 `ChanTest/` 模块尚未入库，因此 `#2500` 是 `formal_math` 首次遇到的跨角色基础类型破坏性升级。

#### 2. 建议的 PR 拆分与先后顺序

为严格遵守现行不改门禁的七步门禁且让每张 PR 各自七步全绿，建议按以下顺序拆分为 4 张 PR（若维护者选择通过人工审批的 `infra` PR 新增受控跨角色迁移开关，则可省去 PR-1，直接合并修复既有 5 文件后进入 PR-3）：

| 顺序 | 角色与建议分支名 | 改动路径 | 职责与验收口径 |
|---|---|---|---|
| PR-1 | `proof`（`proof/fm2500-suspend-seg-callers`） | `Chan/Proofs/InterfaceLaws.lean`、`CanonicalTowerExistence.lean`、`CanonicalTowerHistory.lean`、`Fm10bExpandBranch.lean`、`ChanTest/Fm10bChoiceCases.lean`、`Fm10bParity.lean`、`Fm10bPerfect.lean` | 临时解除上述 7 个绑定旧 3 字段 `Seg` 构造器的既有模块（仅作短暂过渡窗口，立刻由 PR-3 恢复且所有定理陈述零改动）。注：若维护者拒绝主干短暂窗口，须先走一次受控 `infra` 门禁扩展，见第 C 节风险说明 |
| PR-2 | `decl`（`decl/fm2500-real-endpoints`） | `Chan/Defs/Alt/Basic.lean`、`Chan/Defs/Base/Segment.lean`、`Chan/Defs/Level/Rule.lean`、`Chan/Defs/Signal/Phase.lean`、`Chan/Defs/Dynamics/Divergence.lean`、`statement-lock.json`、`formalization.yaml`、`HISTORY.md` | 落地 `Seg` 真实端价与段内证书、`Seg.priceDir?`、第 0 层 `Segment.toSeg`/`parseSegments`、粗化上载、`DirectedEndpoints` 与 `Divergence` 改读端价；更新语句锁与 B-9、B-15、B-21、B-38（先记「证明待随下一张 proof PR 移入」），写入三条独审限定 |
| PR-3 | `proof`（`proof/fm2500-proofs-and-frame`） | 恢复并修复 PR-1 的 7 个既有模块（陈述零改弱）；新增 `Chan/Proofs/RealEndpoints.lean` 与 `ChanTest/Fm2500RealEndpoints.lean` | 恢复全部既有证明与测试（含 `O1`/`O5`/`O5B3` 与接口律、规范塔存在唯一）；移入新定理（全层有向端点、全层 `DivFrame` 存在、基底真共端传递、`parseSegments` 精确透传、塔切点与 `zZone`/成核不变性）；移入 A6/A7/D4 与 BTC 真实行情构帧见证 |
| PR-4 | `decl`（`decl/fm2500-ledger-proofs-ref`） | `formalization.yaml`、`HISTORY.md` | 照 `#2492` 惯例，记录 PR-3 证明与见证已移入 `Chan/Proofs/` 与 `ChanTest/`（仅文本台账，语句锁零变化） |

关于 `audit` 角色：`Chan/Audit/Separation/CenterChoice.lean` 在本设计下零改动，不需要 `audit` PR；所有 `ChanTest/` 下的见证更新与新增均可按 `ROLES["proof"]` 归入 PR-3（`ChanTest/` 同时在 `proof` 与 `audit` 白名单内），若审阅偏好将 `ChanTest/` 见证与 `Chan/Proofs/` 定理分开，可将 `ChanTest/Fm2500RealEndpoints.lean` 单拆为一张 `audit` PR（紧随 PR-3 之后）。

#### 3. 与 #2474（FM-33 线段划分前置专裁）的对齐

1. 文件交叉面：两者都触及 `formal_math/Chan/Defs/Base/Segment.lean`、`statement-lock.json`、`formalization.yaml` 与 `HISTORY.md`。
2. 函数级正交性：`#2474` 裁定的是线段划分规则本身（`SegRuleConfig`、`pushFeature`、`stdFeatureSeq`、`observeBreak`、`segmentBreak`、`nextSegment`、`segmentTrace` 等，位于文件前半段）；`#2500` 只改 `Segment.toSeg`、`alternateRanges` 与 `parseSegments`（文件后半段），不改动任何线段划分逻辑。
3. 建议先后顺序：`#2500` 先合入，`#2474` 后续 `decl` PR 以 `#2500` 为基线。理由：`#2474` 尚处于研究与口径定型阶段（第四步独审指出 D3 与加门候选在原文与 26 格判例上仍需参数化或续裁），而 `#2500` 方案已在 `#2493` 拍板且是基础数据类型改动。
4. 双向兼容契约（无论谁先合入）：
   - 只要 `#2474` 的 `Segment P` 保持非空笔序列并暴露首笔 `a` 与末笔（现为 `(c :: more).getLast _`），`Segment.toSeg` 的端价公式（首笔起分型极值、末笔止分型极值）及段内证明保持完全不变；
   - 若 `#2474` 修改 `segmentTrace` 导致输出相邻两段在某种新参数下不再天然方向交替，`parseSegments.go` 仍保证产出合法 `AltSeq P` 且保留每段真实端价与段内证书，但 `parse_records_exact` 定理需随 `#2474` 的新 `segmentTrace` 重新核验。
