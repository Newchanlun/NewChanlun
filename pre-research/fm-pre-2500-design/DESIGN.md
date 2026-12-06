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

| 不变量 | 保证方式（声明体逐字节不变 / 定理 / 数值核验） |
|---|---|
| 成核判定（`Center.seedBounds`、`CanSeedCenter`、`extRun`、`firstSeedFrom`、`nineAt`、`blockExtWithin`、`Center.window?` 存在性与核） | 1. 源码 `Chan/Defs/Center/Center.lean`、`Chan/Defs/Level/CarryNine.lean` 逐字节未改，语句锁仅在 `Center.Center` 出现编译器自动生成的 `dualSeg.eq_1`；2. `Chan.Proofs.RealEndpoints.canSeedCenter_eq_of_sameDirRange` 与 `window?_zZone_eq_of_sameDirRange` 证明在任意 `SameDirRange xs ys` 下逐点相等；3. 100,000 条 60 段随机折线与 BTC 126 段样本上 0 差异 |
| 教义外缘 `Center.zZone`（及 `zSegs`、`zone`、`expandsWith`、`classifyTrend`、`DivGeometry.trendSide`） | 1. 源码 `Center.lean`、`CarryNine.lean`、`TrendType.lean` 逐字节未改，`Divergence.lean` 中 `trendSide` 未改，对应语句锁零变动；2. `window?_zZone_eq_of_sameDirRange` 证明在 `SameDirRange xs ys` 下，任意窗口 `(i, j)` 上 `window?` 产出的中枢具有完全相同的 `core`、`zone`、`zZone`；3. 随机 100,000 条与 BTC 样本逐窗口核验 0 差异 |
| 三条块规则与塔的切点（`carryNineRule`、`noCapRule`、`sameLevelRule`、`ValidDecomp`、`IsLocalCanonical`） | 1. 源码 `CarryNine.lean`、`NoCap.lean`、`SameLevel.lean`、`Tower.lean`、`Canonical.lean` 逐字节未改，语句锁零变动；2. `carryNineRule_dirRangeRule`、`noCapRule_dirRangeRule`、`sameLevelRule_dirRangeRule`、`coarsen_sameDirRange`、`tower_valid_canonical_eq_of_sameDirRange` 与 `localCanonical_cuts_eq_of_sameDirRange` 证明在 `SameDirRange` 下三条规则的 `rank`、`confirmed`、任意合法塔的 `ValidDecomp`/`IsLocalCanonical` 以及规范塔切点表 `cuts` 逐项完全相同；3. 随机 100,000 条（三条规则）与 BTC 样本全量数值对拍 0 差异 |
| 三条规则的五项接口律（`InterfaceLaws`） | `Chan/Proofs/InterfaceLaws.lean` 中全部接口律定理陈述一字未改（仅修 4 个既有证明体适配 7 字段 `Seg`），原型重编零告警通过 |
| 规范塔存在唯一（`CanonicalUniqueSpec` 及五个闭环存在唯一实例） | `Chan/Proofs/CanonicalTowerBase.lean`、`CanonicalTowerExistence.lean`、`CanonicalTowerHistory.lean` 中全部定理陈述一字未改，原型重编零告警通过 |
| 原四条奇偶与共端命题（`CutRow.dir_first`、`O1`、`O5`、`O5B3`） | `ChanTest/Fm10bParity.lean` 中四条定理陈述与证明主体均原样保持（仅更新 `counterRow` 一处 `Seg` 字面量），原型重编零告警通过 |

---

### A.7 受锁声明的变动清单与压缩分析

本节全部锁差分均以固定主干 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 导出并编译的同版本可信审计器 `Auditor.EnvGates` 实算（`scripts/lock_dump.lean` 与 `scripts/lock_diff.py`），基线 33 个受锁模块合计 `3,424` 条声明（`logs/lock-baseline.log` 验证 `UNCHANGED=3424 CHANGED=0 REMOVED=0 ADDED=0`）。

#### 1. 三套小方案变体与双轨的锁规模对照

| 方案变体 | 涉及内容模块 | 涉及受锁模块 | 锁总计 | 不动旧锁 | 修改 | 删除 | 新增 | 变动三项合计 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 独审 `small/`（无段内证书，二值 `priceDir` 回退起笔） | 5 | 6 | 3,438 | 3,379 | 44 | 1 | 15 | 60 |
| 本稿对照组 `proto_nocert`（无段内证书，三值 `priceDir?`） | 5 | 6 | 3,438 | 3,378 | 45 | 1 | 15 | 61 |
| 本稿推荐 `proto`（含段内证书 `entryInside`/`exitInside`，三值 `priceDir?`） | 5 | 6 | 3,457 | 3,378 | 44 | 2 | 35 | 81 |
| 参照：#2493 双轨 `trial`（全局改净向） | 4 | 5 | 3,477 | 3,378 | 40 | 6 | 59 | 105 |

6 个受锁模块均为：`Chan.Defs.Alt.Basic`、`Chan.Defs.Base.Segment`、`Chan.Defs.Center.Center`（仅编译器自动生成的 `Chan.Defs.Alt.dualSeg.eq_1`）、`Chan.Defs.Dynamics.Divergence`、`Chan.Defs.Level.Rule`、`Chan.Defs.Signal.Phase`。

#### 2. 本稿推荐原型 `proto` 完整受锁变动名单（44 改、2 删、35 增）

原始完整输出见 `logs/lock-proto.log` 与 `logs/lock-proto.json`。按类别逐名列示如下：

- **修改（44 条）**：
  - 人工定义或核心投影（11 条）：
    1. `[Chan.Defs.Alt.Basic] Chan.Defs.Alt.Seg.mk`
    2. `[Chan.Defs.Alt.Basic] Chan.Defs.Alt.Seg.mapEmb`
    3. `[Chan.Defs.Alt.Basic] Chan.Defs.Alt.dualSeg`
    4. `[Chan.Defs.Base.Segment] Chan.Defs.Base.Segment.toSeg`
    5. `[Chan.Defs.Base.Segment] Chan.Defs.Base.parseSegments`
    6. `[Chan.Defs.Dynamics.Divergence] Chan.Defs.Dynamics.DivGeometry.consolWindowPair`
    7. `[Chan.Defs.Dynamics.Divergence] Chan.Defs.Dynamics.DivGeometry.leaveAt`
    8. `[Chan.Defs.Level.Rule] Chan.Defs.Level.BlockRule.coarsen`
    9. `[Chan.Defs.Signal.Phase] Chan.Defs.Signal.DirectedEndpoints.mk`
    10. `[Chan.Defs.Signal.Phase] Chan.Defs.Signal.DirectedEndpoints.directed`
    11. `[Chan.Defs.Alt.Basic] Chan.Defs.Alt.instDecidableEqSeg.decEq`
  - 编译器自动生成条目（33 条）：
    - `Chan.Defs.Alt.Basic`（18 条）：`Seg._sizeOf_1`、`Seg.casesOn`、`Seg.mk._flat_ctor`、`Seg.mk.inj`、`Seg.mk.injEq`、`Seg.mk.noConfusion`、`Seg.mk.sizeOf_spec`、`Seg.noConfusion`、`Seg.noConfusionType`、`Seg.rec`、`Seg.recOn`、`instDecidableEqSeg.decEq._proof_1`、`instDecidableEqSeg.decEq._proof_3`、`instDecidableEqSeg.decEq._proof_4`、`instDecidableEqSeg.decEq._proof_5`、`instDecidableEqSeg.decEq.match_1`（共 16 条，注：`Seg.mk`/`mapEmb`/`dualSeg`/`decEq` 已计入人工 11 条；16+4=20 条属 `Alt.Basic`）。
    - `Chan.Defs.Center.Center`（1 条）：`Chan.Defs.Alt.dualSeg.eq_1`。
    - `Chan.Defs.Base.Segment`（4 条）：`alternateRanges._f`、`alternateRanges._proof_6`、`alternateRanges._sunfold`、`alternateRanges._unsafe_rec`。
    - `Chan.Defs.Signal.Phase`（12 条）：`DirectedEndpoints._sizeOf_1`、`DirectedEndpoints.casesOn`、`DirectedEndpoints.match_1`、`DirectedEndpoints.mk._flat_ctor`、`DirectedEndpoints.mk.inj`、`DirectedEndpoints.mk.injEq`、`DirectedEndpoints.mk.noConfusion`、`DirectedEndpoints.mk.sizeOf_spec`、`DirectedEndpoints.noConfusion`、`DirectedEndpoints.noConfusionType`、`DirectedEndpoints.rec`、`DirectedEndpoints.recOn`。
    （核对：11 + 16 + 1 + 4 + 12 = 44。）

- **删除（2 条，均为编译器自动辅助条目）**：
  1. `Chan.Defs.Base.alternateRanges._proof_7`
  2. `Chan.Defs.Base.parseSegments.match_1`

- **新增（35 条）**：
  - 人工新增声明与辅助定理（10 条）：
    1. `[Chan.Defs.Alt.Basic] Chan.Defs.Alt.Seg.entry`
    2. `[Chan.Defs.Alt.Basic] Chan.Defs.Alt.Seg.exit`
    3. `[Chan.Defs.Alt.Basic] Chan.Defs.Alt.Seg.entryInside`
    4. `[Chan.Defs.Alt.Basic] Chan.Defs.Alt.Seg.exitInside`
    5. `[Chan.Defs.Alt.Basic] Chan.Defs.Alt.Seg.priceDir?`
    6. `[Chan.Defs.Base.Segment] Chan.Defs.Base.segment_ends_inside`
    7. `[Chan.Defs.Base.Segment] Chan.Defs.Base.alternateRanges_ends_inside`
    8. `[Chan.Defs.Base.Segment] Chan.Defs.Base.parseSegments.go`
    9. `[Chan.Defs.Level.Rule] Chan.Defs.Level.coarsen_ends_inside`
    10. `[Chan.Defs.Signal.Phase] Chan.Defs.Signal.DirectedEndpoints.bound`
  - 编译器自动生成条目（25 条）：
    - `Chan.Defs.Alt.Basic`（7 条）：`Seg.mapEmb._proof_1`、`Seg.mapEmb._proof_2`、`dualSeg._proof_1`、`dualSeg._proof_2`、`instDecidableEqSeg.decEq._proof_2`、`instDecidableEqSeg.decEq._proof_6`、`instDecidableEqSeg.decEq._proof_7`。
    - `Chan.Defs.Base.Segment`（13 条）：`Chan.Defs.Alt.Seg.mk.congr_simp`、`Segment.toSeg._proof_1`、`Segment.toSeg._proof_2`、`Segment.toSeg._proof_3`、`alternateRanges._proof_2`、`alternateRanges._proof_3`、`alternateRanges._proof_8`、`parseSegments._proof_1`、`parseSegments._proof_2`、`parseSegments.go._f`、`parseSegments.go._sunfold`、`parseSegments.go._unsafe_rec`、`parseSegments.go.match_1`。
    - `Chan.Defs.Level.Rule`（3 条）：`BlockRule.coarsen._proof_1`、`BlockRule.coarsen._proof_2`、`BlockRule.coarsen._proof_3`。
    - `Chan.Defs.Base.Segment` / `Chan.Defs.Level.Rule` 私有 simp 辅助（2 条）：`_private.Chan.Defs.Base.Segment.0.Chan.Defs.Base.segment_ends_inside._simp_1_1`、`_private.Chan.Defs.Level.Rule.0.Chan.Defs.Level.coarsen_ends_inside._simp_1_1`。
    （核对：10 + 7 + 13 + 3 + 2 = 35。）

#### 3. 与独审 `small/`（44 / 1 / 15）逐项差异核对

通过脚本直接比对 `logs/lock-proto.json`、`logs/lock-proto-nocert.json` 与独审 `small/` 的 `logs/lock-small.json`：

1. `proto_nocert` 与独审 `small/` 的差异极小：
   - 修改多 1 条：`Chan.Defs.Signal.DirectedEndpoints.match_1`（因为 `DirectedEndpoints.directed` 从二值 `Dir` 匹配改为三值 `Option Dir` 匹配）。
   - 删除完全一致（均为 `parseSegments.match_1`）。
   - 新增同为 15 条，仅 `Seg.priceDir?` 替代 `Seg.priceDir`（以及 `BlockRule.coarsen._proof_1` 编号与 `small/` 的 `_proof_3` 对应）。
2. `proto`（含段内证书）相对 `proto_nocert`（无段内证书）的差异：
   - 修改少 1 条、删除多 1 条：`Chan.Defs.Base.alternateRanges._proof_7` 从修改变为删除（总旧锁不动数均为 3,378，完全相同）。
   - 新增多 **20 条**：2 个字段投影（`Seg.entryInside`、`Seg.exitInside`）、3 条公开辅助定理（`segment_ends_inside`、`alternateRanges_ends_inside`、`coarsen_ends_inside`，因 Lean 4.36 `@[expose] public` 定义体不能调用私有定理而显式抽为公开定理，相较内联匿名证明已把新增数从 44 条压到 35 条）、以及 15 条编译器自动生成的 `_proof_*`/`congr_simp`/`_simp_1_1`。

#### 4. 把证书挪成独立定理能否压小锁与为什么不选

- **实测可压缩量**：把 `entryInside`/`exitInside` 从 `Seg` 挪出并改在独立定理中证，确实能把语句锁新增从 35 条压回 15 条（总变动从 81 条压回 61 条，`logs/lock-proto-nocert.log` 已实证）。
- **代价与否决理由**（与独审 `AUDIT.md` R9 第 154 行指出的缺陷一致）：
  1. **破坏既有签名**：`ChanTest/Fm10bChoiceCases.lean:68` 的 `def endpoints (s : Seg Nat) : Endpoints s` 接受任意 `s : Seg Nat`，若 `Seg` 不携带 `entryInside`/`exitInside`，在 `DirectedEndpoints.bound` 强制 `entry = s.entry ∧ exit = s.exit` 后，无法为任意 `s` 证明 `s.entry` 落在 `s.range` 内，只能破坏 `endpoints` 的既有函数签名（或放松 `bound` 导致强绑定退化）。
  2. **允许非法状态进入类型**：无证书时调用者可以构造 `entry > range.hi` 的非法 `Seg`，与同仓 `Bar.ordered`、`Span.ordered`、`AltSeq.alternating` 将局部结构不变式收进结构体的设计风格背离。
  3. **全层定理被迫依赖历史 `h`**：带证书时，`tower_allStages_directedEndpoints` 对任意合法塔无条件成立，无需绕道 `HistoryBoundContig h` 再由历史闭跨度极值反推端价在段内。
- **结论**：多出的 20 条新增锁中 15 条是编译器自动生成的证明编号，人工可见新增仅多 2 个字段与 3 条段内引理，却换来全仓 59 个既有模块零定理改动、零签名改动与类型级防越界保证，综合更优。若审阅方坚持优先最小锁增量，可直接切换至 `proto_nocert` 路线，但须在 PR-3 同步变更 `ChanTest.Fm10bChoiceCases.endpoints` 签名并删去无历史版 `tower_allStages_directedEndpoints`。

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


---

## B. 原型验证与交付物

工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2500-design/`。基线目录 `baseline/` 已由 `shasum -a 256 -c baseline.sha256` 逐字节复核通过（63/63 文件零漂移）。全部代码经静态卫生扫描：在全部 12 份修改与新增 `.lean` 文件中去注后 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern` 均零命中。

### B.1 相对主干的完整补丁与改动文件统计

完整统一补丁文件位于 `proto.patch.txt`（156 KiB，为配合镜像脚本后缀白名单以 `.patch.txt` 命名；未把机生成的 `statement-lock.json` 混入源码补丁，新锁数据另存为 `logs/lock-proto.json`）。逐文件行统计（同步记录于 `logs/diffstat.txt`）：

| 状态 | 文件路径 | 新增行 | 删除行 | 说明 |
|---|---|---:|---:|---|
| MOD | `Chan/Defs/Alt/Basic.lean` | +25 | -4 | `Seg` 追加 `entry`/`exit`/`entryInside`/`exitInside`；新增 `Seg.priceDir?`；更新 `dualSeg` 与 `Seg.mapEmb`；补限定 3 文档串 |
| MOD | `Chan/Defs/Base/Segment.lean` | +67 | -5 | 新增 `segment_ends_inside`、`alternateRanges_ends_inside`；更新 `Segment.toSeg`、`alternateRanges` 与 `parseSegments`（保端价 `parseSegments.go`） |
| MOD | `Chan/Defs/Level/Rule.lean` | +38 | -1 | 新增 `coarsen_ends_inside`；更新 `BlockRule.coarsen` 继承首段 `entry` 与末段 `exit`；补限定 3 文档串 |
| MOD | `Chan/Defs/Signal/Phase.lean` | +7 | -2 | `DirectedEndpoints` 新增 `bound` 并改 `directed` 读 `s.priceDir?` |
| MOD | `Chan/Defs/Dynamics/Divergence.lean` | +4 | -3 | `DivGeometry.leaveAt` 与 `DivGeometry.consolWindowPair` 改读 `priceDir?`；`DivFrame` 补限定 1、2 文档串 |
| MOD | `Chan/Proofs/InterfaceLaws.lean` | +25 | -9 | 修复 4 个既有证明体适配 7 字段 `Seg`，定理陈述零改动 |
| MOD | `Chan/Proofs/Fm10bExpandBranch.lean` | +4 | -1 | 更新 `mkSegI` 构造器补端价与段内证书，定理陈述零改动 |
| MOD | `Chan/Proofs/CanonicalTowerExistence.lean` | +4 | -1 | 更新 `prices` 折线构造器补真实端价与段内证书，定理陈述零改动 |
| MOD | `ChanTest/Fm10bChoiceCases.lean` | +14 | -9 | 更新 `seg` 与 `endpoints` 实现体适配新字段，签名与定理陈述零改动 |
| MOD | `ChanTest/Fm10bParity.lean` | +1 | -1 | 更新 `counterRow.upper` 块 `#0` 端价 `(0, 2)`，`dir_first`/`O1`/`O5`/`O5B3` 原样不动 |
| NEW | `Chan/Proofs/RealEndpoints.lean` | +1981 | -0 | 5 组全称定理（`parse_records_exact`、`priceDir?` 对称性、全层真实端点与有向端点、全层 `DivFrame` 存在、塔与 `zZone`/成核不变量） |
| NEW | `ChanTest/Fm2500RealEndpoints.lean` | +809 | -0 | 内核构帧见证：`D4`、平端见证、`A6`、`A7` 与 BTC 1m 126 段真实行情 |
| 合计 | 12 个文件（5 改定义 + 5 改既有下游 + 2 新增） | +2979 | -36 | 全部受影响既有模块声明与签名零改动 |

### B.2 全部内容模块编译日志与既有失败修复清单

1. **基线全量编过**：`logs/baseline-build.log`（`SUMMARY mode=baseline ok=59 failed=0 blocked=0`，Lean 4.36.0 + `-D warningAsError=true`）。
2. **仅改 5 份定义文件后的冷编结果**：`logs/proto-cold-build.log`（`SUMMARY mode=proto ok=52 failed=3 blocked=4`）：
   - 直接编译失败（3 个模块）：
     - `Chan.Proofs.InterfaceLaws`：`coarsen_mapEmb`、`seg_mapEmb_inj`、`coarsen_dual`、`dualSeg_inj`（4 个证明体因 `Seg` 字段从 3 增至 7 失效，定理陈述均未变）。
     - `Chan.Proofs.Fm10bExpandBranch`：辅助构造器 `mkSegI`（3 字段构造器 `⟨...⟩` 报错，导致下游 9 处 `decide` 卡住）。
     - `ChanTest.Fm10bChoiceCases`：辅助构造器 `seg` 与 `endpoints`（3 字段 `Seg.mk` 与 5 字段 `DirectedEndpoints.mk` 报错，导致同文件 `badEntryD`/`inertD`/`baseD`/`insideD` 等级联卡住）。
   - 受前置模块阻塞（4 个模块）：
     - `Chan.Proofs.CanonicalTowerExistence`（解除阻塞后仅 `prices` 1 处 3 字段 `Seg` 构造器需补端价）。
     - `Chan.Proofs.CanonicalTowerHistory`（解除阻塞后**零修改直接编过**）。
     - `ChanTest.Fm10bParity`（解除阻塞后仅 `counterRow` 1 处 3 字段 `Seg` 字面量需补端价 `(0, 2)`，其余 `CutRow.dir_first`、`O1`、`O5`、`O5B3` **零修改直接编过**）。
     - `ChanTest.Fm10bPerfect`（解除阻塞后**零修改直接编过**）。
3. **修复后全量清仓重编（`--force`，含 2 个新增模块）**：`logs/proto-final-build.log`（`SUMMARY mode=proto ok=61 failed=0 blocked=0`，全部 61 个模块在 `-D warningAsError=true` 下零告警通过）。
4. **既有定理与函数签名变化统计**：全部 59 个既有内容模块中，**定理陈述修改 0 条，公开函数签名修改 0 条，既有定理无一削弱**。

### B.3 语句锁差分结果

使用固定提交的 `Auditor.EnvGates` 对清仓重编后的 `proto` 实算：

- 完整声明级差分日志：`logs/lock-proto.log`
- 机读差分 JSON：`logs/lock-proto.json`
- 核心摘要：`locked_mods=33 expect=3424 actual=3457 UNCHANGED=3378 CHANGED=44 REMOVED=2 ADDED=35`
- 涉及受锁模块（6 个）：`Chan.Defs.Alt.Basic`、`Chan.Defs.Base.Segment`、`Chan.Defs.Center.Center`、`Chan.Defs.Dynamics.Divergence`、`Chan.Defs.Level.Rule`、`Chan.Defs.Signal.Phase`。
- 逐声明完整名单及与独审 `small/`（44/1/15）、对照 `proto_nocert`（45/1/15）的对比已列于第 A.7 节。

### B.4 新补定理的完整原样声明

以下全部声明均逐字抄录自已编译通过的 `proto/` 源码文件。

#### 1. 受锁定义模块新增的 3 条段内辅助定理

```lean
-- Chan/Defs/Base/Segment.lean
theorem segment_ends_inside (s : Segment P) :
    let tail := s.b :: s.c :: s.more
    let hull := hullInterval s.a.range (tail.map Pen.range)
    let ex := ((s.c :: s.more).getLast (List.cons_ne_nil s.c s.more)).stop.pivot.extreme
    (hull.lo ≤ s.a.start.pivot.extreme ∧ s.a.start.pivot.extreme ≤ hull.hi) ∧
    (hull.lo ≤ ex ∧ ex ≤ hull.hi) := by

theorem alternateRanges_ends_inside (d : Dir) (r : Bar P) :
    (r.lo ≤ (if d = .up then r.lo else r.hi) ∧ (if d = .up then r.lo else r.hi) ≤ r.hi) ∧
    (r.lo ≤ (if d = .up then r.hi else r.lo) ∧ (if d = .up then r.hi else r.lo) ≤ r.hi) := by

-- Chan/Defs/Level/Rule.lean
theorem coarsen_ends_inside (a : Seg P) (tail : List (Seg P)) :
    let hull := hullInterval a.range (tail.map Seg.range)
    let z := (a :: tail).getLast (List.cons_ne_nil a tail)
    (hull.lo ≤ a.entry ∧ a.entry ≤ hull.hi) ∧ (hull.lo ≤ z.exit ∧ z.exit ≤ hull.hi) := by
```

#### 2. `Chan/Proofs/RealEndpoints.lean` 全部新增公开定理（共 21 条定理 + `segDirectedEndpoints`）

```lean
theorem parse_records_exact (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) :
    (parseSegments cfg pens start).items = (segmentTrace cfg pens start).map Segment.toSeg := by

theorem priceDir?_eq_none_iff (s : Seg P) : s.priceDir? = none ↔ s.entry = s.exit := by

theorem priceDir?_mapEmb (f : OrderEmb P Q) (s : Seg P) :
    (s.mapEmb f).priceDir? = s.priceDir? := by

theorem priceDir?_dualSeg (s : Seg P) :
    (dualSeg s).priceDir? = s.priceDir?.map Dir.flip := by

def segDirectedEndpoints (s : Seg P) : DirectedEndpoints s

theorem coarsen_first_endpoints {xs : List (Seg P)} {i j : Nat} {u : Seg P}
    (hc : BlockRule.coarsen xs i j .firstSegment = some u) :
    ∃ (hi : i < xs.length) (hj1 : j - 1 < xs.length),
      i < j ∧ j ≤ xs.length ∧
      u.entry = (xs[i]'hi).entry ∧
      u.exit = (xs[j - 1]'hj1).exit ∧
      u.dir = CoarseDirPolicy.firstSegment.dirOf (xs[i]'hi) := by

theorem stage_ascend_aligned {base : AltSeq P} {st up : Stage P} {marks localCuts : List Nat}
    (hal : StageEndpointsAligned base st)
    (hasc : st.ascend .firstSegment marks = some (localCuts, up)) :
    StageEndpointsAligned base up := by

theorem tower_allStages_base_endpoints {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) {levels : List (Stage P × List Nat)} {top : Stage P}
    (hs : t.stages? = some (levels, top)) :
    ∀ st ∈ levels.map Prod.fst ++ [top], StageEndpointsAligned base st := by

theorem tower_allStages_directedEndpoints {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) {levels : List (Stage P × List Nat)} {top : Stage P}
    (hs : t.stages? = some (levels, top)) :
    ∀ st ∈ levels.map Prod.fst ++ [top],
      ∃ hlen : st.raw.length = st.items.length + 1,
        ∀ (k : Nat) (hk : k < st.items.length),
          let s := st.items[k]'hk
          let r0 := st.raw[k]'(by omega)
          let r1 := st.raw[k + 1]'(by omega)
          ∃ (h0 : r0 < base.items.length) (h1 : r1 - 1 < base.items.length)
            (p : DirectedEndpoints s),
            p.entry = (base.items[r0]'h0).entry ∧
            p.exit = (base.items[r1 - 1]'h1).exit := by

theorem tower_allStages_trueJoined {r : BlockRule.{u}} {base : AltSeq P}
    (htj : TrueJoined base.items)
    (t : LevelTower r .firstSegment base) {levels : List (Stage P × List Nat)} {top : Stage P}
    (hs : t.stages? = some (levels, top)) :
    ∀ st ∈ levels.map Prod.fst ++ [top], TrueJoined st.items := by

theorem frame_iff (r : BlockRule.{0}) (d : Nat) (h : List ℚ) (xs : List (Seg ℚ)) :
    (∃ f : DivFrame r d h, f.stage.steps = xs) ↔
    xs.Pairwise (fun a b => a.source.last ≤ b.source.first) ∧
    (∀ i : Fin xs.length, let s := xs[i.val]
      ∃ p : DirectedEndpoints s, s.source.last < h.length ∧
        bounds? h s.source = some (s.range.lo, s.range.hi) ∧
        h[s.source.first]? = some p.entry ∧ h[s.source.last]? = some p.exit) := by

theorem bounds_eq_some_iff {h : List ℚ} {w : Span} {lo hi : ℚ} (hl : w.last < h.length) :
    bounds? h w = some (lo, hi) ↔
      (lo ∈ samples h w ∧ ∀ x ∈ samples h w, lo ≤ x) ∧
      (hi ∈ samples h w ∧ ∀ x ∈ samples h w, x ≤ hi) := by

theorem coarsen_preserves_historyBound {h : List ℚ} {xs : List (Seg ℚ)} {i j : Nat} {u : Seg ℚ}
    (hb : HistoryBoundContig h xs)
    (hc : BlockRule.coarsen xs i j .firstSegment = some u) :
    ∃ (hi : i < xs.length) (hj1 : j - 1 < xs.length),
      u.source.first = (xs[i]'hi).source.first ∧
      u.source.last = (xs[j - 1]'hj1).source.last ∧
      u.source.last < h.length ∧
      bounds? h u.source = some (u.range.lo, u.range.hi) ∧
      h[u.source.first]? = some u.entry ∧
      h[u.source.last]? = some u.exit := by

theorem stage_ascend_historyBoundContig {h : List ℚ} {st up : Stage ℚ} {marks localCuts : List Nat}
    (hb : HistoryBoundContig h st.items)
    (hasc : st.ascend .firstSegment marks = some (localCuts, up)) :
    HistoryBoundContig h up.items := by

theorem divFrame_exists_of_historyBoundContig (r : BlockRule.{0}) (d : Nat)
    {h : List ℚ} {xs : List (Seg ℚ)} (hb : HistoryBoundContig h xs) :
    ∃ f : DivFrame r d h, f.stage.steps = xs := by

theorem tower_allStages_divFrame_exists {r : BlockRule.{0}} {h : List ℚ} {base : AltSeq ℚ}
    (hb : HistoryBoundContig h base.items)
    (t : LevelTower r .firstSegment base) {levels : List (Stage ℚ × List Nat)} {top : Stage ℚ}
    (hs : t.stages? = some (levels, top)) :
    (∀ d, ∀ st marks, levels[d]? = some (st, marks) →
      ∃ f : DivFrame r d h, f.stage.steps = st.items) ∧
    (∃ f : DivFrame r levels.length h, f.stage.steps = top.items) := by

theorem canSeedCenter_eq_of_sameDirRange {xs ys : List (Seg P)} (h : SameDirRange xs ys) (i : Nat) :
    Center.CanSeedCenter xs i = Center.CanSeedCenter ys i := by

theorem window?_zZone_eq_of_sameDirRange {xs ys : List (Seg P)} (h : SameDirRange xs ys) (i j : Nat) :
    ((Center.window? xs i j).isSome = (Center.window? ys i j).isSome) ∧
    ∀ z1 z2, Center.window? xs i j = some z1 → Center.window? ys i j = some z2 →
      SameCenterDR z1 z2 ∧ z1.core = z2.core ∧ z1.zone = z2.zone ∧ z1.zZone = z2.zZone := by

theorem coarsen_sameDirRange {xs ys : List (Seg P)} (h : SameDirRange xs ys) (i j : Nat) :
    Option.Rel (fun a b => a.dir = b.dir ∧ a.range = b.range)
      (BlockRule.coarsen xs i j .firstSegment)
      (BlockRule.coarsen ys i j .firstSegment) := by

theorem carryNineRule_dirRangeRule (p : CarryNineParams) : DirRangeRule (carryNineRule.{u} p) := by

theorem noCapRule_dirRangeRule : DirRangeRule noCapRule := by

theorem sameLevelRule_dirRangeRule (atDepth : Nat) (sub : BlockRule.{u})
    (hsub : atDepth = 0 ∨ DirRangeRule sub) :
    DirRangeRule (sameLevelRule.{u} atDepth sub) := by

theorem tower_valid_canonical_eq_of_sameDirRange {r : BlockRule.{u}} (hr : DirRangeRule r)
    {b1 b2 : AltSeq P} (hb : SameDirRange b1.items b2.items)
    (t1 : LevelTower r .firstSegment b1) (t2 : LevelTower r .firstSegment b2)
    (hcuts : t1.cuts = t2.cuts) :
    ValidDecomp t1 = ValidDecomp t2 ∧ IsLocalCanonical t1 = IsLocalCanonical t2 := by

theorem localCanonical_cuts_eq_of_sameDirRange {r : BlockRule.{u}} (hr : DirRangeRule r)
    {b1 b2 : AltSeq P} (hb : SameDirRange b1.items b2.items)
    (a1 : LocalCanonicalDecomp r .firstSegment b1)
    (a2 : LocalCanonicalDecomp r .firstSegment b2) :
    a1.val.cuts = a2.val.cuts := by
```

#### 3. `ChanTest/Fm2500RealEndpoints.lean` 全部新增内核见证定理（共 7 条）

```lean
theorem pricesQ_historyBoundContig (ps : List Nat) :
    HistoryBoundContig (ps.map (fun n : Nat => (n : ℚ))) (pricesQ ps) := by

theorem wit_D4_realEndpoints_divFrame :
    ValidDecomp towerD4 = true ∧
    IsLocalCanonical towerD4 = true ∧
    (level1Of towerD4).map (fun s => (s.dir, s.priceDir?, s.entry, s.exit)) =
      [(.up, some .down, 1, 0)] ∧
    ∃ (levels : List (Stage ℚ × List Nat)) (top : Stage ℚ),
      towerD4Q.stages? = some (levels, top) ∧
      levels.length = 1 ∧
      (∀ d st marks, levels[d]? = some (st, marks) →
        ∃ f : DivFrame rC9 d hD4, f.stage.steps = st.items) ∧
      (∃ f : DivFrame rC9 1 hD4, f.stage.steps = top.items) := by

theorem wit_flat_realEndpoints_divFrame :
    ValidDecomp towerFlat = true ∧
    IsLocalCanonical towerFlat = true ∧
    (level1Of towerFlat).map (fun s => (s.dir, s.priceDir?, s.entry, s.exit)) =
      [(.up, none, 4, 4)] ∧
    ∃ (levels : List (Stage ℚ × List Nat)) (top : Stage ℚ),
      towerFlatQ.stages? = some (levels, top) ∧
      levels.length = 1 ∧
      (∀ d st marks, levels[d]? = some (st, marks) →
        ∃ f : DivFrame rC9 d hFlat, f.stage.steps = st.items) ∧
      (∃ f : DivFrame rC9 1 hFlat, f.stage.steps = top.items ∧
        ∀ (z : Center ℚ) (side : Dir), DivGeometry.leaveAt f.stage z side 0 = false) := by

theorem wit_A6_realEndpoints_divFrame :
    ValidDecomp towerA6Nat = true ∧
    IsLocalCanonical towerA6Nat = true ∧
    (level1Of towerA6Nat).any (fun s => s.priceDir? == some s.dir.flip) = true ∧
    ∃ (levels : List (Stage ℚ × List Nat)) (top : Stage ℚ),
      towerA6Q.stages? = some (levels, top) ∧
      (∀ d st marks, levels[d]? = some (st, marks) →
        ∃ f : DivFrame rC9 d hA6, f.stage.steps = st.items) ∧
      (∃ f : DivFrame rC9 levels.length hA6, f.stage.steps = top.items) := by

theorem wit_A7_realEndpoints_divFrame :
    ValidDecomp towerA7Nat = true ∧
    IsLocalCanonical towerA7Nat = true ∧
    (level1Of towerA7Nat).any (fun s => s.priceDir? == some s.dir.flip) = true ∧
    ∃ (levels : List (Stage ℚ × List Nat)) (top : Stage ℚ),
      towerA7Q.stages? = some (levels, top) ∧
      (∀ d st marks, levels[d]? = some (st, marks) →
        ∃ f : DivFrame rC9 d hA7, f.stage.steps = st.items) ∧
      (∃ f : DivFrame rC9 levels.length hA7, f.stage.steps = top.items) := by

theorem quadSegsQ_historyBoundContig (rs : List (Nat × Nat × Nat × Nat × Dir))
    (hvalid : rs.all validRawTuple = true) :
    HistoryBoundContig (quadHistory rs) (quadSegsQ rs) := by

theorem wit_BTC_realEndpoints_canonical_and_divFrame :
    ValidDecomp towerBTC = true ∧
    IsLocalCanonical towerBTC = true ∧
    (towerBTC.stages?.bind (fun q => q.1[1]?.bind (fun row =>
      row.1.items[0]?.map (fun s => (s.dir, s.priceDir?, s.entry, s.exit))))) =
      some (.up, some .down, 110, 107) ∧
    ∃ (levels : List (Stage ℚ × List Nat)) (top : Stage ℚ),
      towerBTCQ.stages? = some (levels, top) ∧
      (∀ d st marks, levels[d]? = some (st, marks) →
        ∃ f : DivFrame rC9 d hBTC, f.stage.steps = st.items) ∧
      (∃ f : DivFrame rC9 levels.length hBTC, f.stage.steps = top.items) := by
```

### B.5 不变量核验（Lean 全称定理 + 10 万条随机与真实行情对拍）

#### 1. Lean 全称定理层

`Chan.Proofs.RealEndpoints` 内的 `canSeedCenter_eq_of_sameDirRange`、`window?_zZone_eq_of_sameDirRange`、`coarsen_sameDirRange`、`carryNineRule_dirRangeRule`、`noCapRule_dirRangeRule`、`sameLevelRule_dirRangeRule`、`tower_valid_canonical_eq_of_sameDirRange` 与 `localCanonical_cuts_eq_of_sameDirRange` 在全称域上证明：对任意线序载体 `P`、任意规则参数与任意仅改变 `entry`/`exit` 而不改变 `(dir, range)` 的段列，成核判定、中枢核心与教义外缘 `zZone`、粗化上载 `(dir, range)`、三条块规则的全部评分与确认以及唯一规范塔的切点表均完全相等。

#### 2. 数值全量对拍层（`scripts/check_invariants_2500.cpp.txt`，日志 `logs/invariants-100k.log`）

随机样本：沿用 #2493 独审同款 4 条 `mt19937_64` 随机流（首种子 `2026120504`），每流 25,000 条共 100,000 条 60 段严格交替共端折线（整价 `0..15`）。真实行情样本：BTC 1m 126 段已确认线段（`evidence/btc-segs.txt`，sha256 `774bcd091634ac4ccbd370da2221646f39bc369dec007beb5b67e0f8cfa784eb`）。以下每项均列出精确分子与分母：

| 样本集与规则 | 塔切点一致（按条） | 成核一致（差异位点 / 总检测位点） | `zZone` 一致（差异窗 / 总合法中枢窗） | 上层总块数（逆向块 / 平端块 / 段内越界） | 全层有向端点通过（改动前 / 改动后，按条） |
|---|---|---|---|---|---|
| 随机 100k，`CarryNine(default)` | 100,000 / 100,000 | 0 / 6,715,083 | 0 / 36,648,113 | 715,083（139,054 / 34,676 / 0） | 21,024 / 100,000 → 100,000 / 100,000 |
| 随机 100k，`NoCap` | 100,000 / 100,000 | 0 / 6,275,328 | 0 / 35,348,020 | 275,328（85,182 / 7,033 / 0） | 39,435 / 100,000 → 100,000 / 100,000 |
| 随机 100k，`SameLevel(0)` | 100,000 / 100,000 | 0 / 6,790,074 | 0 / 38,816,830 | 790,074（0 / 32,787 / 0） | 100,000 / 100,000 → 100,000 / 100,000 |
| BTC 1m（126 段），`CarryNine(default)` | 1 / 1 | 0 / 143 | 0 / 719 | 17（6 / 0 / 0） | 0 / 1 → 1 / 1 |
| BTC 1m（126 段），`NoCap` | 1 / 1 | 0 / 126 | 0 / 697 | 0（0 / 0 / 0） | 1 / 1 → 1 / 1 |
| BTC 1m（126 段），`SameLevel(0)` | 1 / 1 | 0 / 126 | 0 / 697 | 0（0 / 0 / 0） | 1 / 1 → 1 / 1 |

（说明：`SameLevel(0)` 固定每 3 段截块，奇数长严格交替折线块的首尾必不同侧或仅首末等高，故上层逆向块为 0，存在 32,787 个平端块。BTC 1m 样本在 `CarryNine(default)` 下有 17 个上层块，其中 L1 15 块里 5 个逆向、L2 2 块里 1 个逆向，合计 6 个逆向块、0 个平端块。）

### B.6 全量公理清单审计

使用 `scripts/audit_axioms.lean` 通过 `import all` 枚举全部 15 个涉及模块（5 个修改定义模块 + 1 个自动投影受锁模块 + 5 个修改已有下游模块 + 2 个传递恢复模块 + 2 个新增模块）中的全部 `.thmInfo`（含公开与私有定理），完整输出位于 `logs/axioms.log`：

- **总计核验**：15 个模块，**1,518 条定理**（公开 764 条、私有 754 条）。
- **传递公理并集**：仅 `[propext, Quot.sound, Classical.choice]`，零 `sorryAx`、零 `Lean.ofReduceBool`（零 `native_decide`）、零自定义公理。
- 各涉及模块分布：
  - `Chan.Defs.Alt.Basic`：42 公开 / 0 私有，公理子集 `{propext, Quot.sound, Classical.choice}`
  - `Chan.Defs.Base.Segment`：65 公开 / 2 私有，公理子集 `{propext, Quot.sound}`
  - `Chan.Defs.Center.Center`：24 公开 / 0 私有，公理子集 `{propext, Quot.sound}`
  - `Chan.Defs.Dynamics.Divergence`：15 公开 / 1 私有，公理子集 `{propext, Quot.sound, Classical.choice}`
  - `Chan.Defs.Level.Rule`：16 公开 / 1 私有，公理子集 `{propext, Quot.sound}`
  - `Chan.Defs.Signal.Phase`：33 公开 / 2 私有，公理子集 `{propext, Quot.sound}`
  - `Chan.Proofs.InterfaceLaws`：140 公开 / 139 私有，公理子集 `{propext, Quot.sound, Classical.choice}`
  - `Chan.Proofs.Fm10bExpandBranch`：60 公开 / 83 私有，公理子集 `{propext, Quot.sound, Classical.choice}`
  - `Chan.Proofs.CanonicalTowerExistence`：61 公开 / 46 私有，公理子集 `{propext, Quot.sound, Classical.choice}`
  - `Chan.Proofs.CanonicalTowerHistory`：85 公开 / 109 私有，公理子集 `{propext, Quot.sound, Classical.choice}`
  - `Chan.Proofs.RealEndpoints`（新增）：41 公开 / 173 私有，公理子集 `{propext, Quot.sound, Classical.choice}`
  - `ChanTest.Fm10bChoiceCases`：38 公开 / 2 私有，公理子集 `{propext, Quot.sound, Classical.choice}`
  - `ChanTest.Fm10bParity`：38 公开 / 46 私有，公理子集 `{propext, Quot.sound, Classical.choice}`
  - `ChanTest.Fm10bPerfect`：15 公开 / 6 私有，公理子集 `{propext}`
  - `ChanTest.Fm2500RealEndpoints`（新增）：91 公开 / 144 私有，公理子集 `{propext, Quot.sound, Classical.choice}`

---

## C. 没有做的与风险

### C.1 本步未做事项（明确边界）

1. **未改动主干仓库、未建分支、未开 PR、未更新 `formalization.yaml` / `HISTORY.md` 正文**：本步只落设计稿与在固定主干副本上全量编过的原型及验证产物；台账文字落盘与语句锁切换留待后续 PR 序列实施。
2. **未把「规范切点 + 真实完成块账本」接入 `DivFrame` 构造器**：`frame_iff`、`divFrame_exists_of_historyBoundContig` 与 `tower_allStages_divFrame_exists` 构造的是 `marks = [0], completed = [], centers = []` 的合法空账本 `DivFrame`（证明的是「给定段表与历史可成帧」，与独审 `AuditSmallFrame` 同一口径）。把规范塔每层的非空切点链、已成中枢与已完成块装入 `StageLedger` 并证出非平凡背驰信号命中，属于后续背驰接通工作，不在本票端点契约修复范围内。
3. **未测量实盘或随机样本上 `DivGeometry.leaveAt` / `consolWindowPair` 改读 `priceDir?` 后的背驰命中率变化**：本票仅修复端点契约矛盾并按语义改读价格方向，没有对历史行情跑全量背驰信号统计（独审 `AUDIT.md` R9 第 154 行亦指明该项尚未测量）。
4. **未改动 `ForceWindow.ofDecomp?`、`Signal.Points.*`、`ImpulseLeg.followedBy` 与 `Chan.Hypotheses.LivenessHyp`**：见第 A.5 节完整核对，这些消费者或已有独立历史方向约束、或属缠论起笔衔接角色、或归 `#2478` 动力学前件收束独立裁定。

### C.2 原型中的妥协与实现细节说明

1. **3 条公开段内辅助定理落在受锁定义模块**：因 Lean 4.36 `module` + `@[expose] public section` 禁止公开暴露定义体调用 `private theorem`，原型在 `Segment.lean` 与 `Rule.lean` 中公开了 `segment_ends_inside`、`alternateRanges_ends_inside`、`coarsen_ends_inside` 3 条短定理；这比内联匿名证明少产生 9 条编译器 `_proof_*` 锁条目，但仍为受锁空间增加了 3 个新名字。
2. **BTC 真实行情见证的 504 点历史 `hBTC` 为 4 点展开构造**：与 `#2493` 研究及独审一致，每条已确认线段以 `[entry, lo, hi, exit]` 4 点构造 `HistoryBoundContig`，精确复现了真实行情每条线段的非端点内部极值与首尾端价，但并非直接读取原始 21,360 根 1 分钟 K 线（将 21,360 根 K 线直接经 `parseSegments` 贯通到 2 层规范塔的端到端内核归约受 Lean 内核计算量限制，未在本步做）。
3. **仅针对 `.firstSegment` 写出 `RealEndpoints` 新定理**：目前主干 `CoarseDirPolicy` 只有唯一的构造器 `.firstSegment`，故 `RealEndpoints.lean` 中的定理均直接固定 `.firstSegment`；若未来新增第二策略，需按策略泛化。

### C.3 独立审阅者最可能发难的 4 个点

1. **PR 拆分中的 `precheck.py` 与 `step_build` 角色门禁死锁（最高风险）**：
   - 现行 `precheck.py` 禁止 `decl/*` 修改 `Chan/Proofs/` 和 `ChanTest/`，而 `run.py` 第 6 步要求全仓 `lake build --wfail` 编译通过。改变 `Seg` 字段数必然同时击穿既有 5 个 `Proofs`/`Test` 文件。
   - 若按 A.9 的 PR-1（`proof` 暂挂 7 个下游模块）方案，审阅者可能反感主干在 PR-1 到 PR-3 之间出现短暂的测试与证明空窗期；若拒绝 PR-1，则必须先走一张人工审批的 `infra` PR 给 `precheck.py` 增加受控的一次性迁移许可（允许特定基础类型迁移 PR 同步更新下游构造器与证明体，同时严格禁止修改任何既有定理陈述）。开工写 PR 前必须先由维护者在这两种落地机制中拍板。
2. **段内证书 `entryInside`/`exitInside` 是否应该留在 `Seg` 结构体中（次高风险）**：
   - 把两份证书留在 `Seg` 会让语句锁变动从对照 `proto_nocert` 的 `45 改 / 1 删 / 15 增（共 61）` 涨到 `44 改 / 2 删 / 35 增（共 81）`（多 20 条新增，其中 15 条是编译器自动编号）。
   - 审阅者可能主张压到与独审 `small/` 接近的 60 至 61 条；应对依据已在 A.7.4 量化给出（省下这 20 条锁的直接代价是破坏既有 `ChanTest.Fm10bChoiceCases.endpoints` 签名、放行越界 `Seg` 状态并失去无历史版 `tower_allStages_directedEndpoints`）。审阅方可在两套实测锁结果之间直接权衡，若要求切回 `proto_nocert` 路线也有现成实测数据。
3. **平端 `entry = exit` 在 `leaveAt` 与 `consolWindowPair` 中返回 `false`（与独审 `small/` 回退 `s.dir` 不同）**：
   - 独审 `small/` 的二值 `Seg.priceDir` 在平端时回退到 `s.dir`；本稿采用 `Seg.priceDir? : Option Dir`，平端返回 `none`，从而 `leaveAt` 与 `consolWindowPair` 对平端段一律返回 `false`（不把净价为零的段当成单侧突破离开或反向回抽）。
   - 审阅者可能质询：若某平端块内部最高点远超中枢上沿 `core.hi` 后收平回到入口价，是否应算作向上离开？本稿立场是：盘整/走势背驰比较的是一段有向净推进的力度，平端段本身与 `DivGeometry.progresses` 的严格不等式相冲突，把它判为无向（`none`）比借起笔方向 `s.dir` 冒充价格推进更诚实；若未来需要考察「平端但影线突破」，应另建独立谓词而非污染 `priceDir?`。
4. **`ForceWindow.ofDecomp?` 与 `Signal.Points` 是否遗漏了应该改读 `priceDir?` 的位点**：
   - 特别值得审阅者复核的是第 A.5 节表格中第 18 项 `Signal.Points.oscillationPoint` / `firstPoint` / `secondStrength?` 与第 19 项 `ForceWindow.ofDecomp?`：二者目前继续读 `Seg.dir`。对于 `ForceWindow.ofDecomp?`，`DivGeometry.consolWindowPair` 已对同一段检查了 `progresses h a.source side`（严格端价推进），并且第 19 项中的中枢内段计数与 `DivFrame.observed` 解耦；对于 `Signal.Points`，其仍服务旧版基于方向标签的抽象信号定义，且 `firstPoint` 的回抽笔按缠论本身看起笔方向。若审阅者认为 `ForceWindow.ofDecomp?` 内部的段方向检查也应统一改读 `priceDir?`，改动仅涉及 `Divergence.lean` 内单行，不影响其余设计。
