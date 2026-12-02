# #2296 语义增补裁定 s2

熔断之后退回第 1 步的第一件。只裁语义，不含修订落点、台账、锁与验收门。

| 项 | 内容 |
|---|---|
| 地图与票 | 地图 #2293，蓝图冻结票 #2296 |
| 起草 | Claude Fable 5.2，SafeCode 主控，2026-12-02 |
| 版本 | s2。s1（sha256 `26c1e32d506354b3c4e8aa545318d97b8eef3cf0794d1018ef33aa82582e082b`，分支 `evidence/2296-semantic-s1`）经 Astra `max` 独审判 BLOCK。独审确认 20 条定理陈述逐字相符、内核检验通过、六处引文通过四步核验；阻断的全部是起草人给定理配的解释句 |
| 标尺 | 本包按 #2295 决策 0 从原文出发。博文正本是唯一硬依据。`.chanlun/definitions/` 的旧仓教义只作旁证，与它不一致记为分歧，不构成缺陷 |
| 确认来源 | 第 1 至 4 项由用户在主控线程直接确认。第 5 项取选项一，用户的同意经 Mac 总调度线程转述，独审无法独立取证 |
| 围栏 | 未动。没有开 PR，没有改 W1 设施，没有编辑地图正文 |

## 写法

s1 的教训是：定理没有错，起草人解释定理的话错了。本版因此不解释定理。每一项只有三样东西：

1. **裁定**：本包选什么。这是选择，不是事实陈述。
2. **依据**：定理名与陈述原文，以及用到的定义原文。定理的前提和结论以陈述原文为准，本文不另作转述。
3. **不蕴含**：独审 s1 用内核检验过的反例或读数，说明这些定理没有推出什么。

证据标注：**求值**指 Mac 见证工位（Sol）在 NEW2 树上所证；**探索**指 Mac 专项探索（Astra `xhigh` 所证，Neon 审阅）；**独审 s1** 指上一轮独审用真实定义核实的读数；**实读**指起草人直接读过。

全部所引定理只依赖 `propext`、`Quot.sound`、`Classical.choice` 的子集（独审 s1 逐条核过）。

## 一、裁定

### 第 1 项：架构不改

**裁定。** 下列四点保持 NEW2 现状，本文不增不减：

- 塔底的输入是 `AltSeq`。
- 上层是普通的段列 `List (Seg P)`，不要求方向交替。
- 级别规则是 `BlockRule` 参数。
- 基底是 B 提交 `Chan/Defs/Base/Instance.lean` 现有的四个：`segmentBase`、`fractalDirectBase`、`klineOverlapBase`、`tickBase`。

**依据。** 无新定理。这是不改的决定。

### 第 2 项：正式第三类事件取 `Center.thirdAt`，固定首对另名作对照

**裁定。**

- 正式第三类事件是 NEW2 的 `Center.thirdAt`，下文记作 F0。
- 下面的 `F1` 是对照读法。它不进 `Chan/Defs`，放审计层，名字与落位留给后续。
- F0 与 F1 不接在同一个判断上，一方失败不由另一方接手。

**定义原文（求值）。**

```lean
def firstShapeIndex? (z : Center P) (d : Dir) (xs : List (Seg P)) : Option Nat :=
  [z.stop - 1, z.stop].find? (z.thirdShapeAt d xs)

def thirdAt (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) : Bool :=
  decide (z.start + 3 ≤ k) && (z.firstShapeIndex? d xs == some k)

def Alternating (xs : List (Seg P)) : Prop :=
  ∀ ⦃n a b⦄, xs[n]? = some a → xs[n+1]? = some b → a.dir ≠ b.dir

def Joined (xs : List (Seg P)) : Prop :=
  ∀ ⦃n a b⦄, xs[n]? = some a → xs[n+1]? = some b → a.zigEnd = b.zigStart

def crosses (z : Center P) (d : Dir) (s : Seg P) : Prop :=
  match d with
  | .up => z.core.hi < s.range.hi
  | .down => s.range.lo < z.core.lo

def lastCover (z : Center P) : Seg P :=
  z.cover.getLast (by simp [Center.cover])

def fixedIndex (z : Center P) (d : Dir) : Nat :=
  if crosses z d (lastCover z) then z.stop - 1 else z.stop

def F1 (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) : Bool :=
  decide (z.start + 3 ≤ k) && (fixedIndex z d == k) && z.thirdShapeAt d xs k
```

**依据（求值）。**

```lean
theorem fixed_implies_first (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (h : F1 z d xs k = true) : z.thirdAt d xs k = true

theorem B1 (z : Center P) (d : Dir) (xs : List (Seg P)) (ha : Alternating xs) :
    ¬ (z.thirdShapeAt d xs (z.stop-1) = true ∧ z.thirdShapeAt d xs z.stop = true)

theorem B3 (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (ha : Alternating xs) (hj : Joined xs) : F1 z d xs k = z.thirdAt d xs k

theorem S1_F0 (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (h : z.thirdAt d xs k = true) : z.start+3 ≤ k ∧ 5 ≤ k+2-z.start

theorem S2_F0 (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (h : z.thirdAt d xs k = true) :
    (∀ j, z.thirdAt d xs j = true → j = k) ∧
    (∀ j ∈ [z.stop-1,z.stop], j < k → z.thirdShapeAt d xs j = false)

theorem S3_F0 (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (h : z.thirdAt d xs k = true) : ∃ b, xs[k+1]? = some b ∧ ¬ overlaps z.core b.range
```

**依据（探索）。**

```lean
theorem diffExactly {P : Type} [LinearOrder P] (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (alt : Alternating xs) : (z.thirdAt d xs k = true ∧ F1 z d xs k = false) ↔
    k=z.stop ∧ crosses z d (lastCover z) ∧ z.thirdShapeAt d xs z.stop = true
```

**不蕴含。**

- `S1_F0`、`S2_F0`、`S3_F0` 都以事件已为真作前提，给出的是必要性质。本文不主张它们完成了下列原文句子的双向形式化：【正文 061:44】「一个第三类买卖点，至少需要有5段次级别的，前三段构成中枢，第四段离开中枢，第5段构成第三类买卖点。」【正文 020:62】「并不是任何回调回抽都是第三类买卖点，必须是第一次。」【正文 018:64】「某级别“缠中说禅走势中枢”的破坏，当且仅当一个次级别走势离开该“缠中说禅走势中枢”后，其后的次级别回抽走势不重新回到该“缠中说禅走势中枢”内。」
- `B3` 的前提是相等的充分条件，没有证明它是必要条件。
- `diffExactly` 带有 `Alternating xs` 这个前提。去掉它，等价式不成立：共端价格链 12、24、16、32、29、26（末两段同向），取前三段为枢，向上查 `k = 3`，等价式右边为真而 F0、F1 都为假（独审 s1 例 3）。上层段列不保证交替，所以这种输入在本包里不能排除。
- 探索的 71 根合成 K 线经 `segmentBase ⟨.up⟩ oldPenRule 0 .main` 解析出五段：上 `[800,1604]`、下 `[0,1604]`、上 `[0,1284]`、下 `[80,644]`、上 `[80,564]`。前三段的核是 `[800,1284]`，在下标 3 处 F0 为真、F1 为假；此时前四段确认，第五段开放。83 根的版本保留这个分歧，整列六段的确认位是真、真、真、真、真、假。`realNoCommon` 的结论是这份 71 根无缺口输入的解析结果不存在共享的定向凸包边界价表（`CommonVertices` 为假）；探索另有 `common_iff` 把 `CommonVertices` 与 `Joined` 等价起来。这组见证没有证明正式卖出信号成立，没有说明交易所数据上的频率，也没有说明 K 线根数最小（独审 s1 对源文件的核对）。

**选择的理由。** 只有一条：`fixed_implies_first`。F1 认的 F0 都认。两个候选位置是本包的设计，原文没有讲，所以这一项登记为相对原文的修复选择。

### 第 3 项：在线确认与离线全局偏好分离

**裁定。**

- 在线确认只由规则的 `BlockRule.confirmed` 给出。
- 由全局偏好 `GlobalPref` 选出的分解不产生确认，也不修订已确认的切点。
- 【正文 099:26】「必须保证中枢的确立，在这前提下，可以根据结合律，使得连接中枢的走势保持最完美的形态」在本包里只进 `GlobalPref`。这是本包的保守选择，不是下列定理的结论。

**依据（探索）。**

```lean
theorem confirmedPersists {P : Type u} [LinearOrder P] {r : BlockRule} (h : InterfaceLaws r)
    {xs ys : List (Seg P)} {k past i j} (pre : xs <+: ys) (hc : r.confirmed k xs past i j = true) :
    r.rank k ys past i j = r.rank k xs past i j ∧
      r.preferred k ys past i j = true ∧ r.confirmed k ys past i j = true

inductive Cuts (E : Nat → Nat → Prop) : Nat → List Nat → Prop
| nil (i) : Cuts E i []
| step {i j js} (edge : E i j) (tail : Cuts E j js) : Cuts E i (j::js)
def Best (n m : Nat) (cs : List Nat) := Cuts (edge n m) 0 cs ∧
  ∀ other, Cuts (edge n m) 0 other → other.getLastD 0 ≤ cs.getLastD 0

theorem beforeBest (n : Nat) (cs : List Nat) : Best n (2*n+6) cs ↔ cs=[3]

theorem afterBest (n : Nat) (cs : List Nat) : Best n (2*n+7) cs ↔ cs=[2*n+7]

theorem noFixedDelay (k : Nat) :
    ¬ ∃ commit : List Nat → List Nat,
      (∀ x y, x <+: y → ∀ i ∈ commit x, i ∈ commit y) ∧
      (∀ n m cs, Best n m cs → ∀ i ∈ cs, i+k ≤ m → i ∈ commit (listAt n m)) ∧
      (∀ n m, ∃ cs, Best n m cs ∧ ∀ i ∈ commit (listAt n m), i ∈ cs)

theorem fullSwitch (n : Nat) :
    Cuts (E n (N n)) 0 [3,N n] ∧ Cuts (E n (N n+1)) 0 [N n+1] ∧
    (∀ cs, Cuts (E n (N n)) 0 cs → cs.getLastD 0=N n → cs=[3,N n]) ∧
    (∀ cs, Cuts (E n (N n+1)) 0 cs → cs.getLastD 0=N n+1 → cs=[N n+1])
```

定理里的 `edge`、`listAt`、`E`、`N` 是两族具体价格序列上的合法边与长度，定义在探索源文件 `Offline.lean` 与 `Internal.lean`，本文不转录。

**不蕴含（独审 s1）。**

- `confirmedPersists` 的结论以 `InterfaceLaws r`、前缀关系、以及同一组层、历史、块起止为前提。一条规则有 `confirmed` 字段，不等于已证明它满足接口律。
- `Best` 的对象是从固定起点 0 沿合法边连续覆盖、只比较末切点远近的切法。这里的合法边是至少三段、含成核窗、端点为允许并列的极值的块，没有单块长度上限。它不是给切法的形态打分。
- 两族定理没有在默认九段规则上建立任何下界，没有证明默认九段规则必须把形态准则排除在在线确认之外，也没有排除在线使用局部的形态信息。探索里另有一条关于稳定的局部最短完美边的定理 `shortestConfirmed`（`Locality.lean`）。
- 探索里那座真实的 `LevelTower` 对照例把 `confirmed` 写死为假，只用于离线比较。

### 第 4 项：不设重组后极值在两端的公理

**裁定。**

- 上一级把一个块当成一段时，这一段的值域取整块的凸包。NEW2 的 `BlockRule.coarsen` 已是如此，不改。
- 本包不设块的最高最低点必在其两端这样的公理，也不对任何固定的切法作这个要求。

**原文。**

- 【正文 053:18】「这线段的高低点就是对应5分钟走势的高低点」
- 二级旁证，转述，非逐字：同一行第 91 至 191 个字符处，作者说〈站在 5 分钟的次级别 1 分钟上看，每段 5 分钟的高低点不绝对在 5 分钟走势的结束或开始位置；按 1 分钟的级别用结合律重新组合，总能让高低点分别在开始或结束的位置；但站在分笔的级别上这又不行〉。这一段不在正文区准入表内，本文不以它为硬依据。它说的是 5 分钟走势、1 分钟重组、分笔视角这三者，本文不把它推广到本包的任意基底或任意层。

**依据（求值）。**

```lean
structure CutRow (xs : List (Seg P)) (m : Nat) where
  cut : Nat → Nat
  anchored : cut 0 = 0
  strict : ∀ i < m, cut i < cut (i+1)
  bounded : ∀ i ≤ m, cut i ≤ xs.length
  upper : Fin m → Seg P
  coarsened : ∀ i : Fin m, BlockRule.coarsen xs (cut i) (cut (i+1)) .firstSegment = some (upper i)

def OddNonfinal (r : CutRow xs m) : Prop :=
  ∀ i, i + 1 < m → (r.cut (i+1) - r.cut i) % 2 = 1

def HullAtEnds (r : CutRow xs m) : Prop :=
  ∀ i : Fin m, (r.upper i).zigStart = (r.first i).zigStart ∧
    (r.upper i).zigEnd = (r.last i).zigEnd

def AllOdd (r : CutRow xs m) : Prop :=
  ∀ i < m, (r.cut (i+1) - r.cut i) % 2 = 1

theorem O1 (r : CutRow xs m) (ha : Alternating xs) :
    Alternating r.items ↔ OddNonfinal r

theorem O4Witness : Alternating counterXs ∧ Joined counterXs ∧
    AllOdd counterRow ∧ ¬ Joined counterRow.items

theorem O5 (r : CutRow xs m) (ha : Alternating xs) (hj : Joined xs)
    (ho : OddNonfinal r) (he : HullAtEnds r) : Alternating r.items ∧ Joined r.items
```

`O4Witness` 的输入是端点链 0、3、1、2、0，切点 0、3、4。`CutRow.items`、`first`、`last` 的定义见 `Parity.lean`。

**依据（探索）。**

```lean
theorem hullInvariant {s t : Tree P} (eq : s.flat = t.flat) : s.value = t.value

theorem noRepair147 : ¬ Walk (fitRule target 0 sig147 prices147) 3 [] 0
```

`noRepair147` 的对象是指定规则、锁定区间 0 到 3 的重切（独审 s1 的表述）。

**读数（求值；最后一列由独审 s1 独立枚举）。** 块取至少三段、含成核窗、端点为允许并列的极值的块。卡住指最大覆盖之后的尾巴不少于三段且其中仍有成核窗；未到末端指最大覆盖小于全长。前者比后者严格。

| 价位 | 总折线 | 固定起点卡住 | 固定起点未到末端 | 自由起点卡住 | 自由起点未到末端 |
|---|---:|---:|---:|---:|---:|
| 0 至 4 | 428,884 | 215,588 | 318,370 | 8,154 | 190,682 |
| 0 至 5 | 3,522,894 | 1,992,730 | 2,790,104 | 112,284 | 1,733,840 |

折线是三到十段、方向交替、端点相接的价格链。

### 第 5 项：原文的中枢破坏点由同侧结构事件承载

**裁定（选项一）。**

- 【正文 101:20】「第一类买卖点就是背驰点，第三类买卖点就是中枢破坏点，这都是很清楚的。」里的中枢破坏点，在本包由带方向的结构事件 `Center.thirdAt z side xs k` 承载。
- `isThirdBuy`、`isThirdSell` 的定义不改。本文不主张它们与上述结构事件等价。它们与结构事件的关系以下列三条定理的陈述为准。
- 这一项登记为相对 101:20 的修复选择。

**定义与依据（求值）。**

```lean
def Seam (d : Decomposition P) (cut : Nat) : Prop :=
  ∃ a x b, d.prices? (cut-3) = some (a,x) ∧ d.prices? (cut-2) = some (x,b)

def StartOK (d : Decomposition P) (z : Center P) (cut : Nat) : Prop :=
  cut-2 = z.stop ∨ Seam d cut

def EntryOK (d : Decomposition P) (z : Center P) (cut : Nat) : Prop :=
  cut-2 = z.stop ∨
    ∃ (a : Seg P) (prior : List (Seg P)) (x b : P), d.prices? (cut-2) = some (x,b) ∧
      d.steps.extract z.start (cut-2) = a :: prior ∧
      (hullInterval a.range (prior.map Seg.range)).lo ≤ x ∧
        x ≤ (hullInterval a.range (prior.map Seg.range)).hi

theorem A1 (d : Decomposition P) (side : Dir) (cut : Nat)
    (h : thirdPoint d side cut = true) :
    ∃ z, d.recent d.origin cut = some z ∧ z.thirdAt side d.steps (cut-2) = true

theorem exact_entry (d : Decomposition P) (side : Dir) (cut : Nat) (z : Center P)
    (hr : d.recent d.origin cut = some z) (he : z.thirdAt side d.steps (cut-2) = true) :
    thirdPoint d side cut = true ↔ EntryOK d z cut

theorem A3 (d : Decomposition P) (cut : Nat) (z : Center P)
    (hr : d.recent d.origin cut = some z)
    (_hcut : 2 ≤ cut ∧ cut ≤ d.steps.length)
    (hj : StartOK d z cut) (hd : 0 < d.depth) :
    (isThirdBuy d cut = true ↔ z.thirdAt .up d.steps (cut-2) = true) ∧
    (isThirdSell d cut = true ↔ z.thirdAt .down d.steps (cut-2) = true)
```

**不蕴含（独审 s1）。**

- `exact_entry` 刻画的是 `thirdPoint`，不是 `isThirdBuy`。深度为 0 时，最近枢、实际共端、起价条件都满足，结构事件为真，`thirdPoint` 为真，`isThirdBuy` 为假，类三买为真（例 7）。
- 账本的枢表里没有登记该枢时，结构事件为真而 `thirdPoint` 为假（例 8）。
- `EntryOK` 与 `StartOK` 的第一个析取支只是下标条件 `cut-2 = z.stop`，不检查行情上是否真有缺口。
- `EntryOK` 的第二个析取支取的是从 `z.start` 到离开段之前的凸包，不是全部先前历史的凸包。起价在全历史凸包内而在这个凸包外时，结构事件为真而 `thirdPoint` 为假（例 5）。
- `Center.destroyed` 对两侧事件求存在，不返回方向、切点或价位。所以承载原文那个点的是带方向的 `thirdAt`，不是 `destroyed`。

**没有采纳的选项二。** 去掉或移走起价条件。它要改 #2320 已裁的信号定义，而且即使去掉，深度为 0 与最近枢两个条件仍在，信号与结构事件仍不处处同判。

## 二、本文不裁的事

- 修订落点、Lean 文本与见证表：留给第二件。
- 台账、锁名单、验收门、PR 拆分：留给第三件，由能读 R28 设施的一侧起草。
- F1 在审计层的名字与落位。
- 默认九段规则是否满足规则级唯一占优，规范塔存在性需要什么前提。
- 特征序列的合并方向（P1-1），仍须在 FM-33 开工前专裁。
- 053:18 那段二级旁证是否提升为硬证据、走什么通道。

## 三、探索见证的限定

- 探索里所说的真实解析，是构造的高低价 K 线实际通过 `segmentBase ⟨.up⟩ oldPenRule 0 .main`。不是交易所样本。
- 全部 K 线见证（71、83、147、183、543、759、831 根）都绑定老笔规则与固定的向上初始方向，没有在新笔规则与未定方向前缀下复现。
- 无跳空的含义是相邻 K 线的高低闭区间相交。
- 543 根的默认九段见证查了五条块边的确认。831 根的默认塔证了第二层的事件、合法与局部规范，没有证每条边都已在线确认。
- `nineViews` 与 `eventChanges` 比较的是两条规则各自的合法塔；其中改变的是所选上层的成核，不是同一个底层成核窗。
- `zEnvelopeChanges` 不是两条规则的合法塔之间的对比。它把抽象的交替九段直接按三个三段块粗化：完整凸包上沿是 10 与 10，Z 段外缘上沿是 3 与 10。它没有 K 线解析可达性的证书。

## 四、对独审 s1 各阻断项的处置

| s1 的阻断 | 处置 |
|---|---|
| 第 1 项：基底清单不实，未区分塔底与上层 | 改为照录四个现有构造器名，分列塔底与上层 |
| 第 2 项：把三条必要性质说成原文三句话得到满足 | 改为明写只是必要性质，不主张双向形式化 |
| 第 2 项：`diffExactly` 的解释漏了交替前提 | 不再解释，只录陈述；把独审的非交替反例写进不蕴含 |
| 第 3 项：没有写清最优的对象与 `confirmedPersists` 的前提 | 录入 `Cuts`、`Best` 定义原文；前提写进不蕴含 |
| 第 4 项：把转述放在原文之下；说最底层不成立；通道建议不实；读数标签错 | 转述单列并标明非逐字；删去推广句与通道建议；读数表改用独审核过的两组标签 |
| 第 5 项：等价的说法漏了深度与最近枢；两个谓词释义不准；选项二后果说错；`destroyed` 无方向 | 不再称等价；录入三个谓词定义原文；四条反例写进不蕴含；承载者明写为带方向的 `thirdAt` |
| 第三节：`zEnvelopeChanges` 被归成跨规则对比 | 单列并照独审的表述改正；补上 183 根与 759 根 |

## 五、给独审的话

请只审第一节五项与第三节。对每一项回答：

1. 裁定句是否只是选择，有没有夹带事实断言；夹带的事实断言是否有据。
2. 所录定义与定理陈述是否与源文件逐字一致，内核检验与公理依赖是否如述。
3. 不蕴含各条是否属实，是否与所引的反例或读数相符。
4. 引文四步核验；二级旁证的转述是否忠实于原句，有没有改变意思。
5. 该项与其余各项之间有没有矛盾；按它冻结之后，后续的声明差分有没有无法自洽之处。

本文刻意不解释定理。如果你认为某条定理不加解释会让裁定无法理解，请写进不阻断的意见，并给出你认为准确的一句话。

## 六、证据原件

Mac 仓外目录 `/Volumes/AgentStorage/fm/tmp/` 下，起草机读不到。摘要由 Mac 工位回贴，独审 s1 已核对前十一项全部相符。

| 文件 | sha256 |
|---|---|
| `2296-witness-r1/REPORT-choice.md` | `5d6519adf70267820be756cebf0a71717e426ae678b81ab26643dcbd3227694c` |
| `2296-witness-r1/NEW2/ChanTest/ChoiceCore.lean` | `8968f504eb3b33cbca83e07d3f2e0415e55e97d62b5af42d93e9c98a8254c208` |
| `2296-witness-r1/NEW2/ChanTest/ChoiceSignal.lean` | `0cebce589d1ca6c9eac187c84e51b4a9fe4e6efdd62b99e6d73a1098281ace93` |
| `2296-witness-r1/lake-choice.log` | `a7c919faec6eb9e172a4ce20493dc8dab59b7a77bbde4552845be5dad90dfd00` |
| `2296-witness-r1/REPORT-parity.md` | `d7b9d24c1bc8c81deb6d081f1cd871b2ddaec887951738704adb6eff2fa9b75e` |
| `2296-witness-r1/NEW2/ChanTest/Parity.lean` | `be8d87dd97868eb5ece64fef793cb04e823f40f5b60fd95c4e6f7b2c560d2de1` |
| `2296-witness-r1/REPORT-perfect.md` | `14df63c35a63237dba5c70c4b732793c5874baaf9af988e342f4f1a1435a3155` |
| `w2-math-explore/FINDINGS.md` | `832f4b252db9848558c196584aadc8c36334e932a8cd6012ccc47fdff769e150` |
| `w2-math-explore/NEON-AUDIT.md` | `5c0fe2e657f074781f4f525ecc795915e0e3fc50baf0b0c5bcaf96c02e1be877` |
| `w2-math-explore/AXIOMS.log` | `e766de7c5b8f6fd2920fcee185addd463c9a3d7eca8d4e00f28baed6c42d7773` |
| `w2-math-explore/verify.sh` | `d4b570d45cb9a109b3563c069a2276fb00c021e370ea253dc1ea6b402caf8e52` |

独审 s1 的报告、反例源文件与求值输出在 `2296-semantic-review-s1/` 下（`REVIEW.md`、`work/ReviewBoundaries.lean`、`boundaries.log`、`free_count.mjs`）。本文不蕴含各条里的例号指该报告的独立造例表。
