# #2296 语义增补裁定 s1

熔断之后退回第 1 步的第一件。只裁语义，不含修订落点、台账、锁与验收门。

| 项 | 内容 |
|---|---|
| 地图与票 | 地图 #2293，蓝图冻结票 #2296 |
| 起草 | Claude Fable 5.2，SafeCode 主控，2026-12-02 |
| 前情 | 裁定书 r1、r2 两次被独审判 BLOCK，已按总计划 3.6 熔断，记录在 `w2-2296-fuse-record.md`。本文不是 r3，是换了前提之后的新起点 |
| 标尺 | 本包按 #2295 决策 0 从原文出发。博文正本是唯一硬依据。`.chanlun/definitions/` 的旧仓教义只作旁证，与它不一致记为分歧，不构成缺陷 |
| 状态 | 第 1 至 4 项由用户在主控线程直接确认。第 5 项的确认经 Mac 总调度线程转述：用户同意选项一。全文待异家族独审 |
| 围栏 | 未动。没有开 PR，没有改 W1 设施，没有编辑地图正文 |

## 写法约束

前两轮被否掉的全是起草人自己写的概括句。本文因此只放三样东西：裁定、定理陈述原文、带出处的读数。凡是定理没有覆盖到的范围，一律写明没有覆盖，不外推。

证据标注：

- **求值**：Mac 见证工位（Sol）在 NEW2 树上证明或求值，内核检验通过，全包构建零告警。陈述原文由工位从源文件复制后回贴。
- **探索**：Mac 专项探索（Astra `xhigh` 所证，Neon 跨家族审阅）。陈述原文由只读工位从源文件复制后回贴。探索报告正文起草人没有读到全文，只读到陈述、公理清单与限定条件摘录。
- **实读**：起草人直接读过原文或源码。

全部定理只依赖 `propext`、`Quot.sound`、`Classical.choice`，没有 `sorry`，没有别的公理（求值、探索两处的公理清单均已回贴）。

## 一、裁定

### 第 1 项：保留参数化的段塔架构

核心仍以方向交替的区间序列为输入，级别规则仍是参数。不改成从 K 线、分型逐层构造。K 线、分型、笔、线段继续作为可替换的基底。

这是不改的决定，没有新的定理依据。它带来一个必须写明的后果，见第 2 项与第三节。

### 第 2 项：正式第三类事件取现状，固定首对另名作对照

- 正式第三类事件是 NEW2 的 `thirdAt`：几何定位、时序下界、两个候选位置里先成立的那个。下文记作 F0。
- 固定首对的读法（末覆盖段越过该侧核沿时，只认它与紧随其后的一段）记作 F1。它另起名字，放审计层作对照，不进 `Chan/Defs`。
- F0 与 F1 不得接在同一个判断上，任何一方失败都不由另一方接手。

依据（求值）：

```lean
theorem B1 (z : Center P) (d : Dir) (xs : List (Seg P)) (ha : Alternating xs) :
    ¬ (z.thirdShapeAt d xs (z.stop-1) = true ∧ z.thirdShapeAt d xs z.stop = true)

theorem B3 (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (ha : Alternating xs) (hj : Joined xs) : F1 z d xs k = z.thirdAt d xs k

theorem fixed_implies_first (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (h : F1 z d xs k = true) : z.thirdAt d xs k = true

theorem S1_F0 (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (h : z.thirdAt d xs k = true) : z.start+3 ≤ k ∧ 5 ≤ k+2-z.start

theorem S2_F0 (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (h : z.thirdAt d xs k = true) :
    (∀ j, z.thirdAt d xs j = true → j = k) ∧
    (∀ j ∈ [z.stop-1,z.stop], j < k → z.thirdShapeAt d xs j = false)

theorem S3_F0 (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (h : z.thirdAt d xs k = true) : ∃ b, xs[k+1]? = some b ∧ ¬ overlaps z.core b.range
```

依据（探索）：

```lean
theorem diffExactly {P : Type} [LinearOrder P] (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat)
    (alt : Alternating xs) : (z.thirdAt d xs k = true ∧ F1 z d xs k = false) ↔
    k=z.stop ∧ crosses z d (lastCover z) ∧ z.thirdShapeAt d xs z.stop = true
```

其中 `Joined` 的含义是相邻两段按方向取的凸包端点相等（前段的 `zigEnd` 等于后段的 `zigStart`），不是实际成交价相接。

这些定理说了什么，没说什么：

- S1、S2、S3 对应原文三句话，F0 全部满足。【正文 061:44】「一个第三类买卖点，至少需要有5段次级别的，前三段构成中枢，第四段离开中枢，第5段构成第三类买卖点。」【正文 020:62】「并不是任何回调回抽都是第三类买卖点，必须是第一次。」【正文 018:64】「某级别“缠中说禅走势中枢”的破坏，当且仅当一个次级别走势离开该“缠中说禅走势中枢”后，其后的次级别回抽走势不重新回到该“缠中说禅走势中枢”内。」F1 同样满足这三条（求值，`S1_F1`、`S2_F1`、`S3_F1`）。
- F1 认的 F0 都认。两者不同时，一定是 F0 认而 F1 不认，并且恰好发生在 `diffExactly` 右边所列的情形。
- 两者相等只在方向交替且凸包端点相接时得证。这个前提在最底层并不总成立：探索给出了由合成 K 线经默认解析器得到的五段线段，凸包端点不相接，F0 为真而 F1 为假（探索，`realNoCommon` 及 71 根、83 根见证；见第三节的限定）。起草人此前说过最底层不用选，那句话撤回。

选 F0 的理由只有上面三条已证的事实。原文没有讲两个候选位置这回事，它是本包的设计，所以这一项登记为相对原文的修复选择。

### 第 3 项：在线确认与离线全局最优分离

- 在线确认只由规则自己的 `confirmed` 给出，它的稳定性由接口律保证。
- 以覆盖最远、形态最完美之类的全局偏好选出的分解，只作离线的重组视图，不产生确认，也不修订已确认的切点。
- 【正文 099:26】「必须保证中枢的确立，在这前提下，可以根据结合律，使得连接中枢的走势保持最完美的形态」在本包里只进离线偏好，不进在线确认契约。

依据（探索）：

```lean
theorem confirmedPersists {P : Type u} [LinearOrder P] {r : BlockRule} (h : InterfaceLaws r)
    {xs ys : List (Seg P)} {k past i j} (pre : xs <+: ys) (hc : r.confirmed k xs past i j = true) :
    r.rank k ys past i j = r.rank k xs past i j ∧
      r.preferred k ys past i j = true ∧ r.confirmed k ys past i j = true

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

`noFixedDelay` 说的是：不存在任何固定前瞻步数 `k` 的确认策略，能同时做到确认不撤回、够老的最优切点必被确认、已确认的切点总与某个当前最优切法相容。`fullSwitch` 给出多来一段之后唯一的完整切法整个换掉、旧的内部切点 3 消失的无限族。

这两条定理的适用范围（探索报告自己的限定，原样照录要点）：块语言是允许并列极值、没有单块长度上限的极点到极点块；路径是交替且共端的价格序列。它们没有在默认九段规则上建立下界。探索里那座真实的 `LevelTower` 对照例把 `confirmed` 写死为假，只用于离线比较，没有实例化在线确认层。

### 第 4 项：第 53 课的重组说法不写成无条件公理

原文（实读）：

- 【正文 053:18】「这线段的高低点就是对应5分钟走势的高低点」
- 同一行稍后的一句不在正文区准入表内，按 #2316 的定案只作二级旁证：〈站在次级别上看，每段走势的高低点不一定在它的开始或结束位置；按次级别用结合律重新组合，总能让高低点分别落在开始或结束的位置；但站在分笔的级别上这又不行〉。这句话在该课首个正文界之前、不是行首注、行内没有编者注（实读）。它是本项最直接的原文，建议走 #2336 申请提升为硬证据；提升之前本项不以它为硬依据。

裁定：

- 上一级把次级别走势当成一段时，这一段的值域取整个走势的最高与最低。包里的粗化已经是这样做的，不改。
- 重新组合之后高低点可以落在两端，这句话不作为公理，也不作为对任何固定切法的要求。它只在不锁定窗口、允许按结合律另行组合的读法下理解，并且原文自己说明在最底层不成立。

依据（求值）：

```lean
theorem O1 (r : CutRow xs m) (ha : Alternating xs) :
    Alternating r.items ↔ OddNonfinal r

theorem O4Witness : Alternating counterXs ∧ Joined counterXs ∧
    AllOdd counterRow ∧ ¬ Joined counterRow.items

theorem O5 (r : CutRow xs m) (ha : Alternating xs) (hj : Joined xs)
    (ho : OddNonfinal r) (he : HullAtEnds r) : Alternating r.items ∧ Joined r.items
```

`O4Witness` 的输入是端点链 0→3→1→2→0，切点 0、3、4：每块都是奇数段，粗化之后仍不相接。

依据（探索）：

```lean
theorem hullInvariant {s t : Tree P} (eq : s.flat = t.flat) : s.value = t.value

theorem noRepair147 : ¬ Walk (fitRule target 0 sig147 prices147) 3 [] 0
```

`hullInvariant` 说的是同一串底层区间无论怎样加括号，总的最高最低不变。`noRepair147` 说的是在锁定窗口 0 到 3、固定块语言的前提下，一个已确认的完成走势切不出极点到极点的块。它否定的是锁窗的强读法，不是原文不锁窗的重组。

读数（求值，极点到极点切法的普查）：价位 0 到 4、三到十段的 428,884 条交替共端折线里，允许并列极值并允许另选起点时，仍有 8,154 条切不完；固定从第一段起切时有 215,588 条切不完。价位 0 到 5 的 3,522,894 条里对应为 112,284 条与 1,992,730 条。

### 第 5 项：正式三类买卖点的名字由结构事件承载

裁定（选项一，主控建议，用户同意经总调度线程转述）：

- `thirdAt` 与 `destroyed` 承载原文所说的中枢破坏，也就是【正文 101:20】「第一类买卖点就是背驰点，第三类买卖点就是中枢破坏点，这都是很清楚的。」里的那个点。
- `isThirdBuy`、`isThirdSell` 是最近同级枢上的这个事件，另加一个起价条件。两者不是同一个判定，台账登记为相对 101:20 的修复选择。

依据（求值）：

```lean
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

`EntryOK` 是：离开段是跳空段，或者离开段的实际起价落在它之前各段的凸包内。`StartOK` 是：离开段是跳空段，或者离开段的实际起价等于前一段的实际终价。

所以信号与事件的差别被精确刻画为一条：非跳空离开时，起价是否在先前凸包内。实际成交价首尾相接时这一条自动满足，两者等价。

没有采纳的选项二是去掉或移走起价条件，使两者处处同判。那要改 #2320 已裁的信号定义。

## 二、本文不裁的事

- 修订落点、Lean 文本与见证表：留给第二件。NEW2 树上的修订与全部求值可以复用。
- 台账、锁名单、验收门、PR 拆分：留给第三件，由能读 R28 设施的一侧起草。
- F1 在审计层的具体名字与落位。
- 默认九段规则是否满足规则级唯一占优，规范塔存在性需要什么前提。
- 特征序列的合并方向（P1-1），仍须在 FM-33 开工前专裁。

## 三、限定

以下限定来自探索报告与跨家族审阅，原样要点照录，防止读者把见证读得比它实际证明的更强。

- 探索里所说的真实解析，是构造的高低价 K 线实际通过包里的默认解析器，依次做包含处理、成笔、线段解析。不是交易所样本。
- 全部 K 线见证（71、83、543、831、147 根）都绑定老笔规则与固定的向上初始方向，没有在新笔规则与未定方向前缀下复现。
- 无跳空的含义是相邻 K 线的高低闭区间相交，可以取同一个交点作前收与后开。它不代表真实的开高低收路径。
- 831 根的三层默认塔只证了合法与局部规范，没有证每条边都已在线确认。
- 探索里关于重组改变成核、改变 Z 段外缘、改变三类点触发的几条见证，是跨规则的对比（同级别规则对默认九段规则），不说明固定同一条规则时分解不唯一。
- 第 2 项里最底层 F0 与 F1 分歧的 K 线见证，起草人只读到定理名与调度的转述，没有读到陈述原文。独审须在 Mac 上直接核对源文件。

## 四、给独审的话

请只审第一节五项的裁定与依据是否相符，以及第三节的限定是否照录无误。具体是：

1. 每条裁定是否确由所列定理与原文支持，有没有哪一句说得比定理多。
2. 所列定理的陈述是否与源文件逐字一致，是否确已通过内核检验，公理依赖是否如述。
3. 引文四步核验。
4. 第 2 项撤回的那句话之外，是否还有残留的、定理没有覆盖却被当成已知的范围。
5. 第 5 项的两个选项各自的后果是否如述。

不必审修订落点、台账、锁、验收门与证明计划，它们不在本文里。

## 五、证据原件

Mac 仓外目录，起草机读不到。摘要由 Mac 工位回贴。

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

两个目录都在 `/Volumes/AgentStorage/fm/tmp/` 下。
