# #2596 第一组：笔状态陈述的反例核验

## 1. 环境

基线 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`。从评论 7483369313 原样提取代码块，保留末尾 LF。核得 SHA-256 为 `db5bae639b53cf58af0a8ed4a22236b79299b484d2d46bd711bbcb4ebc36bcdd`，与委托值一致。

Orb Linux aarch64，Lean 4.36.0（611c117b）。拷贝前 Orb /var/tmp 可用 10,919,420 KiB，Mac 根卷可用 11,179,580 KiB，低于 12 GiB。因此按本次空间例外将只读金源绑定到任务的 `build/formal_math/.lake/packages`，Orb 的 findmnt 回读为 `ro,relatime`。直接用钉选 lean 与预编译包，只对 Chan 源码编译所需模块。原稿类型检查退出 0，仅有 12 个占位警告。

## 2. 逐条结论

下文「六项均未」表示在草稿原导入、默认心跳下，分别单用 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop` 均未收掉所有目标。探针逐项独立，不串接战术。

| 名字 | 穷举 | 探针 | 判断 | 一句说明 |
|:--|:--|:--|:--|:--|
| `code_injective` | 无反例，4 × 4 = 16 对状态 | 六项均未 | 可冻结 | 不同状态编码不同；相同状态使等码前提成立。 |
| `code_mem` | 无反例，4 个状态 | 六项均未 | 可冻结 | 排除了四个编码以外的输出。 |
| `code_surjective_on` | 无反例，4 个编码 × 4 个原像候选 | 六项均未 | 可冻结 | 每个列出的编码都有原像，补足上一条的反向。 |
| `state_cases` | 无反例，2 个方向 × 2 个阶段 | 六项均未 | 可冻结 | 对每个已给状态穷尽构造子，不断言任意行情都有状态。 |
| `state_reachable` | 无反例，4 个状态均有见证；五价档、0 至 8 根，老笔取早共 21,421,372 条历史 | 六项均未 | 可冻结 | 点价 [1,0,1] 为上延，[1,0,1,0] 为上构；取对称序列即得两种下态。 |
| `state_persists` | 无反例；五价档、前缀 0 至 7 根，85,685,484 个追加配置，前态有值 85,677,264 个 | 六项均未 | 可冻结 | 前态有值时，追加后返回 none 共 0 次；已有三根窗口不会因追加消失。 |
| `transition_allowed091` | 有反例；同界，前后有值 85,677,264 个，违规 12,950,820 个 | 六项均未 | 须改 | 连接表转写正确，两种延伸态在主干都能跳到反向延伸。 |
| `transition_from_up_extending` | 有反例；同界，上延前态 19,072,264 个，其中反向延伸 6,475,410 个 | 六项均未 | 须改 | 老笔取早 [2,1,2] 追加 0，可从上延直接变下延。 |
| `transition_from_down_extending` | 有反例；同界，下延前态 19,072,264 个，其中反向延伸 6,475,410 个 | 六项均未 | 须改 | 老笔取早 [0,1,0] 追加 2，可从下延直接变上延。 |
| `transition_from_up_forming` | 无反例；同界，上构前态 23,766,368 个；补充抽查见 §5 | 六项均未 | 可冻结 | 上构可保持、可转入任一延伸态，未见直入下构。 |
| `transition_from_down_forming` | 无反例；同界，下构前态 23,766,368 个；补充抽查见 §5 | 六项均未 | 可冻结 | 下构的三类后继均有实例，未见直入上构。 |
| `transition_realized` | 无反例；16 个状态对，10 个满足前提；老笔取早 21,421,371 个追加输入，10 对均命中 | 六项均未 | 可冻结 | 这是存在命题。另有不符合连接表的真实边，不会推翻允许边各有实例。 |

结论：12 条原稿可冻结 9 条、须改 3 条、须删 0 条。三条阻断均属 (a) 内核反例。没有前提不可满足、原引文转写错误或签名类型错误造成的其他阻断。构造态两行的「可冻结」是进入证明阶段的判断。

## 3. 三条须改的陈述；无须删项

原稿的错误不在 `allowed091`，而在把一次追加等同于原文的一次状态连接。第一个见证先从 1 的底分型向上延伸，追加的点价 0 严格跌破旧底，于是直接变成下延伸。第二个见证是绕价格 1 的对称情形。两条见证都只有四根；追加前要有分型至少需要三根。实验同时检查追加列无包含、前后均有值、连接表拒绝以及对应方向断言为假。代码只需基线的 Pen 模块：

```lean
import Chan.Defs.Base.Pen
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
namespace Chan.Proofs.PenStateMachine

def allowed091 : PenOnlineState → PenOnlineState → Bool
  | ⟨.up, .extending⟩, ⟨.up, _⟩ => true
  | ⟨.down, .extending⟩, ⟨.down, _⟩ => true
  | ⟨.up, .forming⟩, ⟨.up, _⟩ => true
  | ⟨.up, .forming⟩, ⟨.down, .extending⟩ => true
  | ⟨.down, .forming⟩, ⟨.down, _⟩ => true
  | ⟨.down, .forming⟩, ⟨.up, .extending⟩ => true
  | _, _ => false

def jump (ps : List Nat) (p : Nat) (s t : PenOnlineState) : Bool :=
  let bar : Nat → Nat → MergedBar Nat := fun v i => MergedBar.singleton ⟨v,v,Nat.le_refl v⟩ i
  let xs : List (MergedBar Nat) := ps.zipIdx.map fun (v,i) => bar v i
  let ys : List (MergedBar Nat) := xs ++ [bar p ps.length]
  decide (IsInclusionFree ys) &&
    penOnlineState oldPenRule xs .preferEarlier == some s &&
    penOnlineState oldPenRule ys .preferEarlier == some t

abbrev ue : PenOnlineState := ⟨.up,.extending⟩
abbrev de : PenOnlineState := ⟨.down,.extending⟩

example : jump [2,1,2] 0 ue de = true ∧ allowed091 ue de = false ∧ de.dir ≠ .up := by decide
example : jump [0,1,0] 2 de ue = true ∧ allowed091 de ue = false ∧ ue.dir ≠ .down := by decide

end Chan.Proofs.PenStateMachine
```

**替换签名。** 保留 `allowed091`；把下面的内容放入刚才的同一命名空间。采用一个只看前态、保留分型和新根价格的附加条件，不把待证后态或连接表作为前提：

1. 前态为延伸时，尾端分型中心保持不变。若是从底向上延伸，新根不能严格跌破旧底；若是从顶向下延伸，新根不能严格越过旧顶。若之前已经突破并回到前一笔方向，不重复加这个价格限制。
2. 前态为构造时，旧尾可以保留，也可以由新根确认原末根为新尾。后一种情况下，新尾中心后只有一根，按主干定义必为延伸。

两个限制各管不同现象。单靠「不破旧极值」不够：点价 `[1,0,1,2,3,4]` 追加 `3` 未破旧底 0，但确认了中心为 5、与旧底中心相距 4 的新顶。主干直接由上延变下延，这个例子也已由 `decide` 检查。在同尾条件下仍需价格条件，前面的四根反例正是这一类。条件是覆盖原表的充分候选，不主张是任意长度下的最弱条件。

```lean
namespace Chan.Proofs.PenStateMachine
variable {P : Type _} [LinearOrder P]

def oneEvent091 (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (s : PenOnlineState) : Bool :=
  match (penPivots r bars tie).getLast?, (penPivots r (bars ++ [b]) tie).getLast? with
  | some f, some g =>
    let within := match s.dir, f.kind with
      | .up, .bottom => decide (f.extreme ≤ b.range.lo)
      | .down, .top => decide (b.range.hi ≤ f.extreme)
      | _, _ => true
    (f.center == g.center && (s.phase == .forming || within)) ||
      (s.phase == .forming && g.center + 1 == bars.length)
  | _, _ => false

variable (r : PenRule) (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)

theorem transition_allowed091
    (hfree : IsInclusionFree (bars ++ [b])) {s t : PenOnlineState}
    (hs : penOnlineState r bars tie = some s)
    (ht : penOnlineState r (bars ++ [b]) tie = some t)
    (hstep : oneEvent091 r tie bars b s = true) : allowed091 s t = true := by sorry

theorem transition_from_up_extending
    (hfree : IsInclusionFree (bars ++ [b])) {t : PenOnlineState}
    (hs : penOnlineState r bars tie = some ⟨.up,.extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t)
    (hstep : oneEvent091 r tie bars b ⟨.up,.extending⟩ = true) : t.dir = .up := by sorry

theorem transition_from_down_extending
    (hfree : IsInclusionFree (bars ++ [b])) {t : PenOnlineState}
    (hs : penOnlineState r bars tie = some ⟨.down,.extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t)
    (hstep : oneEvent091 r tie bars b ⟨.down,.extending⟩ = true) : t.dir = .down := by sorry

end Chan.Proofs.PenStateMachine
```

反例用普通 `decide` 通过。三条替换签名已过 Lean 4.36.0 类型检查，证明为待办。完整单文件为 [Handoff.lean](Handoff.lean)，展开后的三个完整类型见 [replacements.log](replacements.log)。

## 4. 实际转移表与带前提复验

前态在行、后态在列。上构 = (1,0)，上延 = (1,1)，下构 = (-1,0)，下延 = (-1,1)。每个非零格写「配置数；最短点价见证」，斜线前是历史，后面是追加的一根。见证一律是老笔、取早；价格串中每个数字是一根高低同价的合并 K 线。所有 12 个见证均在 [Experiments.lean](Experiments.lean) 用普通 `decide` 检查。最短性按本次枚举域比较全部更短长度。0 表示界内未见。

| 前态＼后态 | 上构 | 上延 | 下构 | 下延 |
|:--|:--|:--|:--|:--|
| 上构 | 10,911,702；1010/1 | 6,735,616；1010/2 | 0 | 6,119,050；2121/0 |
| 上延 | 9,477,184；101/0 | 3,119,670；101/2 | 0 | **6,475,410；212/0** |
| 下构 | 0 | 6,119,050；0101/2 | 10,911,702；1212/1 | 6,735,616；1212/0 |
| 下延 | 0 | **6,475,410；010/2** | 9,477,184；121/2 | 3,119,670；121/0 |

粗体两格为原表以外的边。总计 85,677,264 个前后有值配置，12,950,820 个落在这两格。加上 `oneEvent091` 后，上构、上延、下构、下延四行分别保留 23,766,368、12,596,854、23,766,368、12,596,854 个。**本界保留 72,726,444 个，违规 0 个；原表十个格子中的每一个输入都保留了。** [Recheck.lean](Recheck.lean) 将前态、后态、两尾是否同中心、新尾是否原末根、旧尾性质和新根是否突破旧极值逐项与主干重对，再调用原始 `allowed091` 和修订的 `oneEvent091`。112 个按这些量与规则配置分组的见证按各组输入个数加权，见 [guard.log](guard.log)。

**枚举范围与计数。** 取 Nat 价 0 至 4，包括全部 15 个 `lo ≤ hi` 的闭区间，不限于点价。第 i 根来源、低点和高点下标均为 i，即 `MergedBar.singleton ... i`。相邻根两端必须严格同涨或同跌，这等价于该域中的无包含。前缀长度 0 至 7，每次追加一根；追加后长度 1 至 8。规则取 `oldPenRule`、`newPenRule`，各配 `preferEarlier`、`preferLater`，四种都进入计数。连续单根来源令新老笔在这里都须中心距至少 4；规则标签仍分别执行，不能把两份读数解释成两份独立行情。

| 追加后长度 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|:--|--:|--:|--:|--:|--:|--:|--:|--:|
| 无包含序列 | 15 | 100 | 760 | 5,708 | 43,180 | 325,812 | 2,461,280 | 18,584,516 |

共 21,421,371 个非空序列，每条唯一分成「历史＋最后一根」。空列另外用于状态和首个追加前的计算。21,421,371 × 4 = 85,685,484 个追加配置；8,220 个前态为空，故不计入四乘四表。完整的分规则、分破平与空态计数见 [counts.log](counts.log)。

**穷举如何调用主干。** [enumerate.c.txt](enumerate.c.txt) 深度优先遍历每条合法序列，先为逐条调用去掉重复计算，再逐条累加转移次数。等价键含长度、每个分型的中心位置、性质、极值、假定以它收尾时的方向和阶段，以及候选间合法边的位图。八根以内中心只能是 1 至 6，两种规则的候选边只可能在 (1,5)、(1,6)、(2,6)。`penPivots` 的栈和修补只读取顺序、同类极值比较、这些合法边和破平取向，燃料由分型个数确定；在线状态再由所选尾端的对应读数确定。因此相同键上的状态与尾端位置不变。哈希表用完整键消除碰撞，不以哈希相等代替内容相等。[Oracle.lean](Oracle.lean) 对全部 11,728 个键的代表用主干扫描、两种 `ValidPenPair` 和每个候选的后缀极值重新构键并逐一比对，四种配置的尾端与状态直接调用主干 `penPivots` 和 `penOnlineState`，没有重写选笔器。第二遍使用这些读数给每条实际输入落格。全部[代表序列](evidence/representatives.txt)和[主干返回值](evidence/oracle-rows.txt)随报告交付。

## 5. 观察

* **与原文的对应。** 博文正本 091 第 28、30、32、34 行均在第 62 行正文分界前。第 28 行在「过程中。」处截断，不援引随后「（娇：…）」的行内注。第 28 行区分两个阶段，第 30 行约定编码，第 32 行说明四个有向状态，第 34 行给出六条不同状态之间的有向边。逐格检查 16 项，`allowed091` 恰好是这六条边加四条自环。自环是草稿明确加入的采样约定。没有状态的前缀不在转移命题内。
* **与主干定理的关系。** 在任务指定的两个模块中，12 条均无可直接引用的同签名或等价命题。`Chan.Proofs.PenInvariantsState.item7_penOnlineState_none_equiv` 的第三个等价式说明在线状态为空恰当且仅当没有局部分型。它与扫描三根窗口的追加保留性质合用可推出 `state_persists`，但它本身不比较前后两条历史；该推论甚至不需要无包含假设。另核 `Chan.Proofs.PenInvariantsState.penOnlineState_eq_none_iff_penPivots_eq_nil` 与 `Chan.Proofs.PenInvariantsState.penPivots_eq_nil_iff_scanLocalFractals_eq_nil`。`Chan.Proofs.PenInvariantsDual.inv2_penOnlineState_dual` 比较同一历史及其价格序对偶，不是一个追加定理；可复用其方向对称性，不重证该对偶定理。四个全名均经 [Existing.lean](Existing.lean) 的 `#check`，类型见 [existing.log](existing.log)。
* **前提与空洞性。** 编码域非空，每一状态都被现场行情取到；四种行前提各以百万计，连接表的十个允许格各有老笔取早见证。两个构造态行都有同向、反向延伸和保持三类后继，不是靠排除一切输入得到的。有限构造子命题和存在性命题各回答票面独立的一问。没有同题或空前提造成的删除理由。
* **扩展抽查。** 针对构造态两行，另用 [LongCheck.lean](LongCheck.lean) 以固定种子 20261207 直接调用主干。目标长度 9 至 28，自然数 5 至 12 档，额外加入最小跨度为零的规则与带区间条件的规则。若连续 100 次提议均无合法后继则提前截断，保留至少四根的序列。156,280 个输入配置中记录 30,330 次变向，未见构造直跳反向构造。该抽查不加进穷举分母，不代替一般证明。
* **复核入口。** [Finite.lean](Finite.lean) 检查四项有限域陈述。[probe-summary.log](probe-summary.log) 按名字列出 72 个单战术探针；[probes.log](probes.log) 保留所有失败原因，最后一条的 `aesop` 用尽默认心跳。代码、反例和签名只位于预研目录，不是入库证明。
