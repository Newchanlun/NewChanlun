# #2593 乙组非作者核验

草稿提交 `60640d4439e9c68c918840f6920332b8f30933b4`，SHA-256 为 `3a019aa8598febb0bae084c0cdfe60d56ec9a91b673efca0a159239b5ea78e4d`。按票面第 4 至 8 项与立项评论核对。指定基线 `c27f31d66244c15e1d5b1242970afff839edd47f` 的 formal_math 来自 GitHub 归档；用于主干比对的提交为 `cbad303db76b8496c8764e51ff1494ce2008c9f9`，十份相关源码逐字相同。`References.lean` 单独用 `#check` 验声明。仅 private 同题不当成公开接口。
 
OrbStack Linux，Lean 4.36.0。依赖金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 只读 bind 到任务内 `build/formal_math/.lake/packages`，见 mount.log。仅编译基线的 Chan/ChanTest 模块与任务草稿；Mathlib 取已编译产物。原文 37 条逐字过类型检查，证明占位警告见 draft.log。六种战术均在原草稿的导入上下文、同一辅助定义下对独立匿名目标试一次，不把候选定理当引理；只计实际消尽所有目标者。

## 逐条结论

列中“输入”是实际计算次数；“有效”是前提满足、实际看了结论的次数；有界检查不是普遍证明。存在命题另列见证数。直接引用、定义化简、私有同题与缺少覆盖分别记录，不混入四类阻断。

|号|陈述|票项|输入|有效|一步关目标|判定及语义|
|---:|---|---|---:|---:|---|---|
|1|`dir_flip_flip`|4|2|2|无|可冻结。两方向均非平凡。直接引用 Chan.Proofs.DirectionReadersStructure.dir_flip_flip。|
|2|`dir_flip_ne`|4|2|2|无|可冻结。两方向无不动点，私有 ChanTest.Fm10bParity.not_flip 为反向不等。|
|3|`dir_ne_iff_eq_flip`|4|4|4|无|可冻结。两方向的四对输入同时覆盖等与不等。私有 ChanTest.Fm10bParity.opposite 给出单向。|
|4|`span_join_comm`|4|9|9|无|可冻结。跨度包络端点取 min、max，对易。|
|5|`span_join_self`|4|3|3|无|可冻结。包络幂等，不是跨度相等的假设。|
|6|`span_join_covers`|4|9|9|无|可冻结。四个有向不等式均取到了等号和严格两种情况。|
|7|`dualSeg_dualSeg`|4|462|462|无|可冻结。对偶两次后经 embUndual 回到原类型，比较整段；Chan.Proofs.InterfaceLaws.dualSeg_inj 仅为单射。|
|8|`dualSeg_priceDir?`|4|462|462|无|可冻结。增、减、平端均有。直接引用 Chan.Proofs.RealEndpoints.priceDir?_dualSeg。|
|9|`seg_mapEmb_priceDir?`|4|1,320|1,320|无|可冻结。增、减、平端均有。Chan.Proofs.RealEndpoints.priceDir?_mapEmb 同题但仅同宇宙。原稿允许 u、v 独立，不能直接引用，不应缩窄原稿。|
|10|`seg_mapEmb_id`|4|462|462|rfl、aesop|可冻结。恒等映射比较全记录，是计算律。|
|11|`seg_mapEmb_comp`|4|2,790|2,790|rfl、aesop|可冻结。复合与依次换价比较全记录，含非恒等换价。|
|12|`seg_mapEmb_dualSeg`|4|1,320|1,320|rfl、aesop|可冻结。比较两条路径的反序段，来源与真实端价也参与相等。|
|13|`dualSeg_zigStart`|4|462|462|无|可冻结。翻转方向与调换区间上下界抵消；几何起点的底层值保留。|
|14|`dualSeg_zigEnd`|4|462|462|无|可冻结。同样保留几何终点，不把入口出口当极值。|
|15|`seg_mapEmb_zigStart`|4|1,320|1,320|无|可冻结。换价后的几何起点为旧起点的像。|
|16|`seg_mapEmb_zigEnd`|4|1,320|1,320|无|可冻结。换价后的几何终点为旧终点的像。|
|17|`altSeq_ext`|4|743,643|495,767|无|可冻结。组成序列的唯一数据为 items，交替证明无关；同表重新构造与不同表对照。|
|18|`dualAltSeq_length`|4|247,881|247,881|无|可冻结。可展开成 List.length_map；非空也可达。ChanTest.Closeout2320Regressions.w4_empty_direction 仅为空表。|
|19|`altSeq_mapEmb_length`|4|2,263,276|2,263,276|无|可冻结。可展开成 List.length_map，且返回值本身携带交替证明。|
|20|`dualAltSeq_dualAltSeq`|4|247,881|247,881|无|可冻结。比较整序列，覆盖空序列和非空两方向；表上逐段对合。|
|21|`altSeq_mapEmb_dualAltSeq`|4|2,263,276|2,263,276|无|可冻结。换价与对偶在整表上交换，返回对象不是长度投影。|
|22|`altSeq_adjacent_dir`|4|1,487,286|727,368|无|可冻结。相邻下标均存在才判，后继方向是前向的反向。List.isChain_iff_getElem 给出邻位关系。|
|23|`altSeq_dir_eq_iff_parity`|4|8,923,716|3,854,532|无|可冻结。两个有效下标可同、可逆序；同向和反向均有。私有 Chan.Proofs.DirectionReadersStructure.altSeq_dir_period 是位移版。|
|24|`withSource_dir`|7|1,386|1,386|rfl、aesop|可冻结。不同跨度的投影也相等；定义性，不空洞。|
|25|`withSource_range`|7|1,386|1,386|rfl、aesop|可冻结。整个值域保持，不只是是否重叠；定义性。|
|26|`withSource_priceDir?`|7|1,386|1,386|rfl、aesop|可冻结。保持真实端价的净方向，含平端 none。|
|27|`withSource_zig`|7|1,386|1,386|aesop|可冻结。同时保持几何起点与终点；不是段记录相等。|
|28|`withSource_alternating`|7|1,675,861|1,675,861|无|可冻结。改写保持已交替的列表；原文给单向保持，非交替的列表不是有效前提。|
|29|`withSource_joined`|7|216,961|216,961|无|可冻结。改写保持已共端的列表；没有交替前提，故也检查同向列表。原文为单向保持。|
|30|`zigStart_mem_range`|5、6|462|462|无|可冻结。上下界含等号，私有同题 Chan.Proofs.CleanSplit.zigStart_mem_range。|
|31|`zigEnd_mem_range`|5、6|462|462|无|可冻结。上下界含等号，私有同题 Chan.Proofs.CleanSplit.zigEnd_mem_range。|
|32|`zigzag_adjacent_overlaps`|5、6|497,946|241,404|无|可冻结。相邻几何共端给出实际公共价，不要求入口出口相等。|
|33|`zigzag_triple_bounds`|5、6|497,946|158,494|无|可冻结。比较上下界本身；公共交为空时也检验两条等式。|
|34|`zigzag_triple_overlaps_iff`|5、6|497,946|158,494|无|可冻结。有交、无交、只触一个价都出现；没有把同向三段误当输入。|
|35|`zigzag_triple_overlaps_iff_up`|5、6|497,946|79,247|无|可冻结。向上首段，p₀ ≤ p₃；等号属于有交。|
|36|`zigzag_triple_overlaps_iff_down`|5、6|497,946|79,247|无|可冻结。向下首段，p₃ ≤ p₀；不等方向正确。|
|37|`nonzigzag_endpoint_criterion_fails`|8|34,852,734|3,286,170|无|须改。原存在式有见证，但没有真实共端、非极值或实际第四端价的条件，无关跳空亦能过。属 (c)，不是对存在命题的否证。|

## 可冻结 36 条，须改 1 条，须删 0 条

原 37 条未见数学反例或无解前提。第 37 条有见证，但可以完全绕开票面要求，唯一阻断属 (c)。第 5、7 项还需补覆盖，不能把原来 36 条合格读成整张票已完成。没有缺单独文档串就虚设新的冻结条件。

### 检查边界与计数

* 单段实际枚举 Fin 1 至 Fin 4，每个非空闭值域、两个方向、每个界内入口价与出口价的有序对，以及跨度 [0,0]、[0,1]、[1,1]，共 462 段。平端、单点值域及与起笔方向相反的净方向均保留。换价对 1 ≤ k,l ≤ 4 枚举每个严格保序函数：按递增像列生成，共 26 个，k > l 没有此种函数。复合枚举所有可接的 f、g。
* 方向交替序列与折线分层穷举长度 0 至 4。Fin 1 至 Fin 4 全部方向及值域组合；Fin 2 另对全部界内端价和跨度作整列笛卡尔积，单长度 4 即 209,952 条完整记录序列。跨层可以重复，总计实际计算 247,881 条序列；枚举每个合法换价时为 2,263,276 组。对于只读方向、值域的几何命题，Fin 4 的代表已经穷尽所有可能取值。Weighted.lean 实际逐段核对每个代表的所有装饰并计数：长度 4 的 20,000 个交替代表对应 1,012,500,000 个完整输入，其中 492 个共端代表对应 84,490,452 个完整折线。此处是按字段分组的覆盖，不能当作实际另跑 10 亿次。
* 按原定义检查 zip/tail 中的 zigEnd = zigStart，不读取 entry 或 exit 来筛折线。i、j 各取 0 至 5，包含空表、短表、最后两个位置、越界和逆序下标。两个读取假设为真时，a、b、c 由 some 的唯一值决定，无须反复枚举不匹配段。实际查看 158,494 个有效三段窗口，其中公共交为单点 49,156 次、正宽 107,644 次、空交 1,694 次。上下两个方向各 79,247 个。上下界等式也检查了空交。
* 重写跨度时，四价上枚举不预设交替的全部方向与值域列表，再从每个满足前提的列表独立枚举各位置全部新跨度。这一枚举覆盖 f 在该表上的每种可能取值，还允许重复旧段在不同位置得到不同新跨度。第 28 条与第 29 条只给前提为真的满足数；后者含同向共端列表。
* 每条战术按 rfl、decide、simp、omega、grind、aesop 分别在新目标上跑，结束标记和失败回退分别记录。222 次中，rfl 独立关 6 条，aesop 独立关 7 条，其他四种均为 0 条，两个集合重叠。第 10、11、12、24、25、26 条为同一份数据的计算相等；第 27 条合取两次投影相等。不是不可达前提。未标同题的行，在锁定主干的项目命名和相关签名中未发现公开同题定理；这不是全库逻辑等价判定。

### 第 8 项：一个已有定理，一个必须换的见证

偶数块必须是非末块。底层交替且采用 .firstSegment 真实粗化时，直接引用 ChanTest.Fm10bParity.O1。它给“上层方向交替 ↔ 所有非末块为奇长”，用正向蕴含取逆否即可。UseO1.lean 已对指定非末偶块完成实际应用。末块偶长不推出失交替。Chan.Proofs.DirectionReadersStructure.tower_open_close_iff_odd 给的是单块起笔与收笔相等的条件；tower_seam_alternates 给的是前块收笔与后块起笔的关系，不是相邻两块的起笔关系。

第二个反例必须区分三种价格：入口/出口是记录的端价，zigStart/zigEnd 是方向选出的极值，range 是整段值域。原式只比较 a.range.lo 和 c.range.hi。下面第一个 example 的三个单点段全无内部端价，两处还都跳空，却满足原式的所有数据条件。这个例子否定的是原式的筛选力，不是原存在式本身。

改为四个真正相接且涨跌交替的端价 2→3→0→1，值域 [1,3]、[0,4]、[0,1]。实价拼得上，但首段几何终点为 3、中段几何起点为 4，不是 Zigzag。第一端价 2 在段内，第四端价 1 低于 2，而三段在 1 相交。应把文档串也改成这个漏报方向。反过来，在真实共端且净价上、下、上的条件下，前两段及后两段各有公共端价，中段向下又给出 c.range.lo ≤ a.range.hi；若再有 a.range.lo ≤ c.range.hi，则首末两段亦重叠，三个闭区间两两重叠必有公共交。所以不应给原来那个误报方向硬加这组前提。

Fin 1 至 Fin 5 共 34,852,734 组指定起向的完整三段输入；3,286,170 组满足原存在式的见证条件，没有一组同时具备上述真实折返。按改后签名筛，Fin 4 及以下为 0，Fin 5 有 918 组（含不同跨度）。Fin 4 中另有 162 组在去掉“不是几何折线”后成立，正好说明非极值入口本身并不排除正式 Zigzag。以下具体 Nat 见证经过内核 decide，无占位。

```lean
import Chan.Defs.Alt.Zigzag
import Chan.Defs.Order.IntervalAlg
open Chan.Defs.Order Chan.Defs.Alt
namespace FM15BReview
def step (d : Dir) (l h x y : Nat)
    (hx : l ≤ x ∧ x ≤ h := by decide) (hy : l ≤ y ∧ y ≤ h := by decide) : Seg Nat :=
  ⟨d, ⟨l, h, hx.1.trans hx.2⟩, ⟨0, 0, by decide⟩, x, y, hx, hy⟩

-- 原式可以靠三个单点段满足。真实端点全是极值，两个接缝均断开。
example :
    let a := step .up 0 0 0 0
    let b := step .down 1 1 1 1
    let c := step .up 0 0 0 0
    a.range.lo ≤ c.range.hi ∧ ¬ overlapsList a.range [b.range, c.range] ∧
    a.exit ≠ b.entry ∧ b.exit ≠ c.entry ∧ a.entry = a.range.lo ∧ c.exit = c.range.hi ∧
    [a,b,c].IsChain (fun x y => x.dir ≠ y.dir) := by decide

theorem nonzigzag_endpoint_criterion_fails :
    ∃ (s : AltSeq Nat) (a b c : Seg Nat),
      s.items = [a,b,c] ∧ a.dir = .up ∧
      a.exit = b.entry ∧ b.exit = c.entry ∧
      a.entry < a.exit ∧ b.exit < b.entry ∧ c.entry < c.exit ∧
      a.range.lo < a.entry ∧ a.entry < a.range.hi ∧
      (a.zigEnd ≠ b.zigStart ∨ b.zigEnd ≠ c.zigStart) ∧
      overlapsList a.range [b.range,c.range] ∧ c.exit < a.entry := by
  let a := step .up 1 3 2 3
  let b := step .down 0 4 3 0
  let c := step .up 0 1 0 1
  exact ⟨⟨[a,b,c], by decide⟩, a, b, c, by decide⟩
end FM15BReview
```

### 第 5 项：本票补两条端点接口

首条直接刻画 M5 的成核判定，越界与不足三段在两侧均失败；价格相等算成核。第二条刻画相邻离开段与回试段上的买、卖两种局部事件。回试段朝下时，整段最低点就是它的 zigEnd，共端保证离开段的高点也越过上沿；卖点对称，触核不算越核。四价、长度 0 至 4 的全部几何折线另跑了 4,458 次成核比较、18,760 次局部事件比较；后者每方向有 1,289 次事件为真。不能把局部 thirdBuyEvent、thirdSellEvent 直接换成正式 thirdAt，正式位置还要匹配覆盖、最早候选和 start+3 时间门。完整 window? 的延伸与 thirdAt 的定位留给 FM-20。本票给端点接口并列清交接，不把只证重叠写作已证完整事件。

### 第 7 项：纯形态保持与跨度顺序保持是两种结论

草稿实际是六条 withSource 定理：四条单段投影、两条列表保持。原稿的两个列表结论从满足前提出发写单向保持，与构造 AltSeq、Zigzag 的用途一致；要把它们作任意列表的双向判定接口，还须显式给出反向。六条可保留，但任意 f : Seg P → Span 没有保序条件，甚至可交换两段的来源次序，见 SourceOrder.lean 的内核例子；也不能仅凭 f 的类型给两次出现的完全相同的段赋不同跨度。列表先后位置与跨度数值的先后关系不是一回事。

建议用统一的自然数序嵌入 ρ 作重标：允许拉开跨度，不允许倒序或合并不同端点。给出 Pairwise 来源先后关系的双向保持，并给现成的 SameDirRange 接口。这样可直接用 Chan.Proofs.RealEndpoints.canSeedCenter_eq_of_sameDirRange 与 Chan.Proofs.RealEndpoints.window?_zZone_eq_of_sameDirRange 得到成核、窗口成功与几何输出不变，不必声称含来源记录的 Center 整体相等。计算跨度长度或间距的量不属于纯形态。

以下三条均在指定基线上通过签名类型检查。前两条另有上述 #eval；签名中的占位不作为证明。

```lean
import Fm15BStmts
import Chan.Defs.Center.Center
import Chan.Proofs.RealEndpoints
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt
open Chan.Proofs.AltBasics (Seg.withSource)
namespace FM15BReview
variable {P : Type _} [LinearOrder P]

theorem zigzag_canSeed_iff (z : Zigzag P) (i : Nat) :
    Center.CanSeedCenter z.toAltSeq.items i = true ↔
      ∃ a c : Seg P, z.val.items[i]? = some a ∧ z.val.items[i+2]? = some c ∧
        (if a.dir = .up then a.zigStart ≤ c.zigEnd else c.zigEnd ≤ a.zigStart) := by sorry

theorem zigzag_thirdEvent_iff (z : Zigzag P) (w : Center P) {i : Nat} {a b : Seg P}
    (ha : z.toAltSeq.items[i]? = some a) (hb : z.toAltSeq.items[i+1]? = some b) :
    (w.thirdBuyEvent a b ↔ b.dir = .down ∧ w.core.hi < b.zigEnd) ∧
    (w.thirdSellEvent a b ↔ b.dir = .up ∧ b.zigEnd < w.core.lo) := by sorry

theorem reindex_source_chronology_and_shape (xs : List (Seg P)) (ρ : Nat ↪o Nat) :
    let ys := xs.map (fun s => Chan.Proofs.AltBasics.Seg.withSource s
      ⟨ρ s.source.first, ρ s.source.last, ρ.monotone s.source.ordered⟩)
    (ys.Pairwise (fun a b => a.source.last ≤ b.source.first) ↔
     xs.Pairwise (fun a b => a.source.last ≤ b.source.first)) ∧
    Chan.Proofs.RealEndpoints.SameDirRange ys xs := by sorry
end FM15BReview
```

### 主干复用的边界

Reuse.lean 对两条可直接引用的定理用原签名实测：第 1 条引用 Chan.Proofs.DirectionReadersStructure.dir_flip_flip，第 8 条引用 Chan.Proofs.RealEndpoints.priceDir?_dualSeg。第 9 条 Chan.Proofs.RealEndpoints.priceDir?_mapEmb 的 P、Q 同为 Type u；旧定理对同宇宙版可直接应用，对原稿的 Type u、Type v 不可直接应用。保留跨宇宙签名，用 Chan.Proofs.InterfaceLaws.emb_lt_iff 对两次比较传递，或先泛化旧定理。第 30、31 条与 Chan.Proofs.CleanSplit 中的私有引理逐字同题，公共消费者不能当成已导出的 API。InterfaceLaws 的 dualSeg_inj、seg_mapEmb_inj 均只给单射；两个不变性章节中的种子与第三类事件定理讲价格换序或对偶，不等于本票的几何端点条件。SameLevelSearchLead 的首核存在、索引界与四段必有候选也不等于在指定三段窗口给出端点判据。

第 4 项的相邻反向保持也可直接把 altSeq_adjacent_dir 用在 dualAltSeq s 与 AltSeq.mapEmb f s 上；两者的返回类型本就携带交替证明。

收尾已卸载依赖挂载，见 unmount.log。
