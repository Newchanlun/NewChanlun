from pathlib import Path
import re
p=Path('REPORT.md')
s=p.read_text()
body=[x for x in s.splitlines() if re.match(r'^\|\d+\|',x)]
assert len(body)==37
body.sort(key=lambda x:int(x.split('|')[1]))
body[8]=body[8].replace('直接引用 Chan.Proofs.RealEndpoints.priceDir?_mapEmb。','Chan.Proofs.RealEndpoints.priceDir?_mapEmb 同题但仅同宇宙。原稿允许 u、v 独立，不能直接引用，不应缩窄原稿。')
e=[list(map(int,l.split()[1:])) for l in Path('existence.log').read_text().splitlines() if l.startswith('存在')]
assert len(e)==5 and e[-1][-1]>0
body[36]=body[36].replace('3,596,859',f'{sum(r[1] for r in e):,}').replace('359,478',f'{sum(r[2] for r in e):,}')
p.write_text(s[:s.index('|1|')].rstrip()+'\n'+'\n'.join(body)+'\n')
with p.open('a') as o:
 o.write("""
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
""")
 o.write(Path('Witness.lean').read_text().strip()+'\n```\n')
 o.write("""
### 第 5 项：本票补两条端点接口

首条直接刻画 M5 的成核判定，越界与不足三段在两侧均失败；价格相等算成核。第二条刻画相邻离开段与回试段上的买、卖两种局部事件。回试段朝下时，整段最低点就是它的 zigEnd，共端保证离开段的高点也越过上沿；卖点对称，触核不算越核。四价、长度 0 至 4 的全部几何折线另跑了 4,458 次成核比较、18,760 次局部事件比较；后者每方向有 1,289 次事件为真。不能把局部 thirdBuyEvent、thirdSellEvent 直接换成正式 thirdAt，正式位置还要匹配覆盖、最早候选和 start+3 时间门。完整 window? 的延伸与 thirdAt 的定位留给 FM-20。本票给端点接口并列清交接，不把只证重叠写作已证完整事件。

### 第 7 项：纯形态保持与跨度顺序保持是两种结论

草稿实际是六条 withSource 定理：四条单段投影、两条列表保持。原稿的两个列表结论从满足前提出发写单向保持，与构造 AltSeq、Zigzag 的用途一致；要把它们作任意列表的双向判定接口，还须显式给出反向。六条可保留，但任意 f : Seg P → Span 没有保序条件，甚至可交换两段的来源次序，见 SourceOrder.lean 的内核例子；也不能仅凭 f 的类型给两次出现的完全相同的段赋不同跨度。列表先后位置与跨度数值的先后关系不是一回事。

建议用统一的自然数序嵌入 ρ 作重标：允许拉开跨度，不允许倒序或合并不同端点。给出 Pairwise 来源先后关系的双向保持，并给现成的 SameDirRange 接口。这样可直接用 Chan.Proofs.RealEndpoints.canSeedCenter_eq_of_sameDirRange 与 Chan.Proofs.RealEndpoints.window?_zZone_eq_of_sameDirRange 得到成核、窗口成功与几何输出不变，不必声称含来源记录的 Center 整体相等。计算跨度长度或间距的量不属于纯形态。

以下三条均在指定基线上通过签名类型检查。前两条另有上述 #eval；签名中的占位不作为证明。

```lean
""")
 o.write(Path('Suggestions.lean').read_text().strip()+'\n```\n')
 o.write("""
### 主干复用的边界

Reuse.lean 对两条可直接引用的定理用原签名实测：第 1 条引用 Chan.Proofs.DirectionReadersStructure.dir_flip_flip，第 8 条引用 Chan.Proofs.RealEndpoints.priceDir?_dualSeg。第 9 条 Chan.Proofs.RealEndpoints.priceDir?_mapEmb 的 P、Q 同为 Type u；旧定理对同宇宙版可直接应用，对原稿的 Type u、Type v 不可直接应用。保留跨宇宙签名，用 Chan.Proofs.InterfaceLaws.emb_lt_iff 对两次比较传递，或先泛化旧定理。第 30、31 条与 Chan.Proofs.CleanSplit 中的私有引理逐字同题，公共消费者不能当成已导出的 API。InterfaceLaws 的 dualSeg_inj、seg_mapEmb_inj 均只给单射；两个不变性章节中的种子与第三类事件定理讲价格换序或对偶，不等于本票的几何端点条件。SameLevelSearchLead 的首核存在、索引界与四段必有候选也不等于在指定三段窗口给出端点判据。
""")

