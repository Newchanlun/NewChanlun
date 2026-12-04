# FM-33 首笔与确认笔并入：独立审计

**可以接受 B3 和 B3_ties。** 两者在底本预先写定的命题上完成了证明。强版允许并列；没有靠过滤已确认段、改写“前缀”或减少递归步数过关。最有区分力的见证是：输入由 15 笔变成 16 笔时，第三次递归的余列真的回缩了，但已有三条完整段记录一条没变。反过来，去掉单侧几何，即使全部起价互异，已确认的第二段也能消失。

**两个文字阻断项**：一是不能把“并列笔原样留下”解释成最终必然保留该原笔；二是作者对有理数实例“内核无法归约”的解释有直接反例。二者均不推翻 R2、R8 或 R9。86 是七模块当前公开定理数，不是新增定理数。

## R1–R11 判定

| 主张 | 结论 | 独立证据与准确范围 |
|---|---|---|
| R1 | **支持但须加限定** | [Absorb.lean:17–46](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/Absorb.lean:17)；[cases.log:7–8](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/cases.log:7)。扫描到并列反向笔时永不命中；包住（含等端）就更新，不包住就不更新。最后仅保留最后并入位置之后的原笔；此前跳过的笔仍可能消失。 |
| R2 | **支持** | [AbsorbProof.lean:342–366](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/AbsorbProof.lean:342)。初始下标 1；仅需共端链、首笔反向、闭式命中。两次取笔都是同一显式的 `some t`，不是两边越界同为 `none`。 |
| R3 | **支持** | [AbsorbRegression.lean:32–61](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanTest/AbsorbRegression.lean:32)；[cases.log:9–10](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/cases.log:9)。两例均为分界 3、命中 4、净删 2，同一原笔在新下标 2；分别为 2→0、32→20（8→5 的四倍）。真实解析例还认证了 43 根点 K 线和全部 10 笔。 |
| R4 | **支持** | [AbsorbProof.lean:342–349](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/AbsorbProof.lean:342)、395–401、485–491。两个 `noTie` 都只管到命中笔（含该笔）；逆向仍要求给定的 `c` 满足 `reduce = some c` 及约化主线命中。存在引理独立成立。 |
| R5 | **支持但须加限定** | [AbsorbRegression.lean:10–23](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanTest/AbsorbRegression.lean:10)、78–83、104–139；[cases.log:12–13](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/cases.log:12)。按题给顶点插值得到点 K 线，再用实际解析器。内核定理用整体乘 4 的整数实例，明确写 `drop 3`；赢家确为 3 由另行求值得到。不是历史行情原始 K 线的鉴定。 |
| R6 | **支持** | [AbsorbProof.lean:561–564](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/AbsorbProof.lean:561)、786–789、816–819；[AbsorbBProof.lean:100–106](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/AbsorbBProof.lean:100)；[AbsorbRegression.lean:63–76](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanTest/AbsorbRegression.lean:63)。四条均无 `noTie`；A2/A3/B1 仍有单向几何，A4 无几何要求。旧反例实测两次净删 2、0，止价两次都是 6。 |
| R7 | **支持** | [AbsorbProof.lean:885–889](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/AbsorbProof.lean:885)；[AbsorbBProof.lean:141–145](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/AbsorbBProof.lean:141)；[AbsorbBWitness.lean:18–24](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanTest/AbsorbBWitness.lean:18)；[AbsorbBoundary.lean:23–27](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanTest/AbsorbBoundary.lean:23)。五条声明对底本相同，均由源码重编；引用的吸收运算取新语义。 |
| R8 | **支持** | [AbsorbBStable.lean:590–614](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/AbsorbBStable.lean:590)；[cases.log:18–21](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/cases.log:18)。只需所列三前提；`starts` 是全列每笔的起价，不含专门追加的最后一个终价。 |
| R9 | **支持** | [AbsorbBStableTies.lean:816–860](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/AbsorbBStableTies.lean:816)；[cases.log:22–31](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/cases.log:22)。无全局或局部无并列条件；价格类型及线序实例与 B3 相同。保护已确认的完整 Row，不保护开放段或约化余列本身。 |
| R10 | **支持** | [AbsorbEval.lean:31–42](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanTest/AbsorbEval.lean:31)；[AbsorbBEval.lean:7–11](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanTest/AbsorbBEval.lean:7)；[cases.log:13–17](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/cases.log:13)；[summary.log:20–21](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/summary.log:20)。两版分别重跑，十行输出逐字节不变，五条顶点列逐项吻合。 |
| R11 | **支持但须加限定** | [build-status:1–2](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/build-status:1)；[summary.log:17–21](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/summary.log:17)；[inventory.log:1–16](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/inventory.log:1)；[Axioms.log:1–86](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/Axioms.log:1)。两次分别删产物，构建均零警告，27 个定义文件同字节。86 指七个目标模块；相对底本是 37 个新增公开名、8 个同名改陈述、41 个同名同陈述，不是新证了 86 个新命题。 |

## 封闭检查清单

### 1　定义体：唯一改过的既有模型定义是 mark

逐文件结果见 [files.diff:1–12](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/files.diff:1)，完整补丁 [tree.diff](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/tree.diff)；含树外脚本、草稿、生成日志的目录差异见 [whole-files.diff:1–35](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/whole-files.diff:1)。默认构建中，8 个文件修改、4 个新增。具体为：

- [Absorb.lean:17–25](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/Absorb.lean:17) 是唯一改动的既有定义体。与底本只跳过所有并列笔不同，新版遇内包并列笔推进 `last` 并更新价格基准；遇外包并列笔二者都不动。此处的“外包”指终点严格越过当前基准，不靠两个未检查的端点另作分类。非并列的严格击穿才停。相等时并入，但价格不变。源码上 `reduce` 等未改；它们调用新的 `mark`，**输出可以改变**，A4 的旧反例因此消失。新定理不能倒推为旧模型的定理。
- **原样保留**：[Absorb.lean:10–14](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/Absorb.lean:10)、28–46 的 `splice?`、`Cut`、`Cut.apply`、`cutAt`、`reduce`；[Absorb.lean:49–106](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/Absorb.lean:49) 的 `breakPure/Row/Win/sizes/atTime/winner/openRow/walk/trace`；[AbsorbB.lean:8–47](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/AbsorbB.lean:8) 的 `sweep/edit/reduceB/shift/rowAt/walkB/traceB`；[AbsorbProof.lean:598–601](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/AbsorbProof.lean:598)、848 的 `pushPens/confirmedRows`；[Scans.lean:49–64](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/Scans.lean:49) 的 `mainIdx/fracIdx`；[Compare.lean:32–33](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/Compare.lean:32) 的 `noTie`；[Closed.lean:13–14](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/Closed.lean:13)、31–34 的 `fits/geometry/links`；[AbsorbBStable.lean:112–120](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/AbsorbBStable.lean:112)、207 的 `anchored/starts`。两版仍然在无缺口分支才实施并入；有缺口时保留原笔。M4b 在 `k-c.extra` 处开始第二次收缩，传入链保证隔一笔为同方向。
- **新增而非替换**：[AbsorbProof.lean:85–87](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/AbsorbProof.lean:85) 的辅助谓词 `skips`，只用于证明未并入的中间段；[AbsorbBWitness.lean:37](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanTest/AbsorbBWitness.lean:37) 的 `tiedPathOut` 使新的 L1 见证可复现，旧数据 `tiedPath` 未删，分别可见 4→3 和 8→7 的回缩（:30–45）。[AbsorbRegression.lean:12–38](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanTest/AbsorbRegression.lean:12) 的 `rawBarsInt/pensOfInt/penSummary/expectedSummary/winInfo`，:41–79 的 `a5Min/a5Real/a5RealChain/a4Old/reduceTwice/upper79`，:85–114 的私有 `isLinksChain/isNoTie/upper79_check` 都是测试定义。AbsorbBProof、AbsorbBStable、AbsorbBStableTies 的其余变化是证明或定理，ByTime、AbsorbEval、Position 和两个桥接模块的变化见第 9 项。
- 构建外 Lean 草稿：底本 [B3Targets.lean:8–14](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-b/drafts/B3Targets.lean:8) 的两个目标谓词、[LowerRaw.lean:4–11](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-b/drafts/LowerRaw.lean:4) 的 `actualEdges` 不再随 c 提供；新 [SearchB3Ties.lean:6–159](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/drafts/SearchB3Ties.lean:6) 定义 `isPrefix/checkAllPrefixes/goExh/searchExhaustive/searchRandom/searchTargeted/main`，[RatSanity.lean:5](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/drafts/RatSanity.lean:5) 起是求值，CheckAxioms 的变化是打印清单。这些草稿不被候选模型导入；独立搜索未调用它们。底本独有的 tmp/write-report.py 是生成文字报告的脚本；run 的变化是目录/环境包装，不是笔列定义。
- **不是靠空表过关**：`winner` 按输入前缀的先后顺序找首个赢家，同刻按块长从小到大；有赢家就输出含确认下标的 Row 并解析约化余列。无赢家时仅可能产出开放行；`confirmedRows` 只过滤确认下标，未投影字段。每个赢家消耗至少 3 笔，后续两种收缩都不增加笔数，输入长度给的 fuel 足够。空输入、短输入确会得到空确认表；多段证据见第 3、4 项。
- **阻断 1（仅限最终保留读法）**：共端且几何正确的后缀 `[0,2,0,3,1,2,1,3]`，首笔 0→2，反向笔 0→3 并列且越过基准 2。该步确实未选它；后面的 1→2 以等端被并入，于是 `extra=4`，最终只剩 `0→2,2→1,1→3`。前接 `5,1,3` 也在实际无缺口分界复现（[cases.log:7–8](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/cases.log:7)）。这符合题面“接最后一根被并入笔之后的原笔”，不符合“所有被跳过的并列笔都永久留下”。建议写“本步跳过、不更新 L；是否保留由最后一次并入位置决定”。

### 2　强弱关系：同一结论，确实仅差 Nodup

旧版 [B3Targets.lean:8–14](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-b/drafts/B3Targets.lean:8) 已写定两个目标。强版文件只导入弱版，顶层只声明价格类型与线序（[AbsorbBStableTies.lean:1–5](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/AbsorbBStableTies.lean:1)）；实际 elaborator 打印的全签名和直接应用检查见 [cases.log:18–31](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/cases.log:18)。把 `B3_ties ps k start ch hg` 放到 B3 所需的结论位置，即使不使用 `nd` 也通过。现存 B3 **源码不是**这样的一行推论：先用 `anchored_of_good` 再用 `stable_of_anchored`（[AbsorbBStable.lean:590–614](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/AbsorbBStable.lean:590)）。保留它交付底本预列的第一项目标，也保留了“无重复→递归锚定”的独立结果；对只需稳定性的调用方，推荐直接用强版。

强版证明的关键区分是 **余列是否被改写**。若约化余列仍为前缀且坐标偏移一致，就递归；若被覆写，就在赢家导出的具体前提下证明旧余列没有下一名赢家，故没有已确认的下一行可以撤销（[AbsorbBStableTies.lean:254–265](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/AbsorbBStableTies.lean:254)、469–487、816–860）。它并不假设所有中间笔列都保持前缀。

### 3　非空虚见证：两条旧记录、三条新记录，另有实际回缩

设顶点列 **W** = `[9,5,8,4,12,5,9,7,11,4,6,1,8,3,10,6,9]`，**U** 把 W 的第 i 个价格改为 `100*W[i]+i`（i 从 0 算）。两条链都用实际 Pen 对象比较，不以端点摘要代替相等性。构造与检查见 [Cases.lean:15–59](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/tmp/Cases.lean:15)，结果见 [cases.log:1–6](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/cases.log:1)。

| 定理 | 代入与结果 |
|---|---|
| C1 | W 的首段赢家大小 3；取 `drop 3 = f::xs`、`d=.down`。共端、首笔反向，`k=4, extra=2`，同一个 7→11 从原下标 4 到新下标 2。另有命中前就并列、严格不等的多段见证，见下。 |
| A1_forward | 同一 W、同一分界。到第 4 下标前缀的 `noTie` 成立；约化主线实得 `some 2`，不是只有布尔“命中”。 |
| A1_reverse | 同一 W、取实际返回的 `c` 和 `j=2`。`reduce=some c`、`noTie(take (2+2))` 和主线命中全部成立；逆向给出原下标 4、同一个 7→11。 |
| B3 | U 的 `links=true`、两个几何均真、`starts.Nodup=true`。取 `k=11,start=0`，旧两行 `0→3,3→8` 是新三行（再加 `8→11`）的严格前缀。 |
| B3_ties | W 与 U 有相同的上述三行与严格前缀，但 W 的 `starts.Nodup=false`，分界后的反向笔亦有同起价。 |

在 W 和 U 上，从 15 笔延至 16 笔时已有**三行**确认。第三层约化余列由原顶点边 `11→12,12→13,13→14,14→15` 改成 `11→12,12→13,13→16`；完整 Row 逐项仍为前缀。更强的并列见证见 [tied-case.log:1–2](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/tied-case.log:1)：其第一处分界在命中**之前**已有外包并列，`k=4,extra=0`，确有 `extra+2<k`，A1 的两个局部无并列检查均假；仍有四条确认记录，且 27→28 笔时，三条旧记录在实际回缩下保住了。

### 4　独立反例搜索：在声明域内 M4a、M4b 均未发现反例

独立 Lean `#eval`，直接调用候选 `trace/traceB/confirmedRows`，对整个 Row 列做前缀判断。每步价格严格上、下交替（允许非相邻顶点并列），首笔两个方向都枚举；价位表经 [ClosedFixtures.lean:6–30](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanTest/ClosedFixtures.lean:6) 的交替分型和 `connectPivots` 直接成笔。不以几何条件丢弃任何合法输入：端点依方向递进使两向几何自动成立，还逐链核对实际两向几何、方向、价位与共端。

主口径是**笔数**。0–4、4–11 笔共有 **1,234,922** 条；起点 0 对每条链的每个前缀（含空和全长）逐项比较，**每模型 14,164,064 次，均 0 错**。1,234,922 条中，M4b 有 12,382 条至少两段确认，M4a 有 24,136 条。每个深度的链数还用独立的升降序列计数递推核过。为免“长度”指顶点数，另含 3 笔：4–11 **个顶点**共 428,884 条，亦 0 错。数据及两个长度口径见 [summary.log:1–13](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/summary.log:1)。

随机价位 0–6、12–20 笔，每种长度取 2,300 条不同链，共 **20,700** 条，M4b 有 2,698 条至少两段确认；另测 11 笔，使 12–20 个顶点口径同样有 20,700 条。固定种子，按长度去重；先测起点 0 和一个非零起点（每模型、每一类起点 351,900 次），再补其余起点。枚举器、比较与随机生成见 [Enum.lean:28–135](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/tmp/Enum.lean:28)、[AllStarts.lean:12–95](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/tmp/AllStarts.lean:12)；合计所有起点及前缀，每模型在穷举上比较 **163,446,180** 次、在 12–20 笔随机链上比较 **6,120,300** 次，两模型的违规数均为 0。汇总见 [all-starts.log](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/all-starts.log)。起点大于整链长时，两端定义即为空。

### 5　双向 geometry：真实解析器自动满足，两侧都不能任删

两树的 Closed.lean 全文件字节相同，`geometry` 都在 [Closed.lean:13–14](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/Closed.lean:13)、31–34：对方向反于 d 的笔，检查区间近、远端对应起、止价。另一棵树的 [ParsePens.lean:251–260](/Volumes/AgentStorage/fm/tmp/fm33-pre-parsepens/NEW4/ChanExplore/ParsePens.lean:251) 证明任一笔规则、合并 K 线列及并列策略下，解析结果共端且两向几何均成立。我用候选环境直接重编了**原样**的该文件（[parsepens.log:16](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/parsepens.log:16)），本树默认构建没有导入它。由此可用于一条解析出来的**笔列及其取前缀**；没有比较向原始 K 线增加数据后两次独立解析的输出。

**两个方向都有独立反例**，甚至起价全异；详见 [GeomFinal.lean:6–16](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/tmp/GeomFinal.lean:6)、28–46 与 [geom-final.log:1–4](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/geom-final.log:1)。这里刻意让部分笔的实际价差违背其分型方向，同时保持 `links`。首笔标签须按给定方向构造，不可重新按价格修正：

- 首笔标下，`[16,2,10,0,15,14,4,3,13,9,12,1,7,5,11,8,6]`。共端、起价互异，`geometry .up=true, .down=false`。14 笔前缀有 `(0,3,some 10),(3,8,some 5)`；16 笔全列只余第一行。
- 首笔标上，`[1,15,7,17,2,3,13,14,4,8,5,16,10,12,6,9,11]`。只破坏 `.up` 几何，得到相同撤销。含并列版本也有同样结果（[geom-final.log:1–2](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/geom-final.log:1)）。

所以双向几何不是为了过证明而多加的装饰：B3 和 B3_ties **任删一侧的一般化命题都为假**。该反例不在第 4 项的严格交替价格域。

### 6　C1 的界：180,014 次严格，未丢失一根确认笔

每条 4–11 笔整链作一次候选后缀，取 `d=f.dir.flip`、初始下标 1；不重复计入它的所有起点。共 **399,312** 次 `fracIdx` 命中，`c.extra+2>k` **0** 次，约化后所取非同一原笔 **0** 次，`c.extra+2<k` **180,014** 次（[summary.log:1–13](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/summary.log:1)）。最短严格例均为 5 笔：`[0,1,0,2,1,2]`、`[0,1,0,2,1,3]`；都首笔向上，`k=4,extra=0`。并列的 0→2 超过基准 1，留在首笔与真正命中之间。因此不能把 C1 的 ≤ 普遍加强为 =，也不能把“保住同一笔”偷换成“总在第三笔”。

### 7　两例回归、上图定理及五组原始管线

候选拷贝直接重编 [AbsorbRegression.lean:40–83](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanTest/AbsorbRegression.lean:40)、118–139；作者的两条吞笔断言均用普通 `by decide`，实测原/新下标的 Pen 是非空且相等。上图 `lesson79_upper_A1` 由内核检查的具体前提和 `A1_forward` 得出；无须假定整条无并列。输入由 47 根插值点 K 线进入 `klineNormalize ⟨.up⟩ → parsePens oldPenRule`。下面是从实际解析出的笔读回的顶点，不是回显输入（[cases.log:9–17](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/cases.log:9)）：

| 输入 | 实际顶点 | M4a | M4b |
|---|---|---|---|
| 上图 | 9,5,8,4,12,5,9,7,11,4,6,1 | 常规三行 | 常规三行 |
| 下图 | 11,3,6,2,10,3,7,5,9,6,8,1 | 常规三行 | 0→3 已确认，3→10 开放 |
| 下图改 | 11,3,6,2,10,3,7,5,9,4,8,1 | 常规三行 | 常规三行 |
| 去并列甲 | 9,5,8,4,12,6,9,7,11,3,6,1 | 常规三行 | 常规三行 |
| 去并列乙 | 18,10,16,8,24,11,18,14,22,9,12,2 | 常规三行 | 常规三行 |

常规三行：0→3、3→8 已确认，8→11 开放。上轮审计标出的 A1、A4、A5、A6 限制分别在本文第 3、7、1、8–9 项复核（[上轮审计](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit2/AUDIT.md:38)）。候选和底本在各自拷贝重跑；不仅端点一致，确认下标、约化段笔数等输出也逐字节相同（[summary.log:20–21](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/summary.log:20)）。

**阻断 2（作者给 R5 的技术理由，不是否定 R5）**：作者 [REPORT.md:254](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/REPORT.md:254) 说有理数线序导致 `decide` 无法由内核归约。普通 `by decide` 在整组管线的长度检查确实卡住，但同一个有理数测试输入，`by decide +kernel` 核验了笔数 11、命中 4、净删 2、局部无并列/全局有并列、主线命中 2 及取回同一非空原笔：[RatFacts.lean:6–19](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/tmp/RatFacts.lean:6)、[rat-facts.log:1–2](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/rat-facts.log:1)。这个审计用布尔断言也经内核检查并打印了公理，仅含标准三项。整数放大版有效；“必须放大，因为内核不能算”不成立。

### 8　构建、公理、源码卫生与定义原件

两次构建**各自**删去审计拷贝中探索、测试模块的 Lean/IR 产物及根模块产物，而非先编一次、再以热缓存过 `--wfail`。均成功，3,688 jobs、0 warnings；32 个子模块从源码重编（不含顶层根模块的计数）。见 [cold.sh:4–11](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/cold.sh:4)、[build-status:1–2](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/build-status:1)、[summary.log:17–19](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/summary.log:17)。

对候选全部项目 Lean 源码及草稿（不扫外部依赖与二进制）的精确关键词检查：`sorry, admit, axiom, native_decide, unsafe, implemented_by, extern, opaque, ofReduceBool, trustCompiler, decide +kernel` 均 0；`partial` **1**，在未改的 [StabilityEval.lean:95](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanTest/StabilityEval.lean:95)，纯搜索枚举，不在这 86 条定理的证明中（[scan.log:1](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/scan.log:1)）。`#print axioms` 的复数命令不作公理声明；报告内对这些词的引述亦不作源码。审计探针自己所用的 `decide +kernel` 位于 [RatKernel.lean:5](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/tmp/RatKernel.lean:5) 与 [RatFacts.lean:17](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/tmp/RatFacts.lean:17)，不在受审树。

独立从七模块的公开声明生成打印清单，不从作者日志抄名，逐条核对后与其 AXIOMS.log 的名字、顺序和公理集合均相同（[author-crosscheck.log:1–5](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/author-crosscheck.log:1)）。计数依次为 **30、10、24、6、3、6、7**；实打 86 条，10 条仅 `propext`，40 条用 `propext, Quot.sound`，36 条用三项全体，无第四项（[Axioms.log:1–86](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/Axioms.log:1)、[summary.log:17](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/summary.log:17)）。底本已有 52 个公开名，3 个被移除；剩余 49 个中 41 个陈述不变、8 个改陈述，再加 37 个新名字得 86。整个 NEW4 单单行首 `theorem` 就有 171 处；“86”不是整树定理总数。27 个 Chan/Defs 文件按相对路径重算 SHA-256，清单和逐文件直接字节比较均通过（[inventory.log:13–16](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/inventory.log:13)；[原件清单](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/reference.sha256)、[候选清单](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/candidate.sha256)）。

### 9　警告消除方式：两个导入桥，一个真实的 simp 修正

底本由非 `module` 文件直接导入 Mathlib；候选在 [ListInfix.lean:1–3](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/ListInfix.lean:1) 与 [RatOrder.lean:1–3](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanTest/RatOrder.lean:1) 分别仅写 `module`、`public import Mathlib.Data.List.Infix` / `Mathlib.Algebra.Order.Ring.Rat`。[ByTime.lean:1–2](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/ByTime.lean:1)、[AbsorbEval.lean:1–3](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanTest/AbsorbEval.lean:1) 改从桥导入；旧调用者没有整体迁移到 module 系统。[Position.lean:70](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/Position.lean:70) 去掉未使用的 `ite_false`。未关 linter、未删构建目标，[lakefile.toml:3–8](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/lakefile.toml:3)、19–22、32–34 原封不动；新增测试的 `maxRecDepth/maxHeartbeats`（[AbsorbRegression.lean:7–8](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanTest/AbsorbRegression.lean:7)）只是资源限额。严格构建实际包含两个桥、旧调用者和新增证明（[build-wfail.log:16–17](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/build-wfail.log:16)、59、99、107、173–184）。

### 10　A3：相等的是区间，不是合法笔认证

[AbsorbProof.lean:598–601](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/ChanExplore/AbsorbProof.lean:598)、786–813 直接折叠生产 pushFeature（[Segment.lean:65–73](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/Chan/Defs/Base/Segment.lean:65)），得到单个特征元素，结论只比较 `n.range = c.head.range`，不比较来源跨度，更不产生 `ValidPenPair`。在上图原始合并 K 线上，原首笔 4→12 合法；合成 4→9 虽与特征区间相等，中间实际达到 12，违反 [Pen.lean:43–52](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/NEW4/Chan/Defs/Base/Pen.lean:43) 的包络条件。四倍整数实测 `pushFeatureRanges=[(16,36)]`、中间最高 48、`validF=true, validCut=false`（[cases.log:12](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/cases.log:12)）。**合成笔不保证合法**并不等于每次合成都非法。作者 [REPORT.md:127–130](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-c/REPORT.md:127) 在 A3 本身没有越称。

## 复现命令、边界与未覆盖

以下命令从本审计目录执行；[run](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/run) 将 Lake 固定在独立拷贝，禁止写受审及依赖树。开工 `date -u; df -h /Volumes/AgentStorage` 为 UTC 00:12、可用 71 GiB；仅在独立克隆中构建，未调用受审目录的写入脚本；收尾 `date -u` 为 00:30 UTC 左右，`du -sh` 为 144 MiB。

| 实际运行 | 结果 |
|---|---|
| `diff -ruN -x .lake <b>/NEW4 <c>/NEW4`；`diff -rq -x .lake <b> <c>`；`python3 inspect.py` | 逐文件补丁、公开声明及 Defs 审计如第 1、8 项。 |
| `bash cold.sh`；`bash rerun.sh` | 两次分别清理后运行 `lake build --no-ansi`、`lake build --wfail --no-ansi`；再编 86 项公理、回归和两组求值、外部 ParsePens 源码。退出码见 [build-status:1–2](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/build-status:1)、[rerun-status:1–5](/Volumes/AgentStorage/fm/tmp/fm33-pre-audit3/logs/rerun-status:1)。 |
| `./runB lake build ChanTest.AbsorbBEval`，再用 `./runB lake env lean` 分别运行两份 Eval | 底本默认目标依赖按需重编，两个输出和候选完全相同。 |
| `bash run-enum.sh`、`bash run-starts.sh`、`python3 summarize.py`、`python3 all_starts.py` | 调用自写 `#eval`，分片固定方向/起价或随机长度；结果见第 4、6 项。 |
| `./run lake env lean ../tmp/Cases.lean`、同样运行 `TiedCase.lean` | 两个旧反例、A1、回缩、多段确认、真实笔合法性、五组顶点、强弱签名与直接应用。 |
| 自写 `GeomSearch/GeomMore.lean`（设置 `AUDIT_K, AUDIT_Q`）→ `Shrink.lean` → `GeomFinal.lean` | 域外有并列反例，经去并列扰动、删减与镜像后，分别隔离两个方向的前提。 |
| `./run lake env lean ../tmp/RatProbe.lean`；另跑 `RatKernel.lean`、`RatFacts.lean` | 第一份的普通 `decide` 在整组长度上失败；后两份 `+kernel` 通过。此失败是被检验的作者理由，不是候选构建失败。 |

**未覆盖**：封闭清单 1–10 无遗漏。没有把笔列前缀定理外推为原始 K 线流稳定性，没有对历史行情来源、作者身份或“约 35 分钟”的墙钟耗时作鉴定，也没有重编外部 Mathlib。审计不改作者的定义或证明。
