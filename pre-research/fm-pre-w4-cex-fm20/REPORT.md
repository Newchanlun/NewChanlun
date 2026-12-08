# #2622 中枢陈述反例核验

**原稿结论：73 条中可冻结 72 条，须改 1 条，须删 0 条。** 73 条均通过类型检查，界内均无反例；唯一退回是第 56 条没有表达票面第 7 项要求的实际结束位置。8 条判例单列，均经内核计算通过。

## 1. 环境

基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`。Apple Silicon 宿主，OrbStack Ubuntu 原生目录放源码与构建。Lean 4.36.0，aarch64 Linux，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。指定金源以 Linux 只读 bind 挂载到临时检出的 `.lake/packages`，挂载选项 `ro,relatime`。直接用 Lean 读取依赖的现成 olean，只编译 Chan 的导入闭包。开工时 macOS 根卷余 62 GiB，外置卷余 21 GiB（98% 已用），Orb 原生卷余 59 GiB。

原稿 SHA-256：陈述 `b8b8fb80c2fb535ad2af07403afd71bd371df094dbd0a1c635dfdd6290ba3b17`，判例 `3ace0a72abcf0439fd8c2e927066218d92d7efa896b284a2abf13a57ee224efc`，均与发稿相符。

## 2. 逐条表


有限域记号：Z、Y 为两个独立的合法中枢，覆盖长 3 至 7，起点 0 至 8；X 为长 0 至 7 的独立段列，容纳五段覆盖及两段后继；S、U、V 为独立段，B 为闭区间，d 为方向，i、j、k、K 为 0 至 8 的自然数，F 为两种嵌入。价格取 Fin 4；跨度首尾 0 至 2，段内有序，段间可相同或倒序。每个段有 600 种合法取值，入口、出口独立取包络内任意价。每行数值为合法数据的不同输入元组数，计入使蕴含前提为假的输入；交替作为单列前提。穷举采用 Z3 有界符号求解，对整域检查否定，另求一次全部前提的具体模型。每个模型与撤前提分离例见 positives.json 及 separations.json；各段依次编码为 [向上为 1、低、高、入、出、来源首、来源尾]。战术均独立单用，按原导入，不借用先前草稿。

| 名字 | 穷举及输入数 | 一步探针 | 判断 | 一句说明 |
|:---|:---|:---|:---|:---|
| zone_core | 无反例，Z，156399948316058404608 | 均不能 | 可冻结 | 票面 1。核字段由折叠原样保留。 |
| zZone_core | 无反例，Z，156399948316058404608 | 均不能 | 可冻结 | 票面 1。Z 段折叠也保留初始核。 |
| seed_contains_core | 无反例，Z，156399948316058404608 | 均不能 | 可冻结 | 票面 1。三段公共交分别含于三个种子段。 |
| cover_overlaps_core | 无反例，Z，156399948316058404608 | 均不能 | 可冻结 | 票面 1。种子包含核，后续覆盖段与核重叠。 |
| zone_hull_eq | 无反例，Z，156399948316058404608 | 均不能 | 可冻结 | 票面 1。全段包络与从核起算的凸包相等。 |
| zZone_hull_eq | 无反例，Z，156399948316058404608 | 均不能 | 可冻结 | 票面 1。只对同向覆盖段求凸包。 |
| zone_hull_eq_cover_hull | 无反例，Z，156399948316058404608 | 均不能 | 可冻结 | 票面 1。初始首段已经包含核。 |
| zone_hull_contains_cover | 无反例，Z，156399948316058404608 | 均不能 | 可冻结 | 票面 1。每个覆盖段均含在全包络内。 |
| zZone_hull_contains_zSegs | 无反例，Z，156399948316058404608 | 均不能 | 可冻结 | 票面 1。每个 Z 段均含在 Z 包络内。 |
| zZone_hull_contains_core | 无反例，Z，156399948316058404608 | 均不能 | 可冻结 | 票面 1。从核起算的包络不会缩小。 |
| zone_hull_contains_zZone_hull | 无反例，Z，156399948316058404608 | 均不能 | 可冻结 | 票面 1。同向子列的凸包不越过全覆盖凸包。 |
| zone_hull_minimal | 无反例，ZB，1563999483160584046080 | 均不能 | 可冻结 | 票面 1。同时包含所有覆盖段的闭区间包含其凸包。 |
| zZone_hull_minimal | 无反例，ZB，1563999483160584046080 | 均不能 | 可冻结 | 票面 1。首段属于 Z 段并含核，故只需包含 Z 段。 |
| a_mem_zSegs | 无反例，Z，156399948316058404608 | 均不能 | 可冻结 | 票面 2。种子首段与自身同向。 |
| zSegs_sublist | 无反例，Z，156399948316058404608 | 均不能 | 可冻结 | 票面 2。按方向筛选不改变原先次序，重复元素保留。 |
| mem_zSegs_iff | 无反例，ZS，93839968989635042764800 | 均不能 | 可冻结 | 票面 2。成员身份既须来自覆盖段，又须同向。 |
| zSegs_eq_evens_of_alternating | 无反例，Z，156399948316058404608 | 均不能 | 可冻结 | 票面 2。方向交替时同向位置恰为从零起的偶数位。；去交替：有分离例 |
| window?_cover | 无反例，ZXij，355226048461716277436368045549559932002048 | 均不能 | 可冻结 | 票面 2。成功窗口的左端和覆盖段与输入一致。；去窗口：有分离例 |
| window?_cover_alternating | 无反例，ZXij，355226048461716277436368045549559932002048 | 均不能 | 可冻结 | 票面 2。成功窗口继承输入段列的交替性。；去交替：有分离例；去窗口：有分离例 |
| window?_zSegs_eq_evens | 无反例，ZXij，355226048461716277436368045549559932002048 | 均不能 | 可冻结 | 票面 2。按截出的窗口重新编号，不按全列奇偶位筛。；去交替：有分离例；去窗口：有分离例 |
| thirdShapeAt_up_iff | 无反例，ZXk，39469560940190697492929782838839992444672 | 均不能 | 可冻结 | 票面 3。逐项展开买方向的覆盖匹配、候选位置与回试。 |
| thirdShapeAt_down_iff | 无反例，ZXk，39469560940190697492929782838839992444672 | 均不能 | 可冻结 | 票面 3。逐项展开卖方向的覆盖匹配、候选位置与回试。 |
| thirdShapeAt_position | 无反例，ZXdk，78939121880381394985859565677679984889344 | 均不能 | 可冻结 | 票面 3。几何候选只有末覆盖段与下一段两个位置。 |
| thirdAt_imp_thirdShapeAt | 无反例，ZXdk，78939121880381394985859565677679984889344 | 均不能 | 可冻结 | 票面 3。正式事件必须先通过几何定位。 |
| thirdAt_imp_start_add_three_le | 无反例，ZXdk，78939121880381394985859565677679984889344 | 均不能 | 可冻结 | 票面 3。正式离开段最早为成核起点加三。 |
| thirdAt_imp_first | 无反例，ZXdk，78939121880381394985859565677679984889344 | 均不能 | 可冻结 | 票面 3。首个几何定位前无同方向定位。 |
| thirdAt_unique | 无反例，ZXdkK，710452096923432554872736091099119864004096 | 均不能 | 可冻结 | 票面 3。同方向正式离开段唯一。 |
| thirdAt_iff | 无反例，ZXdk，78939121880381394985859565677679984889344 | 均不能 | 可冻结 | 票面 3。两个位置按先后筛选，然后检查时序。 |
| thirdShapeAt_unique_of_alternating | 无反例，ZXdkK，710452096923432554872736091099119864004096 | 均不能 | 可冻结 | 票面 3。交替列表不能出现连续两个同向回试。；去交替：有分离例 |
| thirdAt_iff_of_alternating | 无反例，ZXdk，78939121880381394985859565677679984889344 | 均不能 | 可冻结 | 票面 3。交替消除几何竞争，不消除时序门。；去交替：有分离例 |
| thirdAt_last_cover_imp_more_ne_nil | 无反例，ZXd，8771013542264599442873285075297776098816 | 均不能 | 可冻结 | 票面 3。末覆盖段作正式离开段必须晚于第三个种子段。 |
| thirdAt_stop_of_shape_of_more_nil | 无反例，ZXd，8771013542264599442873285075297776098816 | 均不能 | 可冻结 | 票面 3。三段窗在右端形成正式事件还要排除左候选。 |
| departureIndex?_eq_some_iff | 无反例，ZXdk，78939121880381394985859565677679984889344 | 均不能 | 可冻结 | 票面 3。离开下标查询恰定位同向正式事件。 |
| thirdBuyAt_iff_departure | 无反例，ZXk，39469560940190697492929782838839992444672 | 均不能 | 可冻结 | 票面 3。买方向查询与正式三买相符。 |
| thirdSellAt_iff_departure | 无反例，ZXk，39469560940190697492929782838839992444672 | 均不能 | 可冻结 | 票面 3。卖方向查询与正式三卖相符。 |
| destroyed_iff | 无反例，ZX，4385506771132299721436642537648888049408 | 均不能 | 可冻结 | 票面 3。破坏等价于存在任一方向的正式事件。 |
| leavesUp_not_leavesDown | 无反例，ZS，93839968989635042764800 | 均不能 | 可冻结 | 票面 4。有序闭区间不能同时整段在核上下两侧。 |
| thirdBuyEvent_not_thirdSellEvent | 无反例，ZSV，56303981393781025658880000 | grind、aesop | 可冻结 | 票面 4。同一回试段不能同时取相反起笔方向。 |
| thirdBuyEvent_thirdSellEvent_back_disjoint | 无反例，ZSUV，33782388836268615395328000000 | grind、aesop | 可冻结 | 票面 4。改变离开段也不能消除回试方向冲突。 |
| thirdShapeAt_up_down_exclusive | 无反例，ZXk，39469560940190697492929782838839992444672 | 均不能 | 可冻结 | 票面 4。同一下标的两种几何定位互斥。 |
| thirdAt_up_down_exclusive | 无反例，ZXkK，355226048461716277436368045549559932002048 | 均不能 | 可冻结 | 票面 4。即使下标不同，两事件也要求 stop 处段在核的相反侧。 |
| thirdBuyAt_thirdSellAt_exclusive | 无反例，ZXkK，355226048461716277436368045549559932002048 | 均不能 | 可冻结 | 票面 4。三买与三卖的两个包装继承跨位置互斥。 |
| departureIndex?_up_down_exclusive | 无反例，ZX，4385506771132299721436642537648888049408 | 均不能 | 可冻结 | 票面 4。两个方向的离开下标不能同时存在。 |
| not_extendsWith_iff | 无反例，ZS，93839968989635042764800 | 均不能 | 可冻结 | 票面 5。闭区间不重叠等价于两个严格分离方向之一。 |
| extends_leaves_trichotomy | 无反例，ZS，93839968989635042764800 | 均不能 | 可冻结 | 票面 5。相触、严格在上与严格在下构成三个互斥分支。 |
| extendsWith_of_touch_lo | 无反例，ZS，93839968989635042764800 | 均不能 | 可冻结 | 票面 5、8。段上沿等于核下沿时仍重叠。 |
| extendsWith_of_touch_hi | 无反例，ZS，93839968989635042764800 | 均不能 | 可冻结 | 票面 5、8。段下沿等于核上沿时仍重叠。 |
| thirdBuyEvent_back_not_extendsWith | 无反例，ZSV，56303981393781025658880000 | grind、aesop | 可冻结 | 票面 5。三买回试整段在核上方。 |
| thirdSellEvent_back_not_extendsWith | 无反例，ZSV，56303981393781025658880000 | grind、aesop | 可冻结 | 票面 5。三卖回试整段在核下方。 |
| not_thirdSellEvent_of_touch | 无反例，ZSV，56303981393781025658880000 | grind、aesop | 可冻结 | 票面 5、8。回试段上沿等于核下沿排除三卖。 |
| not_thirdBuyEvent_of_touch | 无反例，ZSV，56303981393781025658880000 | grind、aesop | 可冻结 | 票面 5、8。回试段下沿等于核上沿排除三买。 |
| window?_succ_isSome_iff | 无反例，ZXijS，213135629077029766461820827329735959201228800 | 均不能 | 可冻结 | 票面 5。段存在时，窗口可增一恰当且仅当该段触核。；去窗口：有分离例 |
| window?_succ_core | 无反例，ZXijY，55557335619930083933815674844895997502308829798552254268637184 | 均不能 | 可冻结 | 票面 5。连续两个成功窗口共用前三段。；去原窗：有分离例；去后窗：有分离例 |
| window?_succ_cover | 无反例，ZXijYS，33334401371958050360289404906937598501385297879131352561182310400 | 均不能 | 可冻结 | 票面 5。成功增窗增加的正是 xs[j]。；去原窗：有分离例；去后窗：有分离例 |
| window?_stops_iff_leaves | 无反例，ZXijS，213135629077029766461820827329735959201228800 | 均不能 | 可冻结 | 票面 5。成功窗的下一段存在时，增窗失败等价于严格离核。；去窗口：有分离例 |
| destroyed_imp_back_leaves | 无反例，ZX，4385506771132299721436642537648888049408 | 均不能 | 须改 | 票面 7。只定位到两个候选之一，没有把回试绑到实际发生的那个事件。 |
| canSeedCenter_iff_window3 | 无反例，Xi，252363005008347245409 | 均不能 | 可冻结 | 票面 5。三段成核布尔值等于长度三窗口成功值。 |
| zone_mapEmb | 无反例，ZF，312799896632116809216 | 均不能 | 可冻结 | 票面 6。全覆盖凸包随严格保序嵌入变换。 |
| zone_dual | 无反例，Z，156399948316058404608 | 均不能 | 可冻结 | 票面 6。全覆盖凸包取对偶交换上下界。 |
| extendsWith_mapEmb | 无反例，ZSF，187679937979270085529600 | 均不能 | 可冻结 | 票面 6。换价保持接触闭核。 |
| leavesUp_mapEmb | 无反例，ZSF，187679937979270085529600 | 均不能 | 可冻结 | 票面 6。换价保持整段严格在上。 |
| leavesDown_mapEmb | 无反例，ZSF，187679937979270085529600 | 均不能 | 可冻结 | 票面 6。换价保持整段严格在下。 |
| thirdBuyEvent_mapEmb | 无反例，ZSVF，112607962787562051317760000 | 均不能 | 可冻结 | 票面 6。换价保留三买事件的三项条件。 |
| thirdSellEvent_mapEmb | 无反例，ZSVF，112607962787562051317760000 | 均不能 | 可冻结 | 票面 6。换价保留三卖事件的三项条件。 |
| destroyed_mapEmb | 无反例，ZXF，8771013542264599442873285075297776098816 | 均不能 | 可冻结 | 票面 6。换价保持任一方向的正式破坏。 |
| extendsWith_dual | 无反例，ZS，93839968989635042764800 | rfl、aesop | 可冻结 | 票面 6。对偶保持重叠。 |
| leavesUp_dual | 无反例，ZS，93839968989635042764800 | rfl、aesop | 可冻结 | 票面 6。对偶的上方对应原价的下方。 |
| leavesDown_dual | 无反例，ZS，93839968989635042764800 | rfl、aesop | 可冻结 | 票面 6。对偶的下方对应原价的上方。 |
| thirdBuyEvent_dual | 无反例，ZSV，56303981393781025658880000 | 均不能 | 可冻结 | 票面 6。对偶三买对应原价三卖。 |
| thirdSellEvent_dual | 无反例，ZSV，56303981393781025658880000 | 均不能 | 可冻结 | 票面 6。对偶三卖对应原价三买。 |
| thirdBuyAt_dual | 无反例，ZXk，39469560940190697492929782838839992444672 | 均不能 | 可冻结 | 票面 6。对偶三买定位是原价三卖定位。 |
| thirdSellAt_dual | 无反例，ZXk，39469560940190697492929782838839992444672 | 均不能 | 可冻结 | 票面 6。对偶三卖定位是原价三买定位。 |
| destroyed_dual | 无反例，ZX，4385506771132299721436642537648888049408 | 均不能 | 可冻结 | 票面 6。两方向互换后破坏布尔值不变。 |


有限域有 156399948316058404608 个合法中枢，已包含非零起点。单段数是 2 个方向 × 6 个跨度 × 50 种合法四价组合。按前三段实际交集分类，后续每段独立选择所有与核重叠的合法段；各长度分别计数再求和。枚举表是不同元组的覆盖量，非逐个执行 Lean 的调用次数。具体求解式、模型和逐条结果见 `bounded.py`、`run_bounded.py` 和 `models.txt`。对非列表有界的下标量词利用有限支持：事件为真必有两个相邻元素，故不可能越出已展开的列表。两次独立扩展见下文。

## 3. 须改与须删

**须改：destroyed_imp_back_leaves。类别 (c)，原公式本身有界无反例。** 原式给出某个候选下标的后继段在核外，但不要求该下标为实际破坏点，甚至没有要求回试在实际事件的那一侧。如下内核分离例中，核是 [1,1]；真三买在下标 3，回试价 2；原结论也接受下标 4 和回试价 0，此处买卖均未发生，且回试已在相反侧。项目的“若震荡结束，则结束处……”不能让后一个元组充当结束处的见证。

独立可编译的区分片段（`SemanticGap.lean`）：

```lean
import Chan.Proofs.InterfaceLaws

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center
namespace TimingWitness

def pt (d : Dir) (p : Fin 4) : Seg (Fin 4) :=
  ⟨d, ⟨p, p, le_rfl⟩, ⟨0, 0, le_rfl⟩, p, p, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

def lastCover : Seg (Fin 4) :=
  ⟨.up, ⟨1, 2, by decide⟩, ⟨0, 0, by decide⟩, 1, 2, by decide, by decide⟩

def xs := [pt .up 1, pt .down 1, pt .up 1, lastCover, pt .down 2, pt .up 0]

/-- 真正三买在 3，回试在 4 并在核上方；旧结论还接受 4，回试在 5 并在相反侧。 -/
example : (window? xs 0 4).map (fun z =>
    (z.destroyed xs, z.thirdBuyAt xs 3, z.thirdBuyAt xs 4, z.thirdSellAt xs 4,
     decide (z.leavesUp (pt .down 2)),
     decide ((4 + 1 = z.stop ∨ 4 = z.stop) ∧ xs[4+1]? = some (pt .up 0) ∧
       (z.leavesUp (pt .up 0) ∨ z.leavesDown (pt .up 0))))) =
    some (true, true, false, false, true, true) := by decide
end TimingWitness
```

**完整替换签名**（`Revised.lean` 已过类型检查，暂不写入库证明）。保留原入口、任意线性序、破坏前提和两处候选的定位，同时把见证绑定到实际方向和下标。用同一枚举模型检验新结论亦未发现反例。

```lean
theorem destroyed_imp_back_leaves {P : Type _} [LinearOrder P]
    {z : Center P} {xs : List (Seg P)} (h : z.destroyed xs = true) :
    ∃ (d : Dir) (k : Nat) (back : Seg P),
      z.thirdAt d xs k = true ∧
      (k + 1 = z.stop ∨ k = z.stop) ∧
      xs[k + 1]? = some back ∧
      (match d with
       | .up => z.leavesUp back
       | .down => z.leavesDown back)
```

须删：无。已证同题和能一步结案均不是四种阻断情形。

## 4. 遗漏

1. 第 6 项逐个接口的判定见下表。`thirdBuyAt` 和 `thirdSellAt` 的换价专名都缺，但通用 `thirdAt_mapEmb` 的两个方向实例已逐字通过 Lean，无数学缺口。对 `Center.dual` 操作本身，未找到与换价交换、二次对偶运回后恒等的中枢级定理；两条表达式均已类型检查。`CanSeedCenter` 两个方向已在主干。
2. 第 7 项应分两层。上面的替换只解决当前 M5 接口的静态价格几何，即正式第三类事件的紧邻回试在哪一侧。主干 `HISTORY.md:37` 的 B-37 还说“同级震荡未升级且终结”时次级震荡中点 Zn 越界；`092:18,20,22,24` 区分震荡区间、中点与升级。现有草稿没有把同级监控状态、实际结束的次级震荡区间与被选中的 `back.range` 对齐，也没给一般 `LinearOrder` 定义中点。字面审计里的 `b37_validSubOscillation` 和 `b37_midpointExitsBand` 是整数区间上的定义，特别是前者要求区间仍与核相交，不能直接把已整段脱核的回试当成它的实例。这一层登记未决；不需要额外假设行情终将破坏。
3. 第 8 项要求的“回抽恰触边界归震荡”已覆盖。判例并不是原文每一处定位的复现：原文在成核后立即考察 d₂g₂，原稿把触边回试放在下标 5，而非 3。严格按原顺序降低 g₂ 时，几何卖事件成立，但现行时序门拦住正式三卖。若要声称还复现了原文的这个反事实，须先裁同期定位口径，不能援引当前判例。第 1 至 5 项未见其他遗漏。

## 5. 观察

### 主干的 23 个顶层声明：换价与对偶分开对账

下表 `I` = `Chan.Proofs.InterfaceLaws`，`C` = `Chan.Proofs.CleanSplit`，`草` = 本次陈述的 `Chan.Proofs.CenterBasics`。主干全限定名与实际类型见 `Names.lean`、`names.log`。特别注意文件名 `CleanSplitBase.lean` 不是定理命名空间。

| 声明 | 换价 | 对偶 |
|:---|:---|:---|
| Center.seedBounds | I.mapSeg_seedBounds | I.dualSeg_seedBounds |
| Center.CanSeedCenter | C.canSeedCenter_mapEmb | C.canSeedCenter_dual |
| Center（结构） | I.centerMapEmb 构造及四项投影律 | Center.dual 构造及四项投影律 |
| core | I.centerMapEmb_core | I.dual_core |
| cover | I.centerMapEmb_cover | I.dual_cover |
| stop | I.centerMapEmb_stop | I.dual_stop |
| zone | 草.zone_mapEmb | 草.zone_dual |
| zSegs | I.zSegs_mapEmb | I.zSegs_dual |
| zZone | I.zZone_mapEmb | I.zZone_dual |
| window? | I.window?_mapEmb | I.window?_dual |
| extendsWith | 草.extendsWith_mapEmb | 草.extendsWith_dual；主干另有两处私有同签名 |
| leavesUp | 草.leavesUp_mapEmb | 草.leavesUp_dual |
| leavesDown | 草.leavesDown_mapEmb | 草.leavesDown_dual |
| thirdBuyEvent | 草.thirdBuyEvent_mapEmb | 草.thirdBuyEvent_dual |
| thirdSellEvent | 草.thirdSellEvent_mapEmb | 草.thirdSellEvent_dual |
| thirdShapeAt | I.thirdShapeAt_mapEmb | I.thirdShapeAt_dual |
| firstShapeIndex? | I.firstShapeIndex?_mapEmb | I.firstShapeIndex?_dual |
| thirdAt | I.thirdAt_mapEmb | I.thirdAt_dual |
| thirdBuyAt | I.thirdAt_mapEmb 实例 .up，无专名 | 草.thirdBuyAt_dual，即 I.thirdAt_dual 实例 .up |
| thirdSellAt | I.thirdAt_mapEmb 实例 .down，无专名 | 草.thirdSellAt_dual，即 I.thirdAt_dual 实例 .down |
| departureIndex? | I.departureIndex?_mapEmb | I.departureIndex?_dual |
| destroyed | 草.destroyed_mapEmb，两方向 departureIndex? 的析取 | 草.destroyed_dual，同一析取换序 |
| dual（作为输入变换） | 缺 (centerMapEmb f z).dual = centerMapEmb (embDual f) z.dual | 缺 centerMapEmb embUndual z.dual.dual = z |

结构的第 4 项投影律是 `I.centerMapEmb_start` 与 `I.dual_start`。结构本身不是另一个读数；不能把有 map 与 dual 两个构造写成已经证明二者交换。两条缺法和买卖包装的实际应用见 `MissingShapes.lean`。草稿第六节没有重列 `C.canSeedCenter_mapEmb` 或 `C.canSeedCenter_dual`。不要把 `zZone` 等变当成 `zone` 等变，两者并非同一个凸包。

### 同题、特化与相关但不能直接替代的结果

下列各名均实际 `#check`。私有项用研究文件的 `import all` 检查，只算已有数学内容，不算已发布接口。

| 草稿位置 | 主干定理及可复用的范围 |
|:---|:---|
| 4 | `Chan.Audit.Separation.CenterChoice.coreBounds_of_mem` 写成两条端点不等式；配 `Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi` 即为覆盖段触核。 |
| 8 至 13 | `Chan.Proofs.OrderIntervals.hullInterval_contains_head`、`hullInterval_contains_mem`、`hullInterval_least` 是一般区间列表上的相应凸包律；必须先识别当前的 zone 或 zZone。 |
| 17、19、20 | `Chan.Proofs.AltBasics.altSeq_dir_eq_iff_parity` 是逐下标方向与奇偶关系，不是整列等式。 |
| 18 | `Chan.Proofs.Fm10bExpandBranch.window_start_stop`（私有）给更强合取；`Chan.Proofs.CanonicalTower.win_fields` 给覆盖等式，`Chan.Proofs.CanonicalTower.window_start`（私有）给起点。 |
| 21、22、23 | `Chan.Audit.Separation.CenterChoice.geom_spec` 按方向特化；`Chan.Audit.Separation.CenterChoice.geom_loc` 给候选位置（减一版，stop 恒正）。 |
| 24 至 30 | `Chan.Proofs.RhythmBlindDraft.shapeOf`（私有）与 24 同签名；`Chan.Proofs.Fm10bExpandBranch.thirdAt_bounds`（私有）的投影为 24、25。`Chan.Audit.Separation.CenterChoice.F0_spec`、`firstShapeCases`、`first_implies_geom` 给时序与首候选的拆解；同命名空间的 `B1`、`B2` 是 29、30 的双候选版和布尔版。 |
| 37、44 至 47 | `Chan.Proofs.OrderIntervals.gapUp_not_gapDown`、`overlaps_iff_not_gap`、`overlaps_of_touch` 分别给两侧互斥、非重叠及相触的区间版。 |
| 40 至 43 | `Chan.Proofs.RhythmBlindDraft.thirdAtDisjoint`（私有）只判同一下标，不能单独代替跨下标结论。`Chan.Proofs.InterfaceLaws.departureIndex?_up_at_stop` 与 `departureIndex?_down_at_stop` 把两个方向约束到同一个 stop 段；`departureIndex?_orElse_comm` 的证明已使用该冲突。 |
| 48、49、56 | `Chan.Audit.Separation.CenterChoice.away_disjoint`、`geom_back`、`S3_F0`；最后一条从实际 thirdAt 下标推出紧随回试与核不重叠。不要与仅在 Zigzag 上成立的 `Chan.Proofs.AltBasics.zigzag_thirdEvent_iff` 混同。 |
| 57 | `Chan.Proofs.SameLevelSearchLead.window3_isSome_iff_canSeed`（私有）即原双条件反向；`Chan.Proofs.InterfaceLaws.canSeedCenter_of_window3` 仅提供一侧。 |
| 60 至 62、66 至 68 | `Chan.Proofs.InterfaceLaws.mapBarEmb_overlaps`、`dualBar_overlaps` 与 `Chan.Proofs.SymmetryBasics.mapBarEmb_strictAbove`、`mapBarEmb_strictBelow`、`dualBar_gapUp`、`dualBar_gapDown` 是底层区间版。66 与 `Chan.Proofs.DirectionReadersStructure.dualCenter_extendsWith`、`Chan.Proofs.SecondPointCandidatesMirror.dualCenter_extendsWith` 两条私有定理同签名。 |
| 71、72 | `Chan.Proofs.InterfaceLaws.thirdAt_dual` 的两个方向实例与两条结论定义相等。`MissingShapes.lean` 直接使用原定理，未作重写。 |

### 判例具体说明了什么

`KernelWitnesses.lean` 对原 8 条只把占位符换成 `decide +kernel`，全部编过。前四条分别校验 [12,18] 的接触不卖、两次延伸后停止、间隔回试正式三卖、反事实严格低于下沿时提前三卖。`xs054'` 同时截去最后两段；提前定位检查的是较早候选，回试仍存在。后四条分别给出非交替时偶数位失效、两种包络可严格不同、相邻两个纯几何候选只认第一个、第三种子段可有几何信号而不能作为正式离开段的实例。

原文 `docs/chanlun/text/blog/054-第54课.md:24` 是正文。按原文从 g₀ 起数，d₂g₂ 是下标 3 的回试、离开段为 2。草稿的前三个结束价是 10、18、12，紧接的回试到 19；用的是再后面的 6 至 12 作触边回试，改成 11 后第三类卖点的离开下标是 4。这个几何分离例符合第 8 项的边界口径，但不能当作原文逐点回放。另用原文的顺序构造 `20,12,18,6,g₂,4,10` 做区分：g₂=12 时触边、随后 g₃=10 时成立三卖；只把 g₂ 降为 11，紧跟成核的局部卖事件、几何卖定位、正式三卖分别为真、真、假。三条具体读数均由 `SourceTiming.lean` 的 `decide` 检查通过。原文的 g₂ 是回试终点，`thirdAt` 的 k 是离开段下标，两者不能混报。

### 穷举、探针与前提

73 个否定全部无解，73 个满足全前提的具体实例均已留存。第二轮保持 Fin 4 和长度界，取消对中枢起点、窗口与事件下标、来源首尾的数值上限，只保留自然数非负与每条跨度有序；73 个否定仍全部无解，结果在 `unbounded.log`。每个有交替或成功窗口前提的陈述都逐项单撤，合计 10 条、14 个分离例，均在 `Replay.lean` 中用内核检查了保留前提与被否定的结论。额外观察：第 32 条的 `hm : z.more = []` 可去；有几何右候选时，正式判定仍只取决于是否存在更早的左候选。该冗余不阻断冻结。

对模型的正例及撤前提分离例，另取 `Fin 4` 与 `OrderDual (Fin 4)` 两个真实 Lean 实例重放。换价项各在秩坐标下取 `p ↦ p+1`、`p ↦ 2p`，目标为 `Fin 8` 或其对偶。188 组具体输入、322 个前提或结论检查全部由 `decide +kernel` 通过，见 `Replay.lean`。无界存在量词用已取出的具体段作见证，事件下标存在与有界全称按列表的有限支持检查；未把符号覆盖数当成内核逐项重放数。

73 × 6 个原样单战术探针：rfl 3，decide 0，simp 0，omega 0，grind 6，aesop 9。至少一种证完的不同陈述共 9 条。rfl 命中的是 66 至 68 的对偶关系，另外六条归结为真实的方向或严格不等式冲突；前提均有具体满足实例，不按空洞删除。

`evens` 未找到签名相同的主干或 Mathlib 通用 List 定义。Lean 核心已有 `Array.getEvenElems`，用 `xs.toArray.getEvenElems.toList` 就得到相同位置，具体例已编过。主干 `Chan.Audit.Literal.segExtractOddPosElems` 也取零基偶数下标，但把笔投影为区间；Mathlib 的 `Stream'.even` 输入是流。这些均不是同类型可直接替换的名字。
