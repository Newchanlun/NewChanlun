# 主线 Base 与字面版 Literal 的四组断言手工代入核验

核验方式：只读源码，逐步手工代入，不运行 lean、lake、cargo。
路径简写：`B/` = `/home/workspace/fm/tmp/w2-2296/B/formal_math/`，`L/` = `/home/workspace/fm/tmp/w2-2296/L/formal_math/`。
版本说明：B 与 L 两个目录都不是 git 仓库（`git rev-parse HEAD` 报 not a git repository），无法从本地核对提交号 34e0523776 与 af2362c01e，以下只对目录中现有文件负责。

## 共用编码约定（由源码类型确定）

主线（B）：
- 线段层只读取笔的四个量：`Pen.dir`（`B/Chan/Defs/Base/Pen.lean:110`，起点分型为底则向上）、`p.start.pivot.extreme`、`p.stop.pivot.extreme`（`Fractal.lean:60-61`，顶取中心根高价，底取中心根低价）、`Pen.range = [min, max]`（`Pen.lean:114-117`）。
- 因此价位链 `x0->x1->...` 编码为一列 `Pen`，第 k 笔起点分型极值为 x(k)、终点分型极值为 x(k+1)，相邻笔共用同一个 `LocalFractal`（`Segment.lean:175` 的 `chain` 要求 `x.stop.pivot = y.start.pivot`）。价位类型取 `P = Int`。
- 竖线 `|` 在主线没有对应参数：`segmentTrace`（`Segment.lean:242`）只接收整列笔与起点下标，转折点由 `nextSegment`（`:225-236`）自行枚举奇数长度前缀。竖线只用于我说明 `before`/`after` 的切分。

字面版（L）：
- 笔为 `PenStroke {startPrice endPrice : Int}`（`L/Chan/Audit/Literal/OrderAndCenter.lean:109-114`），数字直接是笔端点价位，方向由 `startPrice < endPrice` 决定（`:123-124`）。
- 竖线对应 `b9_adjacentDestroyedSegPairBool d1 st1 st2 confirmTail`（`:799-815`）的 `st1 | st2`，"确认尾为空"即 `confirmTail = []`。

K 线（断言三）：数字 v 编码为单价 K 线 `[v, v]`。主线 `Bar` 允许 `lo = hi`（`B/Chan/Defs/Order/Bar.lean:11-15`）；字面 `KBar {lo hi : Int}`（`PenAndSegment.lean:16-21`）亦然。另试 `[v, v+1]` 编码：相邻 `[1,2]` 与 `[0,1]` 同样互不包含，下文所有比较结论不变。

---

## 断言一（P0-5，B-9）

链：p0 `0->1`，p1 `1->0`，p2 `0->2`，竖线，p3 `2->1`，p4 `1->3`，p5 `3->0`。

### 1a 主线在第二笔到 3 时当场撤销候选：成立

调用链：`segmentTrace SegRuleConfig.main pens 0` -> `walk` -> `nextSegment main 0 [p0..p5]`。

1. `SegRuleConfig.main = ⟨.thirdPenBreaksFirst, .eachTurningPoint⟩`（`Segment.lean:43`）。
2. `nextSegment`（`:225-236`）：p = p0，方向 up；`sizes = (List.range ((6-1)/2)).map (3+2n) = [3, 5]`（`:228`）。`pivot = eachTurningPoint`，`:231` 的极值顶点过滤不生效。
3. n = 3：`segmentBreak main up [p0,p1,p2] [p3,p4,p5]`（`:141`）。
   - `featureSeq up [p0,p1,p2]`（`:54-56`）只保留 `dir ≠ up` 的 p1，得 `[⟨[0,1], 1..1⟩]`；`stdFeatureSeq`（`:79-85`）单元素不变；`getLast? = l`，`l.range = [0,1]`。
   - `f = p3, s = p4, t = p5, rest = []`。`:144` 检查：f.dir = down（不等于 up），s.dir = up，t.dir = down；`overlapsList [1,2] [[1,3],[0,3]]`（`IntervalAlg.lean:18-19`）：低端 foldl max = max(1,1,0) = 1，高端 foldl min = min(2,3,3) = 2，1 <= 2 成立。不返回 none。
   - `tip = f.start.pivot.extreme = 2`，`base = f.stop.pivot.extreme = 1`（`:147-148`）；`leftTip = l.range.hi = 1`（`:149`）；`advances up 1 2 = (1 < 2) = true`（`:96`、`:150`），继续。
   - `i = 3`，`m = ⟨[1,2], 3..3⟩`；`hasFeatureGap l m`（`:60-61`）：`gapUp [0,1] [1,2]` 即 1 < 1 为假，`gapDown` 即 2 < 0 为假，故 `mode = noGap`（`:154`）。
   - `breakConfirm = thirdPenBreaksFirst`，`:155` 分支不走，进入 `observeBreak up noGap 2 1 4 [m] [] false false [p4, p5]`（`:158`）。
4. `observeBreak` 第一步 p = p4（`:116-119`）：`price = p4.stop.pivot.extreme = 3`；`advances up tip=2 price=3 = (2 < 3) = true`，`:119` 直接返回 `none`。p5 根本不被读取。
5. n = 5：`after = [p5]`，`:143` 的模式 `f :: s :: t :: rest` 不匹配，落到 `:159` 返回 none。
6. `confirmed = none`，回退 `:236`：`sizes.reverse = [5, 3]`，`segmentOfPens 0 none [p0..p4]`（`:203-209`）：`overlapsList [0,1] [[0,1],[0,2]]`：max 低 0，min 高 1，成立；`more = [p3,p4]` 长度 2 为偶；链条交替且共端；`forward`：`advances up 0 3` 为真。得开放段 p0..p4，`endedBy = none`。
7. `walk`（`:255`）：`endedBy` 为 none，返回 `[s]`。整条轨迹为单个开放段 `[p0..p4]`，p5 未被吞入。

结论：P = 2 处的候选在第二笔 p4 到 3 时由 `Segment.lean:119` 撤销，第三笔 p5 未被检查，不可能复活。即使改用 `anyThreePens`，`:156` 的 `advances up 2 (s.stop) = 2 < 3` 也会返回 none，结论相同。

补充：主线在 1a 下根本不产生 `2|3` 这条接缝，只有一个开放段，`standardizeSegment`（`:196-198`）给出 `(0, 3)`。

### 1b 字面版先看第三笔破第一笔终点，认定成立，标准化后 2 与 3 不等：成立

调用 `b9_adjacentDestroyedSegPairBool up st1 st2 []`（`OrderAndCenter.lean:799-815`），`st1 = [0->1, 1->0, 0->2]`，`st2 = [2->1, 1->3, 3->0]`。

1. `:801-809`：`d2 = down`，`obs2 = st2`，`obs1 = st1 ++ st2`（6 笔），`confirmTail = []` 故 `tailOk = true`。
2. `b9_validStrokeSegBool up st1`（`:381-389`）：长度 3，奇数；`b9_strokesChainValidBool`（`:150-157`）逐笔方向 up/down/up 且端点相接；`b9_firstThreeOverlapBool`（`:161-165`）：max 低 = max(0,0,0) = 0，min 高 = min(1,1,2) = 1，成立；`segHasNoInternalDestructionBool`（`:362`）-> `segNoDestructionFromBool up st1 3 3`：`3 + 3 > 3`，返回 true（`:354-355`）；`b9_segFromStrokes up st1`（`:180-184`）= `{up, start 0, end 2, lo 0, hi 2}`，`directedSegValid`（`:79-85`）成立。结果 true。
3. `b9_validStrokeSegBool down st2`：长度 3；方向 down/up/down 端点相接；重叠：max 低 = max(1,1,0) = 1，min 高 = min(2,3,3) = 2，成立；内部无破坏同理为 true；`b9_segFromStrokes down st2` 经 `b9_strokesBoundsLoop`（`:169-176`）得 `{down, start 2, end 0, lo 0, hi 3}`；`directedSegValid`：0 <= 2 <= 3，0 <= 0 <= 3，down 且 0 < 2，成立。注意起点 2 不是该段最高点 3。
4. `:812` `segNoDestructionBeforeLimitBool up obs1 3 3 6`：`j = 3 >= limit = 3`，直接 true（`:372-373`）。`:813` 同理 true。
5. `:815` `segPairConfirmsDestructionBool up st1 st2`（`:304-346`）：
   - `char1`：`segExtractCharElems st1`（`:188-190`）取第 1 号笔 `1->0`，得 `[[0,1]]`；`segMergeCharElems true` 单元素不变。
   - `:306-312` 的长度、链、重叠检查全部为真（同第 2、3 步）。
   - `:313-314` 匹配：`last1 = 0->2`，`e1 = [0,1]`，`t1 = 2->1`，`t2 = 1->3`，`t3 = 3->0`，`rest = []`；`e2 = [1,2]`（`:315`）；`last1.end = 2 = t1.start`（`:316`）。
   - `d1 = up`（`:318`）：`e2.lo = 1 <= e1.hi = 1`，进入第一种情况（`:319`）；`:320` `t3.endPrice = 0 < t1.endPrice = 1` 为真，析取式短路为 true。
   - 关键点：第一种情况分支（`:319-323`）完全不读 `t2.endPrice` 是否越过 P = 2；`segTakeThroughNewExtreme`（`:273-282`）只在第二种情况 `:325` 才调用。所以"先看第三笔"更确切的说法是"只看第三笔，不看第二笔是否创新高"。
6. 整体 `b9_adjacentDestroyedSegPairBool = true`。
7. 代入 `b9_standardizedStrokeSegsAlwaysConnectedLiteral`（`:857-863`）：`b9_standardizeSegLiteral`（`:849-852`）把 s1（up）改为 `start = lo = 0, end = hi = 2`，把 s2（down）改为 `start = hi = 3, end = lo = 0`。`:862` 比较 `2 = 3` 为假。此链是该命题的反例。

### 1c 正控（第二笔终点改为 2）：成立

链：p3 `2->1`，p4 `1->2`，p5 `2->0`。

1. n = 3 时 `segmentBreak` 前段与 1a 完全相同：`l = [0,1]`；`f.range = [1,2]`，`s.range = [1,2]`，`t.range = [0,2]`，`overlapsList`：max 低 1，min 高 2，成立；`tip = 2`，`base = 1`，`leftTip = 1 < 2`；无缺口，`mode = noGap`。
2. `observeBreak` 第一步 p4（`:117-131`）：`price = 2`，`advances up 2 2 = (2 < 2) = false`，不撤销（等号不算创新极值，`:96` 用严格 `<`）。p4.dir = up = d，故 `u = [m]`（`:121`），`v = pushFeature down ⟨[1,2],4..4⟩ [] = [e4]`（`:122`）；`turned`：`u.reverse = [m]` 不满足 `m :: r :: _`，为 false（`:124-126`）；noGap 分支 `p.dir ≠ d` 为假，递归（`:131`）。
3. 第二步 p5：`price = 0`，`advances up 2 0` 为假。p5.dir = down，`u = pushFeature up ⟨[0,2],5..5⟩ [m]`（`:65-73`）：`hasInclusion [1,2] [0,2]`（`Kline.lean:35`），`[0,2]` 含 `[1,2]`（0 <= 1 且 2 <= 2），按 `mergePair up`（`Kline.lean:40-46`）合并为 `[max(1,0), max(2,2)] = [1,2]`，跨度 3..5，`u` 仍单元素，`turned` 仍为 false。
4. noGap 判定（`:130`）：`p.dir ≠ d` 真；`advances d.flip base price = advances down 1 0 = (0 < 1)` 真；`turned || p.start.pivot.extreme = tip`：`p5.start = 2 = tip`，真。返回 `some .noGap`。
5. `segmentOfPens 0 (some noGap) [p0,p1,p2]` 成立；`walk` 继续 i = 3，`[p3,p4,p5]` 只能试 n = 3 且 after 为空，回退得开放下降段（`forward`：`advances down 2 0` 真）。轨迹为两段。

边界说明：1c 的确认靠的是 `:130` 第三个合取项中 `p.start.pivot.extreme = tip` 这一析取支（p5 起点恰为 P），而不是 `turned`（特征序列右侧下降）。断言写"第三笔到 0 确认转折"在结果上对，但判据实际落在"第三笔起点等于 P 且终点低于 base"。字面版同一输入也接受（`:320` 0 < 1），标准化后 s2 起点为 hi = 2，与 s1 终点 2 相接，不构成反例。

### 与教义的对照

`.chanlun/definitions/xianduan.md:340`（§7.1 第 1 条）`KILLED_BY_NEW_EXTREME`："确认前原方向价格严格越过 P ... 候选作废、不复活"；`:346` 第 4 条判据要求 c 在 P 一侧的极值不超过 P。1a 中 b = `2->1`，此后第一根同向笔 c = `3->0`，其高点 3 > P = 2，确认不成立；且 p4 的高点 3 已先越过 P。教义与主线一致，字面版第一种情况分支与教义不一致。

断言没提到的情况：B-9 台账自己的反例 `0->15->10->16 | 16->8->20->6` 结构与本链同型（第二笔 `8->20` 越过 P = 16，第三笔到 6 低于第一笔终点 8）。按主线代入：`l = [10,15]`，`f.range = [8,16]` 与 l 无缺口，`tip = 16`，`observeBreak` 第一步 `advances up 16 20` 为真，返回 none，同样被撤销。字面文档串 `OrderAndCenter.lean:294` 还把 `16->8->20->6` 列为第一种情况合格样例。

---

## 断言二（P1-1）：在编码 B 下成立；在直读编码 A 下不成立

链 `3->1->2->0->1->0` 五笔：q0 `3->1` [1,3]，q1 `1->2` [1,2]，q2 `2->0` [0,2]，q3 `0->1` [0,1]，q4 `1->0` [0,1]。

### 编码 A：把这五笔当作一条以 q0 起头的线段（下降段）

- 主线：`featureSeq down` 取 `dir ≠ down` 的上升笔 q1、q3，得 `[1,2]`、`[0,1]`。`hasInclusion [1,2] [0,1]`：1 <= 0 假；0 <= 1 且 2 <= 1 假。不合并，结果 `[[1,2],[0,1]]`。
- 字面：`segExtractCharElems`（`:188-190`）取第 1、3 号笔，同为 `[1,2]`、`[0,1]`；`segRangeNestedBool`（`:194-196`）为假，不合并。
- 两边都不发生包含合并，断言在此编码下不成立。

### 编码 B：把三根下降笔 q0、q2、q4 视为向上段的特征序列 `[1,3], [0,2], [0,1]`

这是能让"末两项包含合并"发生的唯一读法（末两项 `[0,2]` 与 `[0,1]` 互含）。在字面版要让它们落在奇数号位置，需在前面补一根以 3 为终点的向上笔、在末尾补一根向上笔，例如 `st1 = [y->3, 3->1, 1->2, 2->0, 0->1, 1->0, 0->z]`；下面直接对特征元素列求值。

主线 `stdFeatureSeq up [[1,3],[0,2],[0,1]]`（`Segment.lean:79-85`，boundary = none）按 `pushFeature up`（`:65-73`）折叠：
1. 推入 `[1,3]`：栈 `[[1,3]]`。
2. 推入 `[0,2]`：`hasInclusion [1,3] [0,2]` 假（1 <= 0 假；0 <= 1 且 3 <= 2 假），栈 `[[0,2],[1,3]]`。
3. 推入 `[0,1]`：`hasInclusion [0,2] [0,1]` 真；`mergePair up`（`Kline.lean:42-46`）得 `[max(0,0), max(2,1)] = [0,2]`；递归 `pushFeature up [0,2] [[1,3]]`（`:72`），`hasInclusion [1,3] [0,2]` 假，栈 `[[0,2],[1,3]]`。
4. 反转得 `[[1,3],[0,2]]`，末项 `[0,2]`。

字面 `segMergeCharElems true [[1,3],[0,2],[0,1]]`（`OrderAndCenter.lean:210-228`）：
1. 推入 `[1,3]`：`[[1,3]]`。
2. 推入 `[0,2]`：`[last]` 分支（`:213-217`），不互含，得 `[[0,2],[1,3]]`。
3. 推入 `[0,1]`：`last :: prev :: rest` 分支（`:218-223`），`last = [0,2]` 与 `[0,1]` 互含；`prev.hi = 3 < last.hi = 2` 为假，取 `segRangeMergeDown`（`:205-206`）得 `[min(0,0), min(2,1)] = [0,1]`。
4. 反转得 `[[1,3],[0,1]]`，末项 `[0,1]`。

结论：编码 B 下主线 `[0,2]`、字面 `[0,1]`，断言成立。取向差异的来源：主线合并方向是固定的线段方向参数 `d`（`Segment.lean:63` 文档串"在同一侧按固定段方向合并"），字面版在栈有两项时按前一项到末项的局部走向（`:220`，对应 `065:24`）决定，只有栈中仅一项时才用 `initUp`（`:215`）。

边界情况：
- 字面 `:220` 用严格 `prev.hi < last.hi`，而 `065:24` 原文写 `gn >= gn-1`；两高相等时字面取向下，与原文等号口径不同。
- 主线合并后会继续与新栈顶比较（`:72` 递归），字面不会（`:221` 直接压回）。本例不触发。
- 教义 `xianduan.md:111-118`（G-2）只定"方向性"正本，没有写明方向取线段方向还是特征序列局部走向，所以本断言只能确认两载体取向不同，不能据此裁定哪一边对。

---

## 断言三（P1-2）：成立

### 规则声明与参数含义

主线 `PenRule`（`B/Chan/Defs/Base/Pen.lean:14-18`）：
- `minMergedSpan`：两分型中心在合并 K 线序列中的下标差下限，`ValidPenPair` 中写作 `a.center + minMergedSpan <= b.center`（`:45`）。
- `minRawSpan`：两个实际极值所在原始 K 线之间（不含两端）的原始根数下限，写作 `a.extremeAt + 1 + minRawSpan <= b.extremeAt`（`:46`）。
- `requireDisjointFractal`：是否要求两分型整体值域严格分离（`:49-50`）。
- 另有与规则无关的硬条件：异性、`a.first + 3 <= b.first`（三根窗口不共根，`:44`）、中心根严格上下（`:47-48`）、两中心间所有合并根落在两极值之间（`:51-52`）。

三条规则：
- `oldPenRule := ⟨4, 0, false⟩`（`:22`）：中心差至少 4，即两窗口间至少一根独立合并 K 线。
- `newPenRule := ⟨3, 3, false⟩`（`:27`）：中心差至少 3（不共根），两极值间至少 3 根原始 K 线。
- `sixBarPenRule := ⟨3, 4, false⟩`（`:31`）：两极值间至少 4 根原始 K 线，即含两端至少 6 根（文档串 `:29`"以两端实际极值为界，含两端至少六个原始单位"）。

字面版（`L/Chan/Audit/Literal/PenAndSegment.lean`）：
- `b7_validPenFromBarsBool raw`（`:305-317`）：整个输入恰为一笔。按 `mergeTrackedDirectional true raw` 合并后长度 m >= 6，前三根为底分型、末三根为顶分型，`b1.hi < t1.hi`，`b1.loRawIdx < t1.hiRawIdx`。
- 老笔 `b7_oldPenFromBars`（`:331-333`）：上式且合并后长度 >= 7。
- 新笔 `b7_newPenFromBars`（`:344-346`）：上式且 `b7_newPenGapFromBars raw >= 4`，后者为 `t1.hiRawIdx - b1.loRawIdx`（`:321-326`）。
- 第 106 课 `b7_lesson106PenFromBars`（`:357-359`）：上式且 `raw.length >= 6`，即数整个输入的原始根数（含两分型外翼）。

### 序列一：1,0,1,0,1,0

字面：
1. `mergeTrackedDirectional true`（`:130-156`）：相邻 `[1,1]` 与 `[0,0]` 用 `trackedNested`（`:100-102`）判定均不互含，合并后 6 根，原始下标 0..5。
2. `isBottomFractalBool [1][0][1]`（`:186-188`）真；`isTopFractalBool [0][1][0]`（`:180-182`）真；`b1.hi = 0 < t1.hi = 1`；`b1.loRawIdx = 1 < t1.hiRawIdx = 4`。`b7_validPenFromBarsBool = true`。
3. 第 106 课：`raw.length = 6 >= 6`，接受。
4. 顺带：新笔 gap = 4 - 1 = 3，不足 4，拒绝；老笔 m = 6 < 7，拒绝。

主线：
1. `klineNormalize`（`Kline.lean:60-72`）：无包含，6 根 `MergedBar.singleton`，`lowAt = highAt = 下标`。
2. `scanLocalFractals`（`Fractal.lean:70-81`，`classifyTriple` 见 `:20-25`）：B0（first 0，中心 1，极值 0，extremeAt 1），T1（first 1，extremeAt 2），B2（first 2，extremeAt 3），T3（first 3，中心 4，极值 1，extremeAt 4）。
3. 唯一满足 `first + 3 <= first` 的异性对是 B0 到 T3。`ValidPenPair sixBarPenRule`：中心 1 + 3 <= 4 成立；原始跨度 `1 + 1 + 4 = 6 <= 4` 不成立（`Pen.lean:46`）。拒绝。
4. 同一对在 `newPenRule` 下 `1 + 1 + 3 = 5 <= 4` 不成立，在 `oldPenRule` 下中心 `1 + 4 = 5 <= 4` 不成立。三条主线规则都拒绝。
5. 我追了 `penPivots`（`:145-152`）：T1、T3 都接不上 B0，B2 与 B0 同值入簇，`saturatePivots` 无修补，链为 `[B0]`，`parsePens` 返回空表。

差异来源：字面"6 根"数的是整个输入（含底分型左翼、顶分型右翼），主线数的是两个极值根之间（含两端）。本例两极值原始下标 1 与 4，含两端只有 4 根。

旁注：字面 `b7_validPenFromBarsBool` 已要求合并后 m >= 6，而合并后根数不超过原始根数，所以 `raw.length >= 6` 被蕴含，`b7_lesson106PenFromBars` 与 `b7_validPenFromBarsBool` 在任何输入上等价，那条 6 根条件是冗余的。

### 序列二：1,0,1,1,0,1,0

字面合并（`pushTrackedDirectional`，`:130-145`）：
1. 前三根 `[1]@0, [0]@1, [1]@2` 不互含。
2. `[1]@3` 与栈顶 `[1]@2` 相等即互含；`prev = [0]@1`，`prev.hi = 0 < last.hi = 1`，取 `trackedMergeUp`（`:106-114`）：`1 < 1` 为假，低高都保留 a 的值与下标 2，覆盖 2..3。
3. 后三根 `[0]@4, [1]@5, [0]@6` 依次不互含。合并结果 6 根：`[1]@0, [0]@1, [1]@2-3(hiRaw 2), [0]@4, [1]@5, [0]@6`，与断言"包含合并后为 6 根"一致。
4. 底分型 `[1][0][1]` 真，顶分型 `[0][1][0]` 真；`0 < 1`；`b1.loRawIdx = 1 < t1.hiRawIdx = 5`。有效。
5. 新笔：gap = 5 - 1 = 4 >= 4，成立。老笔：m = 6 < 7，不成立。（第 106 课：raw 7 >= 6，也成立。）

主线（断言未指明载体，补算）：
1. `klineNormalize`：第 3 根与第 2 根相等互含，当时 `dir = up`（上一步 0 到 1 向上，`Kline.lean:72`），`mergePair up` 得 `[1,1]`，`lowAt = highAt = 2`（`:45-46`，`a < b` 为假取 a），覆盖 2..3。合并后同为 6 根，中心下标 0..5，极值原始下标依次 0,1,2,4,5,6。
2. B0（extremeAt 1）到 T3（first 3，中心 4，extremeAt 5）。
3. `newPenRule`：中心 1 + 3 <= 4 成立；原始 1 + 1 + 3 = 5 <= 5 成立；中心根 `[0,0]` 严格低于 `[1,1]`；`requireDisjointFractal = false`，`:49` 蕴含式空真；`:51-52` 中心 1..4 的四根值都在 [0,1] 内。成立。`penPivots` 追到底得链 `[B0, T3]`，`parsePens` 给出一笔。
4. `oldPenRule`：中心 1 + 4 = 5 <= 4 不成立。
5. `sixBarPenRule`：1 + 1 + 4 = 6 <= 5 不成立。

结论：两载体在序列二上对新、老笔的判定一致（新成立、老不成立）；第 106 课规则两载体判定相反（字面接受，主线拒绝）。

---

## 断言四：台账如何描述断言一

### 原样摘录

`L/HISTORY.md:13`：

```
13	- **B-9**（#2323）：直接修订抽象核输入结构——由“首尾相连的折线”改为“方向交替的闭区间序列”，仅依赖方向与值域 `[低, 高]`，消除符合 `065:44`/`067:28,38`/`071:30,32,40,42`/`078:22,42,50` 真实破坏结构且内部未被提前破坏的端点非极值线段独立标准化后可能导致的折线断开。
```

`L/formalization.yaml:615-626`（节选）：

```
615	- id: "B-9"
616	  title: "符合 065:44/067:28,38/071:30,32,40,42/078:22,42,50 真实破坏结构的相邻线段经独立标准化后折线可能断开"
617	  target_modules:
618	    - "Chan.Defs.Order"
619	    - "Chan.Defs.Segment"
620	    - "Chan.Audit.Literal.OrderAndCenter"
621	    - "#2323"
622	  disposition: "定义"
623	  delivery_state: "待证反例陈述"
624	  audit_status: null
625	  target_audit_status: "已否证"
626	  exact_proposition: "...（略）...在满足完整破坏结构的真实笔序列载体上独立标准化仍可能断开（如 0→15→10→16 与 16→8→20→6 标准化后端点 16 ≠ 20）。待下游 Chan/Audit/Math 证伪 b9_standardizedStrokeSegsAlwaysConnectedLiteral 与 b9_standardizedAlwaysConnectedLiteral。"
```

`L/formalization.yaml:688-702`：`literal_lean_defs` 全部是 `Chan.Audit.Literal.*`（含 `segPairConfirmsDestructionBool`、`b9_standardizedStrokeSegsAlwaysConnectedLiteral`）；`:702` 的 `history_revision` 与 HISTORY.md:13 正文一致。

### 判断

1. 两处都没有出现断言一的六笔链 `0->1->0->2|2->1->3->0`。在 L 与 B 的 `.lean/.md/.yaml` 中检索该链无命中。台账用的是 `0->15->10->16 | 16->8->20->6`，结构与断言一同型（见断言一末节）。
2. 没有直接宣称"主线 Base 的折线断开"。`exact_proposition` 明确把反例放在字面载体上（`segPairConfirmsDestructionBool`、`b9_adjacentDestroyedSegPair`），目标是"待下游 Chan/Audit/Math 证伪"两个 Literal 命题。
3. 但存在载体混写：
   - `target_modules`（`:617-621`）把主线模块 `Chan.Defs.Order`、`Chan.Defs.Segment` 与字面模块 `Chan.Audit.Literal.OrderAndCenter` 并列，还把票号 `#2323` 当模块列入。`Chan.Defs.Segment` 在 L 中不存在（L 只有 `Chan/Audit`），在 B 中实际路径是 `Chan.Defs.Base.Segment`，这个名字两边都对不上。
   - HISTORY.md:13 与 `history_revision` 把主线修订（抽象核输入改为交替区间序列）的理由写成"消除符合 ... 真实破坏结构 ... 可能导致的折线断开"。这里"真实破坏结构"指的是字面判定 `segPairConfirmsDestructionBool` 认可的结构，而主线 `segmentBreak`/`observeBreak` 与教义 §7.1 第 1、4 条都会撤销台账自己的样例 `16->8->20->6`（第二笔越过 P）。也就是说，修订理由引用的是字面载体的判定，读者容易理解为主线笔链会产生此类断开；按主线语义，这条样例在主线根本不切出第二段。
   - `:616` 标题与 `:626` 都把"071:30,32 真实破坏结构"当作已成立前提，但字面第一种情况分支（`OrderAndCenter.lean:319-323`）不检查第二笔是否越过 P，与 `078:42`、教义 §7.1 第 1 条"KILLED_BY_NEW_EXTREME"不一致。台账没有登记这一点。
4. B 目录的 `HISTORY.md` 与 `formalization.yaml` 中没有 B-9 条目（与 L 的 diff 显示 B 侧缺这一行和整段条目）。

---

## 没有把握的步骤

1. 提交号无法核对：B、L 两目录都不是 git 仓库。
2. 主线 `Pen` 的可构造性：我假设可以为每个价位造出对应 `LocalFractal`/`RetainedFractal` 并满足 `separated`（`Fractal.lean:89`）与 `linked`（`Pen.lean:105`）。线段层不检查笔是否由 `parsePens` 产生，所以 1a、1c 的求值不依赖这一点；但若要求这六笔由真实 K 线经 `parsePens` 产出，我没有构造对应 K 线并验证。
3. `List.zipIdx`、`List.IsChain`、`List.findSome?`、`Option.orElse` 的语义按 Lean 核心库通常含义理解（`zipIdx offset` 生成 `(元素, offset + 位置)`）；未在本地对照 Lean 版本源码。
4. 断言二的输入编码：断言原文未说明哪些笔是特征元素。我认为编码 B（下降笔作为向上段特征序列）是唯一使"末两项包含合并"发生的读法，但这是推断。编码 B 在字面版中具体嵌入哪条 st1 我没有逐笔验证 `b9_validStrokeSegBool` 等外层条件，只对合并函数本身求值。
5. 断言三中主线 `penPivots` 的 `saturatePivots` 修补过程是手工追的，涉及 `findSome?` 在含重复元素列表 `a :: allPivots` 上的遍历，我判断无修补发生，但这一段推理链较长。
6. `Decidable` 的 `decide` 对 `ValidPenPair` 中 `r.requireDisjointFractal = true -> ...` 的求值，我按 `false = true` 为假、蕴含式为真处理。
7. 断言三的 K 线编码：数字取单价 K 线 `[v,v]`；若原意是"收盘价序列"或其它带上下影的编码，包含关系可能不同，结论需要重算。
