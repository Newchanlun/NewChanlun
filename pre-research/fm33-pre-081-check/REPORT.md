# 第 81 课线段划分：Lean 实测

## 1. 结论

18 组构造的原始 K 线都解析成题设的 9 笔；现行三个配置同答，只有 1g、2g 与第 81 课判读不合，均只得一段，两条 Lean 内核见证通过。
这两组都是第 9 笔同时越过顶点 3 并完成第二特征序列底分型，现行观察器先查新极值而撤回候选。
变体把两组都划为 0→3、3→6、6→9 三段，第 81 课 18 组全部相合；底本第 79 课五组输出原样不变。

## 2. 表一：现行三个配置

判读取 [第 81 课第 20 行](/Users/silencehan/Projects/NewChanlun/docs/chanlun/text/blog/081-第81课.md:20) 的回帖答案，作者在同课 22–24 行确认答案完整并指出两图都属于第二种情况。
输入沿用底本 [AbsorbEval.lean](/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb-b/NEW4/ChanTest/AbsorbEval.lean:10) 的造法：每条边放入起点、1/4、1/2、3/4 四根点价 K 线，补末顶点和首尾保护 K 线；用精确有理数，不放大、不平移（q↦q）。
每组 39 根原始 K 线，经 `klineNormalize ⟨.up⟩` → `parsePens oldPenRule` 后先核对笔数、方向、每笔两端，共 18/18 通过，再求值。
记 `F = some .secondFractal`，`N = some .noGap`，`O = none`（开放末段）。相合检查包括给定的段数和起止顶点。

| 组 | `.main` | 改 `.anyThreePens` | 改 `.extremeVertex` | 与原文相合（三配置） |
|---|---|---|---|---|
| 1a | 1：0→9 O | 1：0→9 O | 1：0→9 O | 是 |
| 1b | 1：0→9 O | 1：0→9 O | 1：0→9 O | 是 |
| 1c | 1：0→9 O | 1：0→9 O | 1：0→9 O | 是 |
| 1d | 1：0→9 O | 1：0→9 O | 1：0→9 O | 是 |
| 1e | 1：0→9 O | 1：0→9 O | 1：0→9 O | 是 |
| 1f | 1：0→9 O | 1：0→9 O | 1：0→9 O | 是 |
| 1g | 1：0→9 O | 1：0→9 O | 1：0→9 O | 否 |
| 1h | 3：0→3 F、3→6 N、6→9 O | 3：0→3 F、3→6 N、6→9 O | 3：0→3 F、3→6 N、6→9 O | 是 |
| 1i | 3：0→3 F、3→6 N、6→9 O | 3：0→3 F、3→6 N、6→9 O | 3：0→3 F、3→6 N、6→9 O | 是 |
| 2a | 1：0→9 O | 1：0→9 O | 1：0→9 O | 是 |
| 2b | 1：0→9 O | 1：0→9 O | 1：0→9 O | 是 |
| 2c | 1：0→9 O | 1：0→9 O | 1：0→9 O | 是 |
| 2d | 1：0→9 O | 1：0→9 O | 1：0→9 O | 是 |
| 2e | 1：0→9 O | 1：0→9 O | 1：0→9 O | 是 |
| 2f | 1：0→9 O | 1：0→9 O | 1：0→9 O | 是 |
| 2g | 1：0→9 O | 1：0→9 O | 1：0→9 O | 否 |
| 2h | 3：0→3 F、3→6 N、6→9 O | 3：0→3 F、3→6 N、6→9 O | 3：0→3 F、3→6 N、6→9 O | 是 |
| 2i | 3：0→3 F、3→6 N、6→9 O | 3：0→3 F、3→6 N、6→9 O | 3：0→3 F、3→6 N、6→9 O | 是 |

## 3. 1g、2g：顶点 3 的 `segmentBreak`

两组都实际调用 `segmentBreak .main .up (ps.take 3) (ps.drop 3)`，返回 `none`；变体同参返回 `some .secondFractal`。
左邻为第 2 笔 `[1,3]`；右邻第 4 笔在 1g 为 `[6,9]`，2g 为 `[5,8]`，均有严格缺口。接受第 4 笔为首项后，两组在第 6 笔置 `turned=true`，第 8 笔合并 `u` 后仍保留该标记。
撤回点均是**全组第 9 笔**（`after` 的第 6 笔，观察器零基下标 8）；第 5–8 笔没有创出新极值，也未完成第二列底分型。

| 组 / 观察时刻 | `u`（栈顶在前） | `v`（栈顶在前） | `turned` / `counter` |
|---|---|---|---|
| 1g，第 9 笔前 | 4–8: [6,9] | 7:[5,7]，5:[6,8] | true / false |
| 1g，第 9 笔更新后（变体） | 4–8: [6,9] | 9:[6,10]，7:[5,7]，5:[6,8] | true / true |
| 2g，第 9 笔前 | 4–8: [5,8] | 7:[3,6]，5:[5,7] | true / false |
| 2g，第 9 笔更新后（变体） | 4–8: [5,8] | 9:[5,9]，7:[3,6]，5:[5,7] | true / true |

1g 的 `10 > 9`、2g 的 `9 > 8` 使现行定义在第 9 笔更新前返回；变体把该笔推入 `v`，按时间顺序排列的第 5、7、9 笔首次构成底分型。逐笔重放和两定义的实际调用见 [BUILD.log](/Volumes/AgentStorage/fm/tmp/fm33-pre-081-check/BUILD.log) 中 `Lesson81Eval` 的输出。

## 4. 内核见证

[Lesson81Witnesses.lean](/Volumes/AgentStorage/fm/tmp/fm33-pre-081-check/NEW4/ChanTest/Lesson81Witnesses.lean:7) 的原文；两条均通过，输入沿用表一的 K 线解析：

```lean
theorem main_case1g_one :
    (segmentTrace .main (pensOf case1g) 0).length = 1 := by decide +kernel

theorem main_case2g_one :
    (segmentTrace .main (pensOf case2g) 0).length = 1 := by decide +kernel
```

## 5. 变体 diff

[ChanExplore/Lesson81.lean](/Volumes/AgentStorage/fm/tmp/fm33-pre-081-check/NEW4/ChanExplore/Lesson81.lean)
复制了四个定义，调用转向同文件的 `*81` 版本；略去重命名，唯一行为差异如下。无缺口仍先查原方向新极值。

```diff
-    if advances d tip price then none
+    if kind = .noGap && advances d tip price then none
@@
       | .secondFractal =>
         if turned && counter then some .secondFractal
+        else if advances d tip price then none
         else observeBreak d kind tip base (i+1) u v turned counter ps
```

## 6. 表二：变体主线

| 组 | `segmentTrace81 .main` | 与原文相合 |
|---|---|---|
| 1a | 1：0→9 O | 是 |
| 1b | 1：0→9 O | 是 |
| 1c | 1：0→9 O | 是 |
| 1d | 1：0→9 O | 是 |
| 1e | 1：0→9 O | 是 |
| 1f | 1：0→9 O | 是 |
| 1g | 3：0→3 F、3→6 N、6→9 O | 是 |
| 1h | 3：0→3 F、3→6 N、6→9 O | 是 |
| 1i | 3：0→3 F、3→6 N、6→9 O | 是 |
| 2a | 1：0→9 O | 是 |
| 2b | 1：0→9 O | 是 |
| 2c | 1：0→9 O | 是 |
| 2d | 1：0→9 O | 是 |
| 2e | 1：0→9 O | 是 |
| 2f | 1：0→9 O | 是 |
| 2g | 3：0→3 F、3→6 N、6→9 O | 是 |
| 2h | 3：0→3 F、3→6 N、6→9 O | 是 |
| 2i | 3：0→3 F、3→6 N、6→9 O | 是 |

**第 79 课**（底本 `AbsorbEval.inputs` 的五组）：上图、下图、下图改、上图去并列甲、上图去并列乙各解析出 11 笔，端点与方向逐项一致。五组现行及变体主线都为 `1：0→11 O`；比较完整的 `List (Segment ℚ)`，全部相等。

## 7. 裸笔全枚举与 078:52

价位 0–5，首笔向上，严格涨跌交替且相邻共端；同一非相邻顶点价位可重复。以 `ClosedFixtures.fromDir` 从价位直接构造笔（不经过 K 线），逐链校验笔数、笔方向、端点、值域及共端。
比较两条完整的 `List (Segment Int)`；另用按末价累计的动态规划独立复核枚举条数。

| 笔数 | 合格链 | 不同 | 同笔创新极值且首次完成第二分型 |
|---:|---:|---:|---:|
| 3 | 190 | 0 | 0 |
| 4 | 671 | 0 | 0 |
| 5 | 2,353 | 0 | 0 |
| 6 | 8,272 | 0 | 0 |
| 7 | 29,056 | 0 | 0 |
| 8 | 102,091 | 0 | 0 |
| 9 | 358,671 | 25 | 25 |
| **合计** | **501,304** | **25** | **25** |

在全部 25 例的首个差异处分拆同一候选，复查两版 `segmentBreak`，并重放观察器；另一类差异为 0。最短为 9 笔；以下按同长度内的顶点价位字典序取前三条。三条现行均为 `1：0→9 O`，变体均为 `3：0→3 F、3→6 N、6→9 O`。

| 顶点价格链 | 候选顶点 | 第 9 笔发生什么 |
|---|---:|---|
| `[0,1,0,3,2,3,0,2,1,4]` | 3 | 末价 4 > 3，同时首次完成第二列底分型 |
| `[0,1,0,3,2,3,0,2,1,5]` | 3 | 末价 5 > 3，同时首次完成第二列底分型 |
| `[0,1,0,4,2,3,0,2,1,5]` | 3 | 末价 5 > 4，同时首次完成第二列底分型 |

**[078:52](/Users/silencehan/Projects/NewChanlun/docs/chanlun/text/blog/078-第78课.md:52) 最小构造：** `[0,2,1,7,5,6,3,7,5,8]`，由原始 K 线正确解析成 9 笔。按 A/B/C 各自至少三笔，9 笔为下界；三块 `0→3`、`3→6`、`6→9` 单独用 `segmentOfPens` 均可构段。以顶点 3 为第二种情况的候选，第 9 笔创出新高 `8 > 7`；第 5、7 笔已因包含合为 `[3,6]`，加第 9 笔 `[5,8]` 后，第二列仍只有两项，`counter=false`。两版均返回 `segmentBreak=none`，轨迹均为 `1：0→9 O`。

## 8. 构建与收尾

在独立工作树 `fm33-pre-081-check/NEW4` 用 Lean 4.36.0 运行：

| 命令 | 结果 |
|---|---|
| `lake build ChanTest.Lesson81Baseline` | 成功；[BASELINE.log](/Volumes/AgentStorage/fm/tmp/fm33-pre-081-check/BASELINE.log) |
| `lake env lean ChanTest/Lesson81Witnesses.lean` | 成功；[AXIOMS.log](/Volumes/AgentStorage/fm/tmp/fm33-pre-081-check/AXIOMS.log) |
| `lake env lean --run ChanTest/Lesson81Enum.lean` | 成功；[ENUM.log](/Volumes/AgentStorage/fm/tmp/fm33-pre-081-check/ENUM.log) |
| `lake build` | 默认构建成功，3,694 个作业；[BUILD.log](/Volumes/AgentStorage/fm/tmp/fm33-pre-081-check/BUILD.log) |

- `#print axioms`：两条见证都只依赖 `propext`、`Classical.choice`、`Quot.sound`。普通 `decide` 的默认化简未归约完成，正式见证用 `decide +kernel`。
- 默认构建有三种继承警告：底本的 `ChanExplore/ByTime.lean` 与 `ChanTest/AbsorbEval.lean` 各导入建议使用模块系统的 Mathlib 模块；`ChanExplore/Position.lean:70:18` 的 `simp` 参数 `ite_false` 未用。新增文件无警告。
- `Chan/Defs`：与 `/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Defs` 比较，27 个文件的相对路径及 SHA-256 全部一致；见 [原件清单](/Volumes/AgentStorage/fm/tmp/fm33-pre-081-check/CHAN_DEFS_original.sha256) 和 [工作树清单](/Volumes/AgentStorage/fm/tmp/fm33-pre-081-check/CHAN_DEFS_work.sha256)。
- 开工前和收尾时卷可用均为 13 GiB（`df -h /Volumes/AgentStorage`）；底本及实际依赖均通过同卷 APFS `cp -cRp` 克隆，未写底本或共享包目录。克隆后至收尾的全卷占用读数变化约 212 MiB。
- 未完成事项：无。
- 收尾（`date -u`）：`Thu Dec  3 23:36:17 UTC 2026`。
