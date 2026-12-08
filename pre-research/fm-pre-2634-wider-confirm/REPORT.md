# #2634 默认九段规则更宽确认条件研究报告

## 1. 基线、交付与环境

* 仓库：`Newchanlun/NewChanlun`
* 基线提交（`origin/main`）：`5c92e4ff4b39b0778f2afef6ddf7595388520719`
* 交付分支：`lab/tower-wider-confirm`（已推送至 `origin`，未开 PR，未改动任何 issue 或 PR）
* 交付头提交：`27878e03383a6df4a3d7a1ff0dc338bf18f4513e`
* 新增文件与台账变动：
  * 新增 `formal_lab/ChanLab/Proved/Tower/WiderConfirm.lean`（36 条定理）
  * 新增 `formal_lab/ChanLab/Proved/Tower/WiderConfirmCases.lean`（5 条内核判例）
  * 新增 `formal_lab/ChanLabTools/TowerWider.lean`（4 到 9 段读数工具，不入台账）
  * 更新 `formal_lab/ledger.jsonl`（纯新增 41 行，零删改旧行，总计 312 条）
* 磁盘空间预检（`df -h`）：
  * macOS 系统卷 `/System/Volumes/Data`：总计 926 GiB，已用 824 GiB，可用 57 GiB
  * 外置卷 `/Volumes/AgentStorage`：总计 931 GiB，已用 908 GiB，可用 23 GiB
  * OrbStack 原生文件系统 `/dev/vdb1`（挂载于 `/`）：总计 113 GiB，已用 58 GiB，可用 55 GiB
* 工具链与依赖：使用 OrbStack Linux 原生 Lean v4.36.0（由 `scripts/fm_env.sh` 检出），独占依赖副本位于 `/var/tmp/fm-pre-2634-wider-confirm/packages`（由只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 复制，`realpath` 核对通过，未写入金源，未重编 Mathlib）。

## 2. 第 1 步：穷举核对（4 到 10 段）

### 做法与正确性说明

在 `zigzag` 稠密序型空间上，核对所有满足前件「`walkRow (carryNineRule CarryNineParams.default) 0 (xs.take 4) [] 0` 的首元为 3」的序型 `xs`，检验对每个 `4 ≤ n ≤ xs.length`，`walkRow (carryNineRule CarryNineParams.default) 0 (xs.take n) [] 0` 的首元是否仍为 3。

1. **前缀剪枝**：按 `visitZigzag` 逐价位深搜。由于 `prices` 按相邻价位对逐段构造，当深度到达前 5 个价位 `key5`（即前 4 段 `xs.take 4`）时，`prices key5` 与任意后代完整序型的 `xs.take 4` 逐位相等。此时立即检查前件，不为 `some 3` 则整棵子树直接剪枝，不漏检任何满足前件的序型。
2. **首元等价与路径去重**：按 `walkRow` 定义，其首元仅由第 0 步 `winners` 决定，不需递归计算后续块。在 4 到 7 段上，将快口径 `firstBlockEndFast` 与原始 `walkRow` 在所有满足前件的序型及其全部 `4 ≤ n ≤ xs.length` 前缀上逐条对拍，差异为 0。在 8 到 10 段上，按首价位分 4 进程并行，在深搜路径的每个深度 `m ∈ [4, n]` 核对当前前缀 `xs.take m`（与叶子处逐个检查全部 `4 ≤ m ≤ n` 前缀严格等价，同时避免重复计算共享前缀）。

### 穷举结果

| 段数 | 满足前件序型数 | 核对 `(xs, n)` 前缀总数 | 去重节点求值数 | 反例数 | 慢快对拍差异 | 墙钟耗时 |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 6 | 6 | 6 | 0 | 0 | 0.02 s |
| 5 | 18 | 36 | 36 | 0 | 0 | 0.09 s |
| 6 | 162 | 486 | 486 | 0 | 0 | 0.36 s |
| 7 | 1,178 | 4,712 | 4,712 | 0 | 0 | 2.02 s |
| 8 | 10,606 | 53,030 | 33,456 | 0 | (沿用 4..7 对拍) | 1.06 s（4 进程） |
| 9 | 101,206 | 607,236 | 260,596 | 0 | (沿用 4..7 对拍) | 10.82 s（4 进程） |
| 10 | 1,065,990 | 7,461,930 | 2,588,784 | 0 | (沿用 4..7 对拍) | 132.89 s（4 进程） |
| **合计（4..10）** | **1,179,166** | **8,127,436** | **2,888,076** | **0** | **0** | - |

结论：在 4 到 10 段全部 `zigzag` 稠密序型上共核对 1,179,166 条满足前件的序型、8,127,436 个前缀实例，**零反例**。

## 3. 第 2 步与第 3 步：一般定理、最弱前提与更宽已确认塔

### 最弱前提分析（为何需要且不可再弱）

在探索证明过程中发现，使「4 段前缀从位置 `i` 起第一块为 `i + 3`」在任意更长延长上不被改写的最弱序列前提，甚至不需要主线 `Zigzag` 的全长共端与交替，也不需要第 5 段及之后任何延拓段共端或交替。它只依赖起始位置 `i` 处第 3、4 两段（`xs[i + 2]` 与 `xs[i + 3]`）的两条局部条件：

```lean
def LocalJoinAltAt {P : Type u} [LinearOrder P] (xs : List (Seg P)) (i : Nat) : Prop :=
  ∀ (h3 : i + 3 < xs.length),
    let s2 := xs[i + 2]'(by omega)
    let s3 := xs[i + 3]'h3
    s2.dir ≠ s3.dir ∧ s2.zigEnd = s3.zigStart
```

* **充分性机制**：若 4 段前缀首块为 `i + 3`，则首三段成核为 `z0` 且第 4 段 `leave = xs[i + 3]` 不触核（`¬ z0.extendsWith leave`）。延长为任意 `ys` 后：
  1. `firstSeedFrom ys i = some i` 不变；
  2. 所有 `j ≥ i + 4` 的同核窗口 `Center.window? ys i j` 皆为 `none`，因此九段封顶与 `earlyTimingPullback` 中所有 `extra ≥ 1` 分支全部关闭；
  3. 对 `earlyTimingPullback` 仅剩的 `extra = 0`（3 段中枢 `z0`，`z0.start = i`，`z0.stop = i + 3`），其 `departureIndex?` 只查 `i + 2` 与 `i + 3` 两处。`i + 2` 被时序门 `z.start + 3 ≤ k` 直接排除；`i + 3` 若发生越核离开，则因 `s2` 与 `z0.core` 重叠且与 `s3` 方向相反、定向共端，`s2` 必已越过同一侧核沿且 `s3` 方向恰为回试方向，于是 `z0.thirdShapeAt` 必在 `i + 2` 抢先成立，被 `firstShapeIndex?`（第一次原则）截断，故 `z0.thirdAt d (ys.take j) (i + 3) = false`；
  4. 因此 `earlyTimingPullback ys i j = false` 对一切 `j` 成立，`carryClass` 与 `carryScore` 仅在 `j = i + 3` 返回 `some 0`，其余 `j` 皆为 `none`，唯一占优块尾恒为 `[i + 3]`。
* **必要性见证（均已过内核 `decide +kernel`）**：
  * 去共端反例 `short3_needs_join_witness`（7 段严格方向交替 `AltSeq`，仅第 3、4 段跳空不共端）：4 段前缀 `walkRow = [3]`，延长至 7 段后被途径二改写为 `[7]`。
  * 去方向交替反例 `short3_needs_alt_witness`（7 段全程相邻共端段列，仅第 3、4 段同向）：4 段前缀 `walkRow = [3]`，延长至 7 段后被途径二改写为 `[7]`。
* **对更宽确认条件与整塔的直接红利**：由于 `LocalJoinAltAt` 仅读取当前 4 段块内的 `xs[i + 2]` 与 `xs[i + 3]`，可直接并入可判定的局部确认条件 `isShortThreeBreak`。由此得到的 `widerConfirmed`、`widerConfirmedRow` 与整座 `widerConfirmedCuts`（含全部高层 `k ≥ 1`）对**任意段列前缀延长 `xs <+: ys`** 无条件单调稳定，无需额外的 `Zigzag` 前提；而在主线 `Zigzag` 上，`widerConfirmed` 与「原 `confirmed` 或 4 段窗口首块为 `i + 3`」严格等价。

### 关键定义与定理清单

全部定理位于 `ChanLab.Proved.Tower.WiderConfirm`（36 条）与 `ChanLab.Proved.Tower.WiderConfirmCases`（5 条），共 41 条，均已入台账。

1. **既往切点表与层深独立性**：
   * `carryClass_past_indep`、`carryScore_past_indep`、`carryNineRule_winners_indep`：无前提，显式证明九段规则不读 `past` 与层深 `k`。
2. **可读成因与途径二封死引理**：
   * `firstSeedFrom_eq_self_of_window3`：首三段成核推出 `firstSeedFrom xs i = some i`。
   * `window?_none_of_not_extendsWith_fourth`：第 4 段脱核推出所有 `j ≥ i + 4` 的同核窗口（含九段封顶）皆为 `none`。
   * `not_thirdAt_stop_of_localJoinAltAt`：在 `LocalJoinAltAt ys i` 下，3 段中枢在右边界 `i + 3` 处两方向 `thirdAt` 恒为 `false`。
   * `earlyTimingPullback_false_of_short3`：首三段成核、第 4 段脱核且满足 `LocalJoinAltAt ys i` 时，对一切 `j`，途径二 `earlyTimingPullback ys i j = false`。
   * `carryClass_eq_of_short3`、`carryScore_eq_of_short3`、`winners_eq_short3_of_causes`：同条件下仅 `j = i + 3` 得 `some 0`，其余 `j` 皆为 `none`，唯一占优块尾为 `[i + 3]`。
   * `take4_winners_causes`、`winners_take4_of_causes`：4 段窗口首块为 `i + 3` 与「首三段成核且第 4 段脱核」完全等价。
3. **一般 3 段脱核稳定核心定理**：
   * `short3_stable_of_localJoinAltAt`（前提：`xs <+: ys`、`LocalJoinAltAt xs i`、4 段前缀 `walkRow` 从 `i` 起首元为 `i + 3`）：对任意层深 `k'`、任意既往切点表 `past'`，`ys` 上 `winners = [i + 3]` 且 `walkRow` 首元为 `i + 3`。
   * `walkRow_head_short3_stable_zigzag`（前提：`xs : Zigzag P`、`xs.toAltSeq.items <+: ys`、4 段前缀 `walkRow` 首元为 `i + 3`）：主线 `Zigzag` 版任意位置 `i` 与任意历史稳定定理。
   * `walkRow_head_short3_take_stable`（前提：`ys : Zigzag P`、`4 ≤ n`、4 段前缀从 0 起首块为 3）：任意更长前缀 `ys.toAltSeq.items.take n` 从 0 起首块仍为 3。
4. **更宽确认条件、行走与整塔**：
   * `widerConfirmed_iff_take4_of_localJoinAltAt` 与 `widerConfirmed_iff_take4_zigzag`：证明 `widerConfirmed` 在满足 `LocalJoinAltAt`（含全部主线 `Zigzag`）时精确等价于「原 `confirmed` 或 `j = i + 3` 且 4 段窗口首块已为 `i + 3`」。
   * `widerConfirmedWalk_prefix_walkRow`、`confirmedRow_prefix_widerConfirmedRow`：同一段列上 `confirmedRow <+: widerConfirmedRow <+: walkRow`。
   * `widerConfirmedRow_stable`（前提：仅 `xs <+: ys`）：短序列的 `widerConfirmedRow` 同时是长序列 `walkRow` 与长序列 `widerConfirmedRow` 的前缀。
   * `widerConfirmedCuts_stable`（前提：仅 `base.items <+: base'.items`）：更宽已确认塔 `widerConfirmedCuts` 的每一层都是延拓后规范塔 `canonicalCuts` 与更宽已确认塔对应行的前缀。
   * `confirmedCuts_prefix_widerConfirmedCuts`（前提：无，对任意 `base : AltSeq P`）：原 `confirmedCuts` 的每一层都是 `widerConfirmedCuts` 对应行的前缀。

## 4. 内核判例与 17 段上升走势报告

所有判例均在 `WiderConfirmCases.lean` 中由 `decide +kernel` 核验通过：

1. **最短严格更宽见证（`widerConfirmed_strict_short4`）**：4 段折线 `[0, 2, 1, 4, 3]`。
   * `walkRow = [3]`，`confirmedRow = []`，`widerConfirmedRow = [3]`；
   * `confirmedCuts = []`，`widerConfirmedCuts = [[0, 3]]`。
2. **13 段两层整塔全释放见证（`widerConfirmed_strict_twoLevel13`）**：折线 `[2, 4, 3, 6, 5, 6, 3, 4, 3, 10, 9, 10, 7, 8]`。
   * `walkRow = [3, 6, 9, 12]`，`confirmedRow = []`，`widerConfirmedRow = [3, 6, 9, 12]`；
   * `confirmedCuts = []`（原条件在首块即堵死，整塔为空），而 `widerConfirmedCuts = [[0, 3, 6, 9, 12], [0, 9]]`（第 0 层 4 块全部解锁后，第 1 层粗化出的 4 段同样构成 3 段脱核且共端交替块，整座两层规范塔全部获确认）。
3. **17 段三座分离中枢上升走势（`widerConfirmed_rise17_empty`）**：折线 `[4, 0, 3, 2, 8, 7, 15, 11, 13, 12, 20, 18, 25, 21, 23, 22, 30, 28]`。
   * 实测值：`walkRow = [4, 14]`，`confirmedRow = []`，**`widerConfirmedRow = []`**，`widerConfirmedCuts = []`。
   * 原因：前 3 段 `[4,0], [0,3], [3,2]` 组成核 `[2, 3]`，第 4 段 `[2, 8]` 的值域 `[2, 8]` 与核 `[2, 3]` 重叠（中枢延伸至 4 段），直到第 5 段 `[8, 7]`（值域 `[7, 8]`）才脱核，因此第 1 块的块尾是 `4` 而不是 `3`。由于首块长度超过 3，不触发 `isShortThreeBreak`，也不触发原升级或九段封顶确认，故首块仍无法确认，新行保持为空。
4. **前提必要性见证**：`short3_needs_join_witness`（去共端）与 `short3_needs_alt_witness`（去方向交替）均由 `decide +kernel` 验证 4 段前缀切在 `[3]`、7 段完整序列被途径二改写为 `[7]`。

## 5. 第 4 步：4 到 9 段读数对照

使用 `formal_lab/ChanLabTools/TowerWider.lean` 在 `zigzag` 空间全部稠密序型上统计默认九段规则第 0 层规范切点的确认覆盖率。4 到 7 段同时运行慢口径（直接调用 `walkRow`、`confirmedRow`、`widerConfirmedRow`）与快口径 `fastWiderWalk` 逐条对拍，全部 30,868 条序型差异为 0；7 段与 8 段原确认比例分别为 25.92% 与 42.25%，与 #2681 历史报告逐位一致。

| 段数 | 总序型数 | 规范切点总数 | 原确认切点数 | 原确认比例 | 新确认切点数 | 新确认比例 | 比例提升 | 严格增宽序型数 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 102 | 6 | 0 | 0.00% | 6 | 100.00% | +100.00 pp | 6 |
| 5 | 562 | 96 | 0 | 0.00% | 18 | 18.75% | +18.75 pp | 18 |
| 6 | 3,618 | 876 | 0 | 0.00% | 162 | 18.49% | +18.49 pp | 162 |
| 7 | 26,586 | 9,212 | 2,388 | 25.92% | 3,944 | 42.81% | +16.89 pp | 1,178 |
| 8 | 219,798 | 90,190 | 38,108 | 42.25% | 50,904 | 56.44% | +14.19 pp | 10,606 |
| 9 | 2,018,686 | 1,959,710 | 1,483,014 | 75.68% | 1,609,778 | 82.14% | +6.47 pp | 101,206 |

## 6. 不可证报告与未决项

本任务中所有目标命题（3 段脱核一般稳定定理、极小前提刻画、`widerConfirmed` 窗口等价、更宽行走与更宽已确认塔的单调稳定性、以及原确认前缀包含关系）均已全部给出无 `sorry` 的 Lean 4 证明，**无未决项**，无需向 `formal_lab/ChanLab/Open/` 入库未决陈述。

需要诚实说明的边界：本轮引入的 3 段脱核条件只能确认「首三段成核、第 4 段立即脱核」的 3 段块，对延伸到 4 至 8 段才脱核的普通块（如 17 段上升走势的首块 `[0, 4)`）尚不能确认。对于延伸满 4 段以上的普通块，其末覆盖段满足 `z.start + 3 ≤ z.stop - 1`，可能作为第三类事件的离开段并在后续引发途径二升级改写（即 PR #2681 反面见证 `0,3,2,3,0,1,0` 的成因）；若要进一步放宽这类块的确认条件，必须向右继续观测后续结构（例如 #2681 验收者建议的「后继分离中枢确立且已停延、此前无升级」方向），留作后续独立研究题。

## 7. 推送前自查命令与退出码

以下全部命令均在 OrbStack Linux 工作目录 `/var/tmp/fm-pre-2634-wider-confirm/repo` 下加载 `scripts/fm_env.sh`、设置 `LEAN_NUM_THREADS=4` 后执行：

1. `cd formal_lab && lake build --wfail ChanLab ChanLabTools`
   * 退出码：`0`
   * 输出摘要：`Build completed successfully (1938 jobs).`
2. `python3 -I formal_lab/tools/lab.py admit --check`
   * 退出码：`0`
   * 输出：`LAB GREEN OK 312`
3. `python3 -I formal_math/verification/precheck/precheck.py "$PWD" 5c92e4ff4b39b0778f2afef6ddf7595388520719 27878e03383a6df4a3d7a1ff0dc338bf18f4513e lab/tower-wider-confirm`
   * 退出码：`0`
   * 输出：`PRECHECK GREEN OK 27878e03383a6df4a3d7a1ff0dc338bf18f4513e role=-`
4. `cd formal_math && lake build --wfail`
   * 退出码：`0`（零重编，`Replayed Chan.Smoke`，`Build completed successfully (3966 jobs).`）
5. 核心定理 `#print axioms` 核查（`lake env lean check_axioms.lean`）
   * 退出码：`0`
   * 输出：
     * `ChanLab.Tower.short3_stable_of_localJoinAltAt`：`[propext, Classical.choice, Quot.sound]`
     * `ChanLab.Tower.walkRow_head_short3_stable_zigzag`：`[propext, Classical.choice, Quot.sound]`
     * `ChanLab.Tower.walkRow_head_short3_take_stable`：`[propext, Classical.choice, Quot.sound]`
     * `ChanLab.Tower.widerConfirmed_iff_take4_zigzag`：`[propext, Classical.choice, Quot.sound]`
     * `ChanLab.Tower.widerConfirmedRow_stable`：`[propext, Classical.choice, Quot.sound]`
     * `ChanLab.Tower.widerConfirmedCuts_stable`：`[propext, Classical.choice, Quot.sound]`
     * `ChanLab.Tower.confirmedCuts_prefix_widerConfirmedCuts`：`[propext, Classical.choice, Quot.sound]`
     * 五条内核判例（`widerConfirmed_strict_short4`、`widerConfirmed_strict_twoLevel13`、`widerConfirmed_rise17_empty`、`short3_needs_join_witness`、`short3_needs_alt_witness`）：均为 `[propext, Quot.sound]`

## 8. 观察

1. **极小前提的意外收获**：起初直觉以为阻止 3 段中枢在右边界 `i + 3` 发生 `thirdShapeAt` 需要第 3、4、5 段三段的方向交替（如同 `Mined2634b.zigzag_not_thirdShapeAt_stop`）。深入分析 `firstShapeIndex?` 后发现，`thirdAt` 本身带有第一次原则：只要第 3、4 段方向相反且共端，第 4 段一旦严格脱核，第 3、4 段就在 `i + 2` 处抢先满足 `thirdShapeAt`，从而直接屏蔽 `i + 3` 处的 `thirdAt`，完全不依赖第 5 段及之后任何延拓段的几何性质。这一事实使得将局部共端交替核验内嵌进 `isShortThreeBreak` 后，更宽确认条件可以无条件推广至任意一般段列与整座规范塔的所有高层。
2. **链式解锁效应**：在 7 段读数中，严格增宽序型数为 1,178，但新增已确认切点数达到 1,556（多出 378 个切点）；在 8 段中，严格增宽序型数为 10,606，新增已确认切点数达到 12,796（多出 2,190 个切点）；在 9 段中，严格增宽序型数为 101,206，新增已确认切点数达到 126,764（多出 25,558 个切点）。原因是首块 3 段脱核确认破冰之后，原本被堵死的后续块（包括紧随其后的第 2 个 3 段脱核块或原规则本就认可的后续升级块）被一并解锁。13 段两层判例 `widerConfirmed_strict_twoLevel13` 更展示了跨层链式解锁：原确认塔为空塔，新条件一次性将第 0 层 4 块与第 1 层 1 块全部确认。
3. **与 17 段上升走势的对比**：3 段脱核确认条件虽将 7、8 段的切点确认率分别拉高了 16.89 与 14.19 个百分点，但在首块延伸至 4 段的 17 段三座分离中枢上升走势上仍得空行，准确界定了本轮条件的适用边界，也为后续「多看后继分离中枢」的更宽确认条件留出了明确坐标。
