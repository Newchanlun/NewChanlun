# 票 #2474 第六步：落地候选定稿与只改主配置的替换补丁

固定主干提交：`0e3f7ebcc228008d3c5a83478e91869aad74fb2b`（`formal_math` 树对象 `143f69e47c418ea629a3997aff718ff11c378a37`；`formal_math/Chan/Defs/Base/Segment.lean` 自 `d30836a667` 以来未变，最近提交为 `525dc7f3ebed4b5e2aadf1629c36eaa824402b84`，sha256 为 `0c1a9492e54f85a6360d393f404e2bfa08d43a69a98ed11a125d2daa0576a557`）。

工作目录：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step6/`。开工磁盘余量：内置盘 `/` 可用 27 GiB，外置盘 `/Volumes/AgentStorage` 可用 82 GiB。全步未推代码分支、未开 PR、未改主干、未改只读区。

## 一、结论汇总

1. **A 项（第 12 项：起价与转折点并列时破哪个远端）**：**取 `V12b`（起价并列时回查原始首笔远端 `base`，与主干字面一致）作为落地定稿候选 `SegLand`**。本步已在任意宇宙 `P : Type u`、任意 `[LinearOrder P]` 上证毕 `SegLand` 全部四项一般定理（原始切片有效含未完成段、延拓稳定、确定性、完整良构）及 26 组判例满分，并由 `traceSegLand_eq_v12b` 直接推出第五步 `Type 0` 版 `V12b` 的全部一般定理。相对第五步候选 `SegMin`（并列破当前合并远端 `L`），`SegLand` 在全量 12,377,622 条链（价位 0 至 5、1 至 11 笔）上将与主干的分歧由 1,431,622 条（11.566%，分母 12,377,622）降至 1,097,066 条（8.863%，分母 12,377,622），净减少 334,556 条（减少 23.369%，分母 1,431,622）；在随机 208,000 条长链（12 至 24 笔，P8 与 P16 各 104,000 条）上将与主干的分歧由 62,455 条（30.026%，分母 208,000）降至 59,470 条（28.591%，分母 208,000），净减少 2,985 条（减少 4.779%，分母 62,455）。
2. **B 项（第 14 项：确认笔并入的包含判定与次数上限）**：核实主干特征序列包含（`Segment.lean:68` `pushFeature` 调用 `Kline.lean:35` `hasInclusion` 与 `Bar.lean:19` `Bar.contains`）采用**闭包含**（`a.lo ≤ b.lo ∧ b.hi ≤ a.hi`，端点相等算包含）；`SegLand` 的确认笔并入 `editConfirmOnce` / `sweep1` 直接沿用同一闭包含谓词 `Bar.contains` 且**封顶一次（不递归）**。同时将「双端严格包含（封顶一次）」（`traceSegLandStrict`）与「递归闭包含」（`traceSegLandSweep`）作为备选登记并证出一致域定理与分歧读数。本步新发现：**在定稿 `SegLand`（`V12b`）下，递归闭包含 `traceSegLandSweep` 会破坏原始切片有效 `RawValidAll`**，在随机 12 至 24 笔长链中检出 2 条坏开放段，最短反例仅 15 笔（`DOWN [4, 3, 4, 1, 5, 2, 4, 1, 5, 3, 8, 7, 8, 3, 4, 1]`，经内核定理 `witness_B_sweepBad15` 固化），从而在 `SegLand` 框架内排除了递归并入；双端严格包含 `traceSegLandStrict` 仍保留为合法备选选择。
3. **C 项（定稿候选 `SegLand` 与宇宙多态证明）**：将全部一般定理（原始切片有效、实际高低价与 K 线跨度保真、完整良构、一般延拓稳定、确定性、相对主干现行的一致域定理、并列与备选关系定理）全部推广到**任意宇宙 `P : Type u`**（消除第五步因 `Option` `do` 语法混绑导致的 `Type 0` 退化）。26 组判例全部通过（其中九个有原文依据格单列，实画四图 4/4、正文讨论五改图 5/5、其余 17 项 17/17、全表 26/26）。全量 12,377,622 链与随机 208,000 链的双向反事实归因均零未归类（`other = 0`）、零兜底（`fallback = 0`），并单列类别内部选择（确认笔端点相等闭包含 `onlyCBndEq` 占全量 0 至 5 价位、1 至 11 笔分歧的 351,372/1,097,066 即 32.028%，占随机 P8 与 P16、12 至 24 笔分歧的 14,220/59,470 即 23.911%）。
4. **D 项（只改主配置的替换补丁）**：补丁 `drafts/segland-main-only.patch.txt` 只改动 `formal_math/Chan/Defs/Base/Segment.lean` 且仅令 `cfg = .main` 走 `SegLand` 路径，原 `observeBreak`、`isExtremeVertex`、`segmentTrace.walk`、`Segment`、`Segment.toSeg`、`alternateRanges`、`parseSegments` 全部零改动。在独立替换副本上完成 5 目标（3,656 jobs）`--wfail` 冷编零错零告警；主干审计器 `fm_audit` 在全部 60 个内容模块上通过 `env`、`headers`、`shape` 三道门禁零红码；语句锁由第五步独审的「改 10、删 0、增 48」收紧为**「改 5、删 0、增 31」**（固定锁 3,424 → 重算锁 3,455）。任意宇宙形式化证明（`ChanExplore/SegLandPatchEquiv.lean`）证实其余三种 `SegRuleConfig` 在 `segmentBreak`、`nextSegment`、`segmentTrace`、`parseSegments` 上与基准逐点恒等，且打补丁后的 `.main` 无条件逐点等于 `segLandTrace` 并直接继承全部 `P : Type u` 一般定理。文档串按独审 R9 逐句改写并逐字节保留原 47 行引文；给出 `HISTORY.md` 与 `formalization.yaml`（B-6、B-9、B-2）的逐句对照建议稿。
5. **E 项（与 `#2500` 的衔接）**：两票对 `Instance.lean` 均零源码修改；在 `Segment.lean` 中源码改面几乎正交（本补丁不动 `Segment.toSeg`、`alternateRanges`、`parseSegments`）。`#2500` 的 `Segment.toSeg` 与 `parseSegments.go` 代码在本补丁之后完全适用，但 `#2500` 证明模块 `Chan/Proofs/RealEndpoints.lean` 中的 `parse_records_exact` 对 `cfg = .main` 依赖旧 `segmentTrace.walk` 的无条件方向交替引理 `walk_ok`，需要针对 `.main` 改以合法输入前提（共端链、双向几何、合法起点）并复用本步 `segLandTrace_wellformed`（三条非主配置仍无条件成立）。建议**先合入 `#2474`，再合入 `#2500`**。
6. **公理与静态卫生**：全步新增 6 个 Lean 模块共 876 条定理（公开 417 条，私有 459 条）全部经 `Lean.collectAxioms` 核查，仅依赖 `{propext, Classical.choice, Quot.sound}` 之子集（越界 0 条）；静态扫描 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern` 零命中。

---

## 二、A 项：第 12 项（起价并列时破哪个远端）

### 2.1 `V12b`（`SegLand`）全部一般定理已证出（`P : Type u` 及 `Type 0`）

第五步未给 `V12b` 证出一般定理，原因是当起价与假设转折点 `tip` 并列的反向笔落入 `(base, L)` 间隙（破当前合并远端 `L` 但未破原始首笔远端 `base`）时，首笔并入后 `mid` 段可能非空，无法沿用 `SegMin`（`V12a`）中 `mid = []` 的捷径。

本步在 `research/ChanExplore/SegLandBase.lean`、`research/ChanExplore/SegLand.lean` 与 `research/ChanExplore/SegLandMain.lean` 中，彻底去掉了 `D3` 证明里依赖的「反向笔不与 `tip` 并列（`cX.start ≠ tip` / `s.stop ≠ tip`）」前提，关键突破点有二：
1. 在确认前尾列无赢家引理（`rewrite_tail_no_winner_land`）中，当 `s.stop = tip` 时仍有 `liftL d.flip tip s.stop = s.stop = cX.start`，结合 `advances d tip cX.start = false` 与 `advances d cX.start x.stop = false` 的传递性即得 `advances d tip x.stop = false`，因此即使并列笔回查 `base2 = tip` 也不触发确认；
2. 在原始切片二态不变式 `LandInv` 中，`markTieBase` 的更新分支自带等号 `advances d L p.stop.pivot.extreme ∨ p.stop.pivot.extreme = L`，故 `advances d tip s.stop = false` 直接保证 `markTieBase` 推进至 `s`（`markTieBase_reaches_s`），无需 `s.stop ≠ tip`。

由此在任意宇宙 `P : Type u`、任意 `[LinearOrder P]` 上，使用与 `SegMin` 完全相同的输入前提（共端链 `pens.IsChain links`、双向几何 `∀ d', geometry d' pens`、合法起点 `start ≤ pens.length`），证毕定稿候选 `SegLand` 的全部四项一般定理，并经 `traceSegLand_eq_v12b`（`Type 0` 上逐点相等）直接导出第五步 `V12b` 的全部六条定理：

| 性质 | `SegLand`（任意宇宙 `P : Type u`） | 主干 `Segment P` 包装（`P : Type u`） | 第五步 `V12b` 桥接（`P : Type 0`） |
|:--|:--|:--|:--|
| 原始切片有效（含未完成段） | `segLand_rawValidAll`、`segLand_rawValid` | `segLandTrace_proj_eq`、`segLandTrace_segment_fields`、`segLandTrace_toSeg_extrema` | `v12b_rawValidAll`、`v12b_rawValid` |
| 延拓稳定（任意追加前缀单调） | `segLand_stable`、`segLand_stable_append`、`segLand_stable_endpoints` | `segLandTrace_confirmed_stable` | `v12b_stable`、`v12b_stable_append` |
| 确定性（燃料无关） | `walkLand_fuel_indep`、`segLand_deterministic` | `segLandTrace_deterministic` | `v12b_deterministic` |
| 完整良构性 | `segLand_wellformed` | `segLandTrace_wellformed` | `v12b_wellformed` |
| 26 组判例 | `segLand_all26_eq_d3`、`segLand_nine_sourced_cells`、`score_r2_segLand`（4/4、5/5、17/17、26/26） | `patchedTable26`、`patchedLesson79Highs` | `v12b_26_eq_d3`、`score_r2_v12b`（已由第五步验证） |

按本步选型原则（能证出 `V12b` 的一般定理就取它，否则退回 `SegMin`），**第 12 项定稿取 `V12b`（起价并列时回查原始首笔远端 `base`）**。

### 2.2 `V12b`（`SegLand`）、`SegMin`（`V12a`）与主干现行在并列输入上的精确关系

三种算法在第一种情况闭式扫描（`P : Type u`，共端链与双向几何前提下）形成清晰的三角强弱结构（定理见 `ChanExplore/SegLandRelations.lean`）：
- **主干 `scanMain`**：无论反向笔起价是否等于 `tip`，一律查 `advances d.flip base e`；
- **定稿 `SegLand`（`scanLand`）**：非并列反向笔（`p.start ≠ tip`）查当前合并远端 `L`（`advances d.flip L e`），起价并列反向笔（`p.start = tip`）查原始首笔远端 `base`（`advances d.flip base e`）；
- **第五步 `SegMin`（`scanTieL`）**：无论是否并列，一律查当前合并远端 `L`（`advances d.flip L e`）。

精确关系定理（全部 `P : Type u`）：
1. **单步强弱链（`step_confirm_strength`）**：在不变式 `advances d.flip base L = false`（`L` 相对 `base` 未落向 `d.flip` 侧，初始 `L = base` 满足且 `liftL` 恒保持）下，对任意反向笔 `p`，单步确认条件恒满足 `Main ⟹ SegLand ⟹ SegMin`。
2. **`SegLand` 与主干在纯并列输入上的恒等（`scanLand_eq_scanMain_of_noNonTieInGap`、`observeTieBase_noGap_eq_main_of_allTies`）**：只要沿途无非并列反向笔落入 `(base, L)` 开区间（特别地，当后续所有反向笔起价均与 `tip` 并列，即 `AllRevStartAtTip` 时），`observeTieBase` 与主干 `observeBreak` 逐点相等，二者均退化为只看原始 `base` 的 `scanMain`。
3. **`SegLand` 与 `SegMin` 的精确一致边界（`scanLand_eq_scanTieL_of_noTieInGap`、`observeTieBase_noGap_eq_observeTieL_of_noTieInGap`、`markTieBase_eq_markTieL_of_noTieInGap`）**：只要沿途无起价与 `tip` 并列的反向笔落入 `(base, L)` 间隙（即破 `L` 但未破 `base`），则 `SegLand` 与 `SegMin` 不仅第一种确认结果相同，连首笔并入标记 `markTieBase` 与 `markTieL` 也逐点相同。

最短内核见证（`ChanTest/Step6Verify.lean`，经真实 K 线解析 `pensOfRat` 核验）：
- **6 笔纯并列破 `base`（`witness_A_tie6`）**：`UP [0, 1, 0, 2, 1, 2, 0]`。`SegLand = SegMin = Main = [(0, 3, some .noGap), (3, 6, none)]`，而 `D3 = [(0, 5, none)]`。三者一致允许并列破 `base` 确认，纠正了 `D3` 拒绝并列的偏差。
- **8 笔并列落入 `(base, L)` 间隙（`witness_A_gap8`，`SegLand ≠ SegMin` 最短见证）**：`UP [0, 1, 0, 2, 0, 2, 1, 2, 0]`。切点 3（价 2）后，首笔 `2 -> 0`（`base = 0`），其后笔 `2 -> 1` 将合并中心远端收窄为 `L = 1`，随后并列笔 `2 -> 0` 起价等于 `tip = 2`、终点等于 `base = 0`（破 `L = 1` 但未破 `base = 0`）。结果 `SegLand = Main = [(0, 7, none)]`，而 `SegMin = [(0, 3, some .noGap), (3, 8, none)]`。
- **分歧量化**：
  - 全量 0 至 5 价位、1 至 11 笔（分母 12,377,622 条链）：`SegLand ≠ SegMin` 共 **348,748** 条（2.818%）。
  - 随机 12 至 24 笔长链（分母 208,000 条链）：`SegLand ≠ SegMin` 共 **5,873** 条（2.824%），其中 P8 为 4,123/104,000（3.964%）、P16 为 1,750/104,000（1.683%）。

---

## 三、B 项：第 14 项（确认笔并入的包含判定）

### 3.1 与主干特征序列包含谓词的逐字对齐

核查主干基准源码：
- `Chan/Defs/Base/Segment.lean:68`（`pushFeature`）使用 `if hasInclusion a.range e.range then ...`；
- `Chan/Defs/Base/Kline.lean:35` 定义：`abbrev hasInclusion (a b : Bar P) : Prop := a.contains b ∨ b.contains a`；
- `Chan/Defs/Base/Bar.lean:19` 定义：`abbrev Bar.contains (a b : Bar P) : Prop := a.lo ≤ b.lo ∧ b.hi ≤ a.hi`。

因此主干特征序列处理采用**闭包含**（左端点或右端点相等均算包含）。`SegLand` 的确认笔并入（研究版 `sweep1` 与补丁版 `editConfirmOnce`）直接调用同一闭包含谓词 `a.range.contains b.range`（即确认笔 `a` 闭包含紧邻下一同向笔 `b`，定理 `main_hasInclusion_iff_bar_contains` 与 `sweep1_uses_bar_contains` 逐字对齐），且**封顶一次（不递归）**。

### 3.2 两项备选变体登记与对比

在保持 `SegLand` 其余规则（`V12b` 并列回查 `base`、第二种同笔先判分型、首笔并入、按确认时刻选段）完全不变的前提下，本步登记两项确认笔并入备选变体：
1. **备选 1：双端严格包含（封顶一次）`traceSegLandStrict` / `runSegLandStrict`**（要求 `a.range.lo < b.range.lo ∧ b.range.hi < a.range.hi`）：
   - **26 组判例**：满分（`score_r2_segLandStrict`：4/4、5/5、17/17、26/26）。
   - **一致性与性质**：全量 12,377,622 链与随机 208,000 链实测 `RAW_BAD = 0/0`、`REWRITES = 0`（第五步独审亦在 `SegMin` 底上证出其四项一般定理）；因此闭包含与严格包含均满足 26 格及四项一般性质，**闭包含属于第 14 项的类别内部选择**，选取理由为与主干特征序列包含谓词 `Bar.contains` 统一。
   - **一致域定理（`P : Type u`）**：`sweep1_eq_sweep1Strict_of_noBoundaryEq`、`traceSegLand_eq_strict_of_noBoundaryEq`、`runSegLand_eq_strict_of_noBoundaryEq` 证明：沿轨迹每步第一种确认笔与其紧邻下一同向笔不出现「闭包含且左端或右端相等」（`NoStrictConfirmDiffPath`）时，`traceSegLand = traceSegLandStrict`。
   - **分歧条数与最短见证**：
     - 全量 0 至 5 价位、1 至 11 笔（分母 12,377,622）：`SegLand ≠ SegLandStrict` 共 **380,722** 条（3.076%）；其中 `SegLandStrict ≠ Main` 为 757,690 条（6.121%），较 `SegLand ≠ Main`（1,097,066 条，8.863%）少 339,376 条。
     - 随机 12 至 24 笔长链（分母 208,000）：`SegLand ≠ SegLandStrict` 共 **19,049** 条（9.158%，P8 为 11,987/104,000 即 11.526%，P16 为 7,062/104,000 即 6.790%）；`SegLandStrict ≠ Main` 为 48,375/208,000（23.257%）。
     - 最短内核见证（`witness_B_strict9`，9 笔）：`UP [0, 1, 0, 2, 1, 2, 0, 1, 0, 2]`。`SegLand = [(0, 3, some .noGap), (3, 8, none)]`，`SegLandStrict = Main = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)]`。确认笔（下标 5，价 `[0, 2]`）与下一同向笔（下标 7，价 `[0, 1]`）共享底端点 0，闭包含触发并入而双端严格包含不触发。

2. **备选 2：递归闭包含 `traceSegLandSweep` / `runSegLandSweep`**（对确认笔连续反复闭包含吞并后续同向笔 `reduceB`）：
   - **26 组判例**：满分（`score_r2_segLandSweep`：4/4、5/5、17/17、26/26）。
   - **关键否决发现（原始切片有效性失效）**：在随机 12 至 24 笔长链中，`traceSegLandSweep` 出现 **2 条坏开放段（`RAW_BAD = 0/2`）**，最短反例仅 **15 笔**（比第四步 `D3` 的 16 笔反例更短），已由内核定理 `witness_B_sweepBad15` 固化：`DOWN [4, 3, 4, 1, 5, 2, 4, 1, 5, 3, 8, 7, 8, 3, 4, 1]` 上，`runSegLandSweep` 输出 `[(0, 3, some .noGap), (3, 8, some .noGap), (8, 15, none)]`，其末段 `(8, 15, none)` 在原笔列上不满足 `RawSegValid`（`¬ RawSegValid pB_sweepBad15 (8, 15, none)`）；同一输入上 `SegLand`（封顶一次）全部输出均满足 `RawSegValid`。由此，**在定稿 `SegLand` 框架内，确认笔并入「封顶一次（不递归）」不再只是任意边界选择，而是由原始切片有效性 `RawValidAll` 直接逼出**。
   - **一致域定理（`P : Type u`）**：`sweep1_eq_sweep_of_noSecondContain`、`traceSegLand_eq_sweep_of_noSecondContain`、`runSegLand_eq_sweep_of_noSecondContain` 证明：沿轨迹每步确认笔一次并入后的新笔不再闭包含再下一同向笔（`NoSecondContainPath`）时，`traceSegLand = traceSegLandSweep`。
   - **分歧条数与最短见证**：
     - 全量 0 至 5 价位、1 至 11 笔（分母 12,377,622）：`SegLand ≠ SegLandSweep` 共 **61,876** 条（0.500%）；`SegLandSweep ≠ Main` 为 1,075,934/12,377,622（8.693%）。
     - 随机 12 至 24 笔长链（分母 208,000）：`SegLand ≠ SegLandSweep` 共 **8,577** 条（4.124%，P8 为 5,060/104,000 即 4.865%，P16 为 3,517/104,000 即 3.382%）；`SegLandSweep ≠ Main` 为 57,891/208,000（27.832%）。
     - 最短分歧内核见证（`witness_B_sweep11`，11 笔）：`UP [0, 1, 0, 2, 1, 2, 0, 1, 0, 1, 0, 2]`。`SegLand = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]`，`SegLandSweep = [(0, 3, some .noGap), (3, 10, none)]`。

---

## 四、C 项：定稿候选 `SegLand` 及其定理与 20 项登记表

### 4.1 `SegLand` 定义与相对主干的全部改动点

`SegLand` 定义在 `research/ChanExplore/SegLandBase.lean` 与 `research/ChanExplore/SegLandMain.lean`（均在任意宇宙 `P : Type u`、任意 `[LinearOrder P]` 上），主入口为：
- 工作轨迹：`FM33.SegLand.traceSegLand : List (Pen P) → Nat → List (Row P)`；
- 接入主干 `Segment P` 的轨迹：`FM33.SegLand.Main.segLandTrace : List (Pen P) → Nat → List (Segment P)`（对每条工作行用原笔切片 `rawSlice pens r.seg.firstPen r.endVertex` 经主干 `segmentOfPens` 重建）；
- 接入 M4 交替序列：`FM33.SegLand.Main.segLandParseSegments : List (Pen P) → Nat → AltSeq P`。

相对主干现行 `.main`，`SegLand` 的全部语义改动精确对应独审 20 项登记表中的 6 个条目（其余 14 项与主干相同或为适配基础设施）：
1. **项 2（第一种情况非并列确认基准）**：非并列反向笔按转折后同侧标准特征列（合并中心远端 `L`）形成转折确认，而非要求一律突破原始首笔终点 `base`（被第 79 课五格逼出，含九格中的 79 上、79 下、79 下改）；同时保持**项 12（起价与 `tip` 并列时回查原始 `base`）**与主干字面一致。
2. **项 4（第二种情况同笔冲突顺序）**：有缺口时同根笔先更新两特征栈，若两列分型信号均已出现即确认，否则才因该笔创原方向新极值撤回（被第 81 课图一 g、图二 g 两改图逼出）。
3. **项 10、11（第一种确认后的首笔并入与冻结传递）**：确认前未触发确认且终点落于当前 `L` 原向侧或相等处的最后反向笔，以保起换止拼接为下一工作列首笔并传递（被第 79 课上图、下图改、上图去并列甲乙四格逼出）。
4. **项 13、14（第一种确认后的确认笔单次闭包含并入）**：确认笔与紧邻下一同向笔满足主干闭包含谓词 `Bar.contains` 时合并一次，封顶一次不递归（是否并入被第 79 课下图实图逼出；一次封顶被 `SegLand` 下 15 笔原始切片失效反例 `witness_B_sweepBad15` 逼出；闭包含对双端严格包含为对齐主干 `Bar.contains` 的类别内部选择）。
5. **项 17（多候选竞争次序）**：改为按最早可确认观察前缀优先、同前缀取较短候选，替换旧主干在整条已知输入上按较短切点优先（旧主干与按位置版 `V17` 均存在 12 笔 / 13 笔延拓改写反例，由延拓稳定性逼出）。
6. **项 5、20（原笔切片与坐标映射）**：工作列并笔后经 `shift` 映射回原始笔下标区间，用原始笔切片经 `segmentOfPens` 构造主干 `Segment P`，从而 `Segment.toSeg` 保持原切片真实极值与跨度（被第 79 课实际高点及主干接口要求逼出）。

### 4.2 全部一般定理（`P : Type u`）与 26 组判例汇总

全部一般定理均已脱离 `Type 0` 限制，经 `logs/signatures.log` 核实全部带宇宙参数 `u`：
- **26 组判例（`ChanTest/Step6Verify.lean`）**：
  - **九个有原文依据格单列（`segLand_nine_sourced_cells`）**：
    - 实画四图（4/4）：`79-上图` 得 `[(0, 3, N), (3, 8, N), (8, 11, O)]`；`79-下图` 得 `[(0, 3, N), (3, 10, O)]`；`81-1a` 得 `[(0, 9, O)]`；`81-2a` 得 `[(0, 9, O)]`。
    - 正文明确讨论五改图（5/5）：`79-下图改` 得 `[(0, 3, N), (3, 8, N), (8, 11, O)]`；`81-1d` 得 `[(0, 9, O)]`；`81-2d` 得 `[(0, 9, O)]`；`81-1g` 得 `[(0, 3, F), (3, 6, N), (6, 9, O)]`；`81-2g` 得 `[(0, 3, F), (3, 6, N), (6, 9, O)]`。
  - **其余 17 项派生格（17/17）**：`segLand_all26_eq_d3` 与 `score_r2_segLand` 内核验证 26/26 全中。
  - **第 79 课实际高低点保真（`segLand_lesson79_actual_highs`）**：第二段在 `segLandTrace` 与 `segLandParseSegments` 出口均保留真实值域 `[4, 12]`（上图、去并列甲）、`[2, 10]`（下图、下图改）、`[8, 24]`（去并列乙）。
- **原始切片有效（`P : Type u`）**：`segLand_rawValidAll`、`segLand_rawValid`、`segLandTrace_proj_eq`、`segLandTrace_length_eq`、`segLandTrace_segment_fields`、`segLandTrace_toSeg_extrema`。
- **延拓稳定（`P : Type u`）**：`walkLand_stable`、`segLand_stable`、`segLand_stable_append`、`segLand_stable_endpoints`、`segLandTrace_confirmed_stable`。
- **确定性（`P : Type u`）**：`walkLand_fuel_indep`、`segLand_deterministic`、`segLandTrace_deterministic`。
- **良构性（`P : Type u`）**：`segLand_wellformed`、`segLandTrace_wellformed`。

### 4.3 与主干现行的分歧读数、成因归类（单列类别内部选择）与一致域定理

#### 分歧总表（全量与随机双验证）

交叉校验项与第五步逐数一致：全量 `SM != Main = 1,431,622`、`D3 != Next = 13,884`；随机 `SM != Main = 62,455`、`D3 != Next = 5,915`。`SegLand` 在全部 12,377,622 全量链与 208,000 随机链上 `RAW_BAD = 0/0`、`REWRITES = 0`。

| 样本范围与分母 | `SegLand ≠ Main` | `SegLand ≠ SegMin` | `SegLand ≠ Strict` | `SegLand ≠ Sweep` | `Strict ≠ Main` | `Sweep ≠ Main` |
|:--|:--|:--|:--|:--|:--|:--|
| 全量 0..5, 1..11 笔（分母 12,377,622） | 1,097,066 (8.863%) | 348,748 (2.818%) | 380,722 (3.076%) | 61,876 (0.500%) | 757,690 (6.121%) | 1,075,934 (8.693%) |
| 随机 P8, 12..24 笔（分母 104,000） | 30,808 (29.623%) | 4,123 (3.964%) | 11,987 (11.526%) | 5,060 (4.865%) | 23,846 (22.929%) | 29,894 (28.744%) |
| 随机 P16, 12..24 笔（分母 104,000） | 28,662 (27.560%) | 1,750 (1.683%) | 7,062 (6.790%) | 3,517 (3.382%) | 24,529 (23.586%) | 27,997 (26.920%) |
| 随机合计 P8+P16（分母 208,000） | 59,470 (28.591%) | 5,873 (2.824%) | 19,049 (9.158%) | 8,577 (4.124%) | 48,375 (23.257%) | 57,891 (27.832%) |

#### 成因归类与类别内部选择单列（双向反事实，零未归类 `other = 0`、零兜底 `fallback = 0`）

针对第五步独审 R2/R6 指出「不能把类别内部选择混入被逼成因」，本步将 F 类拆为 `F_scan`（第一种非并列笔破合并中心 `L` 不破 `base`）与 `F_absorb`（首笔并入改变后段），并将 C 类拆为 `C_strict`（确认笔双端严格包含）与 `C_bndEq`（确认笔端点相等闭包含，属第 14 项类别内部选择）；当同一步同时触发首笔并入与确认笔并入时，采用双向反事实（分别单独关闭首笔并入与单独关闭确认笔并入）消除顺序依赖。

| 归因项（含子因与类别内部选择） | 全量分歧占比（分母 1,097,066，范围 0..5, 1..11 笔） | 随机分歧占比（分母 59,470，范围 P8+P16, 12..24 笔） | 最短受检 K 线见证（`ChanTest/Step6Verify.lean`） |
|:--|:--|:--|:--|
| 单因 F（含 `F_scan` 与 `F_absorb`） | 562,952 (51.314%) | 26,401 (44.394%) | 见下两行 |
| 其中 `onlyFScan`（非并列破 `L` 不破 `base`） | 562,952 (51.314%) | 25,918 (43.582%) | 8 笔 `UP [0,1,0,3,0,2,1,2,0]`（`witness_C_onlyFScan8`） |
| 其中 `onlyFAbsorb`（纯首笔并入改变后段） | 0 (0.000%) | 483 (0.812%) | 13 笔 `UP [4,5,3,8,3,7,5,7,4,6,0,3,0,5]`（`witness_C_onlyFAbsorb13`） |
| 单因 C（含 `C_strict` 与 `C_bndEq`） | 523,680 (47.735%) | 28,831 (48.480%) | 见下两行 |
| 其中 `onlyCStrict`（确认笔双端严格包含） | 172,308 (15.706%) | 14,611 (24.569%) | 9 笔 `UP [0,1,0,3,1,3,0,2,1,3]`（`witness_C_onlyCStrict9`） |
| **其中 `onlyCBndEq`（类别内部选择：端点相等闭包含）** | **351,372 (32.028%)** | **14,220 (23.911%)** | **9 笔 `UP [0,1,0,2,1,2,0,1,0,2]`（`witness_B_strict9`）** |
| 单因 S（第二种同笔顺序） | 2,076 (0.189%) | 1,184 (1.991%) | 9 笔 `UP [0,1,0,3,2,3,0,2,1,4]`（`witness_C_onlyS9`） |
| 单因 T（按确认时刻选候选） | 0 (0.000%) | 871 (1.465%) | 12 笔 `DOWN [8,1,2,0,6,4,5,0,4,0,5,0,8]`（`witness_C_onlyT12`） |
| 多因共同作用 `multi` | 8,358 (0.762%) | 2,183 (3.671%) | 11 笔 `UP [0,1,0,3,1,3,2,3,0,1,0,2]`（`witness_C_multi11`） |
| 未归类 `other` / 对称兜底 `fallback` | 0 (0.000%) / 0 | 0 (0.000%) / 0 | 无 |

注：在全量 8,358 条 `multi` 中，2,466 条（占全量分歧 0.225%，分母 1,097,066）含 `C_strict`，5,892 条（占全量分歧 0.537%，分母 1,097,066）含 `C_bndEq`。随机长链按价域分拆可见，小价域更容易撞出端点相等：P8 上 `onlyCBndEq` 为 8,896/30,808（28.876%）、`onlyCStrict` 为 6,384/30,808（20.722%）；P16 上 `onlyCBndEq` 降为 5,324/28,662（18.575%），低于 `onlyCStrict` 的 8,227/28,662（28.704%）。

#### 一致域定理（`ChanExplore/SegLandRelations.lean`，任意宇宙 `P : Type u`）

`segLandTrace_eq_main_of_agreePath`（沿轨迹版）、`segLandTrace_eq_main_of_globalAgree`（全局非递归后缀版）与 `runSegLand_eq_main_of_agreePath` 证明：在共端链、双向几何与合法起点前提下，只要沿途不触发四项成因（`NoFirstIncScanLand`、`NoSecondConflictLand`、`noTimePos`、`noConfirmAbsorb`），定稿候选 `segLandTrace pens start` 与主干现行 `segmentTrace .main pens start` 在 `List (Segment P)` 级逐段逐字段完全相等。

### 4.4 20 项登记表（定稿版，对应独审 R10 编号）

下表以第三步独审 R8 与第五步独审 R10 的 20 行为键，逐项登记定稿候选 `SegLand` 相对主干现行 `.main` 的最终状态与证据指针。简记：`Base` = `ChanExplore/SegLandBase.lean`，`Land` = `ChanExplore/SegLand.lean`，`Main` = `ChanExplore/SegLandMain.lean`，`Rel` = `ChanExplore/SegLandRelations.lean`，`PatchEq` = `ChanExplore/SegLandPatchEquiv.lean`，`V6` = `ChanTest/Step6Verify.lean`，`A5` = `ChanTest/Step5CompareA.lean`，`T5` = `ChanTest/Step5Table26.lean`。

| 项 | 议题 | 定稿 `SegLand` 相对主干现行 `.main` 的状态 | 依据与定理或见证 |
|:--|:--|:--|:--|
| 1 | 分界分侧 | **相同**：假设转折点前后分侧起栈，不跨界合并 | `Segment.lean:154`、`Step5Variants.breakTieBase`；`A5.item1_8_9_entry_gate_none` |
| 2 | 第一种的确认基准 | **改**：非并列反向笔按转折后同侧标准列合并中心远端 `L` 形成转折确认（被 79 课五格逼出，含九格中 79 上、下、下改） | `A5.item2_witness_79_upper`、`T5.v2_diffs_and_eq`、`V6.witness_C_onlyFScan8`、`Base.observeTieBase_noGap_eq_scanLand` |
| 3 | 第二特征列 | **相同**：按反向处理同侧包含，第三元素回补不降级为第一种 | `Segment.lean:122`、`observeBreakMain` |
| 4 | 第二种同笔冲突 | **改**：有缺口时同笔先更新两栈并判两列分型，未确认才因本笔创新极值撤回（被 81 课 1g、2g 两改图逼出） | `A5.item4_witness_81_g`、`T5.v4_diffs_and_eq`、`V6.witness_C_onlyS9` |
| 5 | 实际价域 | **相同接口，已补齐**：输出主干 `Segment P` 携原始笔切片，`Segment.toSeg` 保留原覆盖真实高低点与 K 线跨度 | `Main.segLandTrace_toSeg_extrema`、`V6.segLand_lesson79_actual_highs`、`Patched26.patchedLesson79Highs` |
| 6 | 合法段门 | **相同门禁**：对工作列段与投回原列的原始切片均经主干 `segmentOfPens` 构造；H、G、合法起点下零丢行且原切片全合法 | `Land.segLand_rawValidAll`、`Main.segLandTrace_proj_eq`、`Main.segLandTrace_segment_fields` |
| 7 | 稳定、确定、良构 | **改（补齐）**：旧主干追加可改写（12 笔反例）；`SegLand` 在任意宇宙 `P : Type u` 具备延拓稳定、确定性、良构性 | `A5.item7_main_rewrite_12pen`、`Land.segLand_stable`、`Base.segLand_deterministic`、`Base.segLand_wellformed`、`Main.segLandTrace_confirmed_stable` |
| 8 | 分界前归并方向 | **相同**：按原段固定方向回溯合并（不采改方向的 D1） | `Segment.lean:65,79` `pushFeature`、`stdFeatureSeq` |
| 9 | 缺口的元素和时机 | **相同**：左末标准元素对转折后原首笔当下判，点接触不算缺口（不采延迟判 D2） | `Segment.lean:60,154` `hasFeatureGap` |
| 10 | 首笔并入 | **改**：第一种确认后对确认前被含反向笔执行保起换止首笔并入（被 79 上、下改、上甲、上乙四格逼出） | `A5.item10_witness_79_upper`、`T5.v10_diffs_and_eq`、`Base.cutAtLand`、`V6.witness_C_onlyFAbsorb13` |
| 11 | 首笔冻结和传递 | **改（随项 10 引入）**：在确认前缀上冻结首笔并入处方并传递给后段（实现采用 `markFirstAbsorb` + `splicePen?`） | `Base.locate_land_all`、`Base.cutAtLand_located`、`Base.cutAtLand_apply_good` |
| 12 | 突破笔起价并列 | **相同（定稿取 `V12b`）**：允许起价与 `tip` 并列的反向笔确认，但须严格突破原始首笔终点 `base`（不破 `base` 仅破 `L` 不确认） | `V6.witness_A_tie6`、`V6.witness_A_gap8`、`Rel.observeTieBase_noGap_eq_main_of_allTies`、`Rel.step_confirm_strength`、`Land.segLand_rawValidAll`、`Land.segLand_stable` |
| 13 | 确认笔并入 | **改**：第一种确认后检查确认笔与紧邻下一同向笔包含并入（被 79 下实图逼出） | `A5.item13_witness_79_lower`、`T5.v13_diffs_and_eq`、`V6.witness_C_onlyCStrict9` |
| 14 | 并入边界和次数 | **改（随项 13 引入）**：**闭包含**（对齐主干 `Bar.contains`，属类别内部选择，严格版登记为备选）且**封顶一次（不递归）**（在 `SegLand` 下递归版被 15 笔原始切片失效反例排除） | `Rel.main_hasInclusion_iff_bar_contains`、`Rel.sweep1_uses_bar_contains`、`Rel.traceSegLand_eq_strict_of_noBoundaryEq`、`Rel.traceSegLand_eq_sweep_of_noSecondContain`、`V6.witness_B_strict9`、`V6.witness_B_sweep11`、`V6.witness_B_sweepBad15` |
| 15 | 第二种确认后不改写 | **相同**：`.secondFractal` 确认后首笔与确认笔均不改写 | `A5.item15_second_no_rewrite`、`Segment.patched.lean` `atTimeMain` 与 `walkMain` |
| 16 | 双栈和锁存 | **相同**：原段方向与反向各一栈，两分型信号分别锁存，`.secondFractal` 须两者皆真（冲突次序归项 4） | `Segment.lean:121-127`、`observeBreakMain` |
| 17 | 候选竞争 | **改**：按最早可确认观察前缀优先、同前缀取较短候选（旧主干与按位置版 `V17` 均被延拓稳定性排除） | `A5.item17_v17_rewrite_and_cause4_13pen`、`V6.witness_C_onlyT12`、`Land.segLand_stable` |
| 18 | 首段起点 | **相同**：由调用者指定 `start`，不自动搜索极值起点，越界返回空 | `A5.item18_start_ge_len_empty`、`Base.segLand_wellformed` |
| 19 | 开放尾段 | **相同规则**：无确认候选时取当前工作列最长合法奇数段，投回原列构造开放尾段 | `A5.item19_openRow_eq_main_fallback`、`Base.openRow_spec_u` |
| 20 | 原笔、工作列与坐标 | **改（随项 10、13 引入）**：用单调坐标映射 `pos` / `shift` 将工作列半开切片投回原始笔列经 `segmentOfPens` 构造 `Segment P` | `PatchEq.patched_segmentTrace_main_eq_segLandTrace`、`Main.rawSegmentOfRowLand_of_valid` |

---

## 五、D 项：只改主配置的替换补丁、配置不变证明、替换试验、语句锁差分、文档串与台账建议稿

### 5.1 替换补丁设计（只改 `.main`、零自定义结构体、保持宇宙多态）

补丁文件：`drafts/segland-main-only.patch.txt`（289 行 unified diff，仅修改 `formal_math/Chan/Defs/Base/Segment.lean`，经 `patch --dry-run` 零模糊度验证）。

设计要点（逐项回应第五步独审 R8、R9、R11）：
1. **严格隔离非主配置**：`observeBreak`、`isExtremeVertex`、`segmentTrace.walk`、`Segment`、`Segment.penSpan`、`Segment.toSeg`、`standardizeSegment`、`segmentOfPens`、`alternateRanges`、`parseSegments` 的定义体**一字不改**。仅在 `segmentBreak`、`nextSegment`、`segmentTrace` 三处入口先判 `if cfg = .main` 分派至新逻辑，否则走原封不动的原路径。
2. **极简新增辅助定义**：不定义自定义 `structure`（用标准积类型 `Pen P × Nat` 替代第五步的 `SegMinCut`，消去 17 条结构辅助锁），内联单行胶水（`segMinSizes`、`shiftPos`、`cutFirstAbsorb`、`sweepConfirmOnce`），仅在 `@[expose] public section` 中新增 6 个职责单一的定义：`observeBreakMain`、`splicePen?`、`markFirstAbsorb`、`editConfirmOnce`、`atTimeMain` 与 `segmentTrace.walkMain`。
3. **宇宙多态保留**：全部使用显式模式匹配（不使用跨宇宙 `Option` `do` 块），经 `logs/patched26.log` 核验，`observeBreak`、`observeBreakMain`、`segmentBreak`、`splicePen?`、`markFirstAbsorb`、`editConfirmOnce`、`atTimeMain`、`nextSegment`、`segmentTrace`、`segmentTrace.walk`、`segmentTrace.walkMain`、`parseSegments`、`segmentBase` 全部保留 `.{u_1}` 多态签名。

### 5.2 三条非主配置不变与主配置等价的形式化证明（`P : Type u`）

`research/ChanExplore/SegLandPatchEquiv.lean` 将补丁中的 9 个新增/修改定义原样置于命名空间 `FM33.SegLand.Patched`（经脚本逐字节校验与 `drafts/Segment.patched.lean` 代码体 100% 一致），在同一环境中与未改动的基准主干 `Chan.Defs.Base.*` 及研究定稿 `FM33.SegLand.Main.*` 证毕以下全部任意宇宙定理：
- **三条非主配置全称不变（`P : Type u`）**：
  - `patched_segmentBreak_eq_base_of_ne_main`：`cfg ≠ .main → segmentBreak cfg = Base.segmentBreak cfg`
  - `patched_nextSegment_eq_base_of_ne_main`：`cfg ≠ .main → nextSegment cfg = Base.nextSegment cfg`
  - `patched_segmentTrace_eq_base_of_ne_main`：`cfg ≠ .main → segmentTrace cfg = Base.segmentTrace cfg`
  - `patched_parseSegments_eq_base_of_ne_main`：`cfg ≠ .main → parseSegments cfg = Base.parseSegments cfg`
  - `patched_three_nonmain_arms_unchanged`：对 `⟨.thirdPenBreaksFirst, .extremeVertex⟩`、`⟨.anyThreePens, .eachTurningPoint⟩`、`⟨.anyThreePens, .extremeVertex⟩` 三条非主配置逐一展开证明 `segmentTrace` 与 `parseSegments` 替换前后逐点相等。
- **主配置无条件等价与全套性质迁移（`P : Type u`）**：
  - `patched_segmentBreak_main_eq_breakTieBase`：`segmentBreak .main = breakTieBase`
  - `patched_segmentTrace_main_eq_segLandTrace`：`segmentTrace .main pens start = segLandTrace pens start`（无前提，对任意 `pens`、`start` 成立）
  - `patched_parseSegments_main_eq_segLandParseSegments`：`parseSegments .main pens start = segLandParseSegments pens start`
  - 由此直接导出打补丁后主配置在任意宇宙 `P : Type u` 上的 `patched_main_segment_fields`、`patched_main_toSeg_extrema`、`patched_main_wellformed`、`patched_main_confirmed_stable`、`patched_main_deterministic`。

### 5.3 独立替换试验与四配置对照实测

在独立副本 `build/replace_trial/`（从 `0e3f7ebcc2` 完整复制，仅软链只读 Mathlib `packages`）：
1. **基准冷编与基准锁校验**：`lake build --wfail` 完成 3,656 jobs 零错零告警（`logs/baseline-build.log`）；`fm_audit env` 审过全部 60 个内容模块（较第五步独审 59 模块新增了主干已合入的 `Chan.Proofs.ScanLoopTight`），返回 `["result","env","green",60]`、`findings: 0`，固定锁 3,424 条与重算锁 3,424 条 0 改 0 删 0 增（`logs/lock-baseline.log`）。
2. **打补丁后冷编与三道审计门禁**：清空 `.lake/build` 后施补丁执行 `lake build --wfail`，全部 5 个默认目标（`Chan`、`ChanTest`、`ChanDyn`、`ChanChallenge`、`ChanExplore`）3,656 jobs 零失败零告警（`logs/replace-build.log`）。主干审计器 `fm_audit` 三道门禁全部绿灯：`env` 对全部 60 模块返回 `green`、0 条 finding（`logs/lock-diff.log`）；`headers` 对 `Chan.Defs.Base.Segment` 返回 `green`（`logs/headers-segment.log`）；`shape` 对 `Chan.Defs.Base.Segment` 返回 `green`（`logs/shape-segment.log`）。
3. **补丁后 26 格与高点内核核验**：`drafts/Patched26.lean` 直接导入打补丁后的 `Chan.Defs.Base.Instance`，内核 `decide +kernel` 验证 `patchedTable26`（26/26 全中）与 `patchedLesson79Highs`（`[4,12]`、`[2,10]`、`[4,12]`、`[8,24]`），日志见 `logs/patched26.log`。
4. **四配置替换前后实测对照（`logs/arms-before.log` vs `logs/arms-after.log`）**：在 `tie6`、`gap8`、`confirm9`、`second9`、`sweep11`、`mainRw12`、`time13` 七组代表例上，三条非主配置替换前后输出逐字完全相同；只有 `.main` 在 `confirm9`、`second9`、`sweep11`、`mainRw12`、`time13` 上切换为 `SegLand` 结果（在 `tie6` 与 `gap8` 上 `.main` 亦与基准一致）。

### 5.4 语句锁差分（与第五步独审「改 10、删 0、增 48」对读）

用主干自带 `fm_audit` 对基准与替换副本全部 60 个内容模块重算语句锁（完整输出见 `logs/lock-diff.log`）：
- **基准固定锁**：3,424 条；**替换后重算锁**：3,455 条。
- **改（5 条）**：
  1. `Chan.Defs.Base.nextSegment`
  2. `Chan.Defs.Base.nextSegment.match_1`
  3. `Chan.Defs.Base.nextSegment.match_3`
  4. `Chan.Defs.Base.segmentBreak`
  5. `Chan.Defs.Base.segmentTrace`
- **删（0 条）**：无。
- **增（31 条）**：
  - `atTimeMain` 族（5 条）：`Chan.Defs.Base.atTimeMain`、`atTimeMain.match_1`、`atTimeMain.match_3`、`atTimeMain.match_5`、`atTimeMain.match_7`；
  - `editConfirmOnce` 族（8 条）：`Chan.Defs.Base.editConfirmOnce`、`editConfirmOnce._f`、`editConfirmOnce._sunfold`、`editConfirmOnce._unsafe_rec`、`editConfirmOnce.match_1`、`editConfirmOnce.match_3`、`editConfirmOnce.match_5`、`editConfirmOnce.match_7`；
  - `markFirstAbsorb` 族（4 条）：`Chan.Defs.Base.markFirstAbsorb`、`markFirstAbsorb._f`、`markFirstAbsorb._sunfold`、`markFirstAbsorb._unsafe_rec`；
  - `nextSegment` 新增匹配器（1 条）：`Chan.Defs.Base.nextSegment.match_5`；
  - `observeBreakMain` 族（4 条）：`Chan.Defs.Base.observeBreakMain`、`observeBreakMain._f`、`observeBreakMain._sunfold`、`observeBreakMain._unsafe_rec`；
  - `segmentTrace.walkMain` 族（6 条）：`Chan.Defs.Base.segmentTrace.walkMain`、`walkMain._f`、`walkMain._sunfold`、`walkMain._unsafe_rec`、`walkMain.match_1`、`walkMain.match_3`；
  - `splicePen?` 族（3 条）：`Chan.Defs.Base.splicePen?`、`splicePen?._proof_1`、`splicePen?._proof_2`。

**与第五步独审「改 10、删 0、增 48」的对读说明**：
1. **改锁由 10 条降至 5 条**：第五步直接改动了 `observeBreak`，导致 `observeBreak.{_f,_sunfold,_unsafe_rec,match_3,match_5}` 5 条锁被改，还连带造成源码未动的 `isExtremeVertex` 锁内引用的 `observeBreak.match_5` 偏移为 `match_7` 而误入改锁名单；本步保持 `observeBreak` 原封不动，以上 6 条全退出改锁名单（仅因 `nextSegment` 新增 `if cfg = .main` 支多出 1 条 `nextSegment.match_3` 变更，净减 5 条）。
2. **增锁由 48 条降至 31 条（净减 17 条）**：本步取消 `structure SegMinCut`（直省 17 条结构/递归子锁），并内联 `segMinSizes`、`shiftPos`、`cutFirstAbsorb`、`sweepConfirmOnce`（再省 7 条），新拆分出的 `observeBreakMain` 占 4 条、其余新增分支匹配器占 3 条，净减少 17 条。

### 5.5 文档串改写与引文逐字核验

本步严格按独审 R9（`AUDIT.md:115-129`）逐句改写了 `BreakConfirmRule`、`PivotRule`、`SegRuleConfig`、`SegRuleConfig.main`、`FeatureElem`、`featureSeq`、`observeBreak`、`segmentBreak`、`nextSegment`、`segmentTrace` 的文档串，并为新增的 6 个定义写了与实现严格一致的文档串（每句均为事实，不含「唯一」「最小」等未证断言，区分 `.main` 与非主配置，不把工作列并入、闭包含或并列规则写为博文原话）。同时用脚本逐字节核验：原 `Segment.lean` 中的全部 47 行 `[课号:行号]`（含 `[二级旁证 ...]`）引文行 100% 原样逐字保留并挂回语义对应的声明（`nextSegment` 的 `[071:38]` 与 `[079:58]` 留在 `nextSegment` 本身，不再错挂辅助定义）。

### 5.6 `HISTORY.md` 与 `formalization.yaml` 逐句对照建议稿

以下改动建议稿以当前最新 `main`（`0e3f7ebcc2`，已含 `#2504` 合入后的 `HISTORY.md` 与 `formalization.yaml`）为底本，对照独审 `AUDIT.md:131-140` 编写。仅建议修改涉及线段主配置的 B-6、B-9、B-2 三条（其余涉段条目经核查 B-5 述抽象四基底、B-27 述术语消歧、B-8 与 B-41 引原课谈读图误差，均不声称具体切点不变，无需改写）。注意：`formalization.yaml` 中 B-6、B-9、B-2 的 `citations` 与 `literal_lean_defs` 均保持原样不动。

#### 1. 条目 B-6（`HISTORY.md:10` 与 `formalization.yaml:458` 的 `history_revision`）

- **改前原文（`HISTORY.md:10` / `formalization.yaml:458`）**：
  > 线段划分在 Chan/Defs/Base/Segment.lean 写为输入“笔序列 + 起点”的确定性双情况状态机，同侧按方向归栈合并并写死 067:20 同特征序列内合并与 071:18,40,42 第一种情况分界点禁包含范围（仍按特征序列缺口分两种确认）；将 K 线跳空缺口统一退回 K 线层处理登记为项目形式化选择（并注明 064:26 原文列有突然逆势缺口当一段的另一种处理）。Chan/Audit/Literal/PenAndSegment.lean 的 b6_case1IgnoreBoundaryBanEquivLiteral 保留为忽略分界禁包含的字面比较靶。备注：特征序列合并方向须在 FM-33 开工前专裁（P1-1）；后续票 FM-33 前置专裁（#2474）。
- **改后建议稿（待 `#2474` 正式裁定落地时同步）**：
  > 线段划分在 Chan/Defs/Base/Segment.lean 以“笔序列 + 起点”为输入，按前侧末标准特征元素与转折后首笔之间是否存在缺口区分第一种与第二种情况，第一种分界两侧不跨界合并（对齐 067:20 与 071:18,40,42）。主配置 .main 按首次可确认观察前缀、同前缀较短候选选段；第一种非并列反向笔按同侧标准列形成转折确认，起价与假设转折点并列时仍须严格突破原始首笔终点 base，确认后执行首笔并入与确认笔单次闭包含并入（使用与特征序列包含同一谓词 Bar.contains，封顶一次不递归），并经坐标映射投回原始笔列经 segmentOfPens 构造 Segment；其余三种非主配置保持旧 observeBreak 与 nextSegment 路径不变。将 K 线跳空缺口统一退回 K 线层处理登记为项目形式化选择（并注明 064:26 原文列有突然逆势缺口当一段的另一种处理）。Chan/Audit/Literal/PenAndSegment.lean 的 b6_case1IgnoreBoundaryBanEquivLiteral 单独比较受限向上情形在原始分界位置的顶分型，不比较主线分段结果。特征序列合并方向与细则裁定详见 #2474（本条仅在 #2474 正式裁定通过并合入时替换旧“须专裁”表述）。
- **逐句事实依据**：
  - 「分界两侧不跨界合并、按缺口分两种」：`Segment.lean` `segmentBreak`、`stdFeatureSeq`、独审 R10 项 1/8/9；
  - 「`.main` 按首次可确认前缀选段、非并列按同侧标准列、并列查 `base`、首笔并入与确认笔单次闭包含并入、坐标投回原笔列」：`SegLandBase` / `SegLand` / `SegLandMain`、`SegLandPatchEquiv.patched_segmentTrace_main_eq_segLandTrace`、`Rel.main_hasInclusion_iff_bar_contains`、`V6.witness_B_sweepBad15`；
  - 「其余三种非主配置不变」：`PatchEq.patched_three_nonmain_arms_unchanged`、`logs/arms-before.log` vs `logs/arms-after.log`；
  - 「`b6_case1IgnoreBoundaryBanEquivLiteral` 仅比较受限向上情形原始分界顶分型，不比较主线分段」：独审 R8「字面靶」节（`AUDIT.md:111`）及 `AUDIT.md:135`。

#### 2. 条目 B-9（`HISTORY.md:13` 与 `formalization.yaml:717` 的 `history_revision`，及 `formalization.yaml:631` 的 `exact_proposition`）

- **改前原文（`HISTORY.md:13` / `formalization.yaml:717` 中涉及 `Segment.lean` 一句）**：
  > 主线 Chan/Defs/Base/Segment.lean 保持先破撤销优先级不变（对齐 071:30,32 与 070:48、078:42），Chan/Audit/Literal/OrderAndCenter.lean 的 b9_standardizedStrokeSegsAlwaysConnectedLiteral 与 b9_standardizedAlwaysConnectedLiteral 保留为独立字面否证靶，不得借字面六笔链宣称主线 Base/Segment.lean 断链（主线 segmentTrace 输出标准化后是否共端另归 FM-33 独立检验）。
- **改后建议稿（`HISTORY.md:13` / `formalization.yaml:717` 对应句）**：
  > 主线 Chan/Defs/Base/Segment.lean 在 .main 配置下，无缺口时遇原方向新极值先撤回，有缺口（第二种）时同笔先更新两列分型信号、未确认才因创新极值撤回（其余非主配置保持旧 observeBreak 先撤回顺序）；分段切点、原始覆盖凸包（Segment.toSeg）与端点即极值标准化视图（standardizeSegment）为三个不同对象。Chan/Audit/Literal/OrderAndCenter.lean 的 b9_standardizedStrokeSegsAlwaysConnectedLiteral 与 b9_standardizedAlwaysConnectedLiteral 保留为独立字面否证靶，不是主线 segmentTrace 的实现或证明，不得借字面六笔链宣称主线 Base/Segment.lean 断链。
- **改前原文（`formalization.yaml:631` `exact_proposition` 中“共享的特征序列真实破坏判定”一处）**：
  > 按 065:44,46、067:28,38、071:30,32,40,42 与 078:20,22,50,52 实现共享的特征序列真实破坏判定 segPairConfirmsDestructionBool（……第二种情况有缺口经 segTakeThroughNewExtreme 在首次创新高/新低后截停……）
- **改后建议稿（`formalization.yaml:631` 对应句）**：
  > 在独立字面模型 segPairConfirmsDestructionBool 中（按 065:44,46、067:28,38、071:30,32,40,42 与 078:20,22,50,52 编码，其第二种情况经 segTakeThroughNewExtreme 仅观察至包含首次新极值的前缀，该模型及其标准化连通靶不是主线 segmentTrace 的实现或证明）……
- **逐句事实依据**：
  - 「`.main` 无缺口先撤回、有缺口同笔先判两列分型」：`observeBreakMain`、第 81 课 `q81_1g`/`q81_2g`（`A5.item4_witness_81_g`、`V6.segLand_nine_sourced_cells`）、独审 `AUDIT.md:136`；
  - 「其余非主配置保持旧 `observeBreak`」：`PatchEq.patched_three_nonmain_arms_unchanged`；
  - 「切点、原覆盖凸包、标准化视图为三对象」：`Segment.toSeg`、`standardizeSegment`、`Main.segLandTrace_toSeg_extrema`、`AUDIT.md:136`；
  - 「`segPairConfirmsDestructionBool` 是独立字面模型，不调用 `segmentTrace`」：独审 `AUDIT.md:111,137`。

#### 3. 条目 B-2（`HISTORY.md:6`、`formalization.yaml:90,99,140`）

- **改前原文（`HISTORY.md:6` / `formalization.yaml:140`）**：
  > 答疑 019:1058“三段相连必有重叠”与正文 067:16 在 071:32 完整线段规则下均不作无条件恒真式，主线 Chan/Defs/ 中三段及相邻同向笔重叠一律显式写为数据判定谓词，并将回落不破前低 b2_upTripleNoBreakPriorLow 标为使相邻向上笔重合成立的充分加强前提。
- **改后建议稿（`HISTORY.md:6` / `formalization.yaml:140`，`title` 第 90 行与 `exact_proposition` 第 99 行同口径微调）**：
  > 在本条编码 071:32 等条件的独立字面模型下，答疑 019:1058“三段相连必有重叠”与正文 067:16 均不作无条件恒真式（此处未证明主线 segmentTrace 也给出该字面反例）；主线 Chan/Defs/ 中三段及相邻同向笔重叠一律显式写为数据判定谓词，并将回落不破前低 b2_upTripleNoBreakPriorLow 标为使相邻向上笔重合成立的充分加强前提。
- **逐句事实依据**：
  - `b2_lesson67SameUpSegAlwaysOverlapsLiteral` 等系 `Chan/Audit/Literal/OrderAndCenter.lean` 独立字面模型，未调用主线 `segmentTrace`，未证明新主线切段给出同款反例（独审 `AUDIT.md:111,138`）；`b2_upTripleNoBreakPriorLow` 充分条件保持原样。

---

## 六、E 项：与 `#2500` 的衔接分析（只分析）

依据 `evidence/issue2500.txt`、`/Volumes/AgentStorage/fm/tmp/fm-pre-2500-design/DESIGN.md`、`proto.patch.txt` 与 `proto/Chan/Proofs/RealEndpoints.lean`、`proto/ChanTest/Fm2500RealEndpoints.lean` 核查：

### 6.1 `Segment.lean` 与 `Instance.lean` 上的重叠面

1. **`Chan/Defs/Base/Instance.lean`**：两票均**零源码改动**。运行期调用链上，`segmentBase`（`Instance.lean:54-57`）默认 `cfg := .main` 调用 `parseSegments cfg (parsePens r (klineNormalize policy xs)) start`，串联 `#2474`（切点与原始笔切片）与 `#2500`（真实首尾端价写入 `Seg` 并透传进 `AltSeq`）。其余三个基底（`fractalDirectBase`、`klineOverlapBase`、`tickBase`）调用 `alternateRanges`，不经 `segmentTrace`，与 `#2474` 零重叠。
2. **`Chan/Defs/Base/Segment.lean`**：源码改面几乎正交。
   - 本补丁（`#2474`）修改文档串、新增 6 个 `.main` 辅助函数并改写 `segmentBreak`、`nextSegment`、`segmentTrace` 的 `.main` 分支；**完全不动** `Segment`、`Segment.penSpan`、`Segment.toSeg`、`standardizeSegment`、`segmentOfPens`、`isExtremeVertex`、`alternateRanges`、`parseSegments`。
   - `#2500`（`proto.patch.txt:51-163`）在 `Segment.lean` 仅有 4 个 hunk：在 `Segment.toSeg` 上新增 `segment_ends_inside` 并填充 `entry := s.a.start.pivot.extreme`、`exit := ((s.c :: s.more).getLast ...).stop.pivot.extreme`；在 `alternateRanges` 上新增 `alternateRanges_ends_inside` 并以区间两端填 `entry`/`exit`；将 `parseSegments` 改用保端价的 `parseSegments.go`。唯一文本邻接点是 `#2500` 的 hunk 2（原行 254-256 `segmentTrace.walk` 末尾之后紧插 `alternateRanges_ends_inside`）恰好紧邻本补丁在 `segmentTrace` 末尾新增的 `walkMain`，合并时仅需简单对齐上下文行，无语义冲突。

### 6.2 `#2500` 中 `Segment.toSeg`、`parseSegments` 与证明的适用性

1. **`Segment.toSeg` 改法完全适用**：本补丁已由任意宇宙定理 `patched_main_segment_fields` 与 `segLandTrace_segment_fields` 证明，打补丁后 `segmentTrace .main` 输出的每个 `Segment` 满足 `s.a :: s.b :: s.c :: s.more = rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)`，即段内笔列表就是原始笔切片。因此 `#2500` 的 `Segment.toSeg` 从 `s.a.start.pivot.extreme` 取真实入口价、从 `(s.c :: s.more).getLast.stop.pivot.extreme` 取真实出口价，以及 `segment_ends_inside` 证明，在本补丁之后 100% 直接适用，不会因工作列并笔读到假端价或丢极值。
2. **`parseSegments`（及其 `go`）实现代码完全适用**：`parseSegments.go` 只消费 `(segmentTrace cfg pens start).map Segment.toSeg`，在输入段列相邻方向交替时逐字段保留 `dir`、`range`、`source`、`entry`、`exit`。
3. **关键需适配点：`#2500` 证明模块 `Chan/Proofs/RealEndpoints.lean` 的 `parse_records_exact`（第 183-195 行）**：
   - 原 `#2500` 原型不带任何笔列输入前提，对任意 `cfg`、任意 `pens`、任意 `start` 经私有引理 `ofBreak`、`next_spec`、`walk_ok`（`RealEndpoints.lean:53-156`）证出 `(segmentTrace cfg pens start).IsChain (fun s t => s.a.dir ≠ t.a.dir)`，从而推出无条件 `parse_records_exact`。
   - 在本补丁之后：
     - 对三条非主配置 `cfg ≠ .main`，因 `segmentBreak`、`nextSegment`、`segmentTrace.walk` 与基准逐点不变，原 `next_spec`、`walk_ok` 与无条件 `parse_records_exact` **全部逐字继续成立**；
     - 但对 `cfg = .main`，`segmentTrace .main` 改走 `walkMain`，当输入为脱离共端链与双向几何的任意乱拼 `pens` 时，中间行若在原笔列上经 `segmentOfPens` 构造失败会被跳过，跳行后相邻输出段可能同向，因此**旧 `walk_ok` 证明不能直接用于 `cfg = .main` 且无前提版本不再对任意乱拼笔列成立**。
     - 适配方案清晰且成本低：在合法笔链前提（共端链 `pens.IsChain links`、双向几何 `∀ d', geometry d' pens`、合法起点 `start ≤ pens.length`）下，本步已证出任意宇宙定理 `patched_main_wellformed`（来自 `segLandTrace_wellformed`），保证 `segmentTrace .main pens start` 相邻段首尾相接且严格方向交替（`s₁.a.dir ≠ s₂.a.dir`），直接送入 `go_ok` 即得合法笔链上的 `parse_records_exact`（对 `.main` 与非主配置分段给出，或为所有配置在合法笔链前提下统一陈述）。
   - 经核查 `#2500` 其余四组定理（`priceDir?` 性质、全层端价继承、全层 `DivFrame` 构帧、仅改端价不改上层切点）及测试模块 `ChanTest/Fm2500RealEndpoints.lean`（直接构造 `AltSeq`，零调用 `segmentTrace`/`parseSegments`/`segmentBase`）均不依赖底层线段切法，不受本补丁影响。

### 6.3 合入先后建议

**建议先合入 `#2474`（只改 `.main` 的线段划分补丁），再合入 `#2500`（真实端价）**，理由如下：
1. **避免跨票破坏已合入证明**：若先合入 `#2500`，其刚合入的无前提 `RealEndpoints.parse_records_exact` 在 `#2474` 合入时会立刻因 `segmentTrace .main` 切换至 `walkMain` 而编译失败，迫使 `#2474` 的 PR 跨票修改 `#2500` 的证明文件；
2. **一次性在定稿主线上验收端价**：先合入 `#2474` 后，`Segment.toSeg` 与 `parseSegments` 仍为干净原样，`#2500` 直接在定稿 `segmentTrace .main` 基线上接入 `Segment.toSeg` 与 `parseSegments.go`，同步完成 `parse_records_exact` 对 `.main` 合法输入前提的适配并在新主线切点上一次验收真实端价；
3. **两票语句锁门禁职责清晰**：`#2474` 的语句锁变化集中于 `segmentBreak`/`nextSegment`/`segmentTrace` 及 `.main` 辅助函数，`#2500` 的锁变化集中于 `Seg`、`Segment.toSeg`、`alternateRanges`、`parseSegments` 及上层塔，先 `#2474` 后 `#2500` 可使两张 PR 的锁审查与独审边界完全独立。

---

## 七、每条定理的陈述原文

以下全部 82 条公开定理陈述均由脚本直接自源码逐字提取，未作人工改写。

### `ChanExplore/SegLandBase.lean`

```lean
theorem cutAtLand_eq_cutAtTieBase {Q : Type} [LinearOrder Q]
    (d : Dir) (f : Pen Q) (xs : List (Pen Q)) (k : Nat) :
    cutAtLand d f xs k = cutAtTieBase d f xs k

theorem atTimeLand_eq_atTimeTieBase {Q : Type} [LinearOrder Q]
    (i carry : Nat) (ps : List (Pen Q)) :
    atTimeLand i carry ps = atTimeTieBase i carry ps

theorem walkLand_eq_walkTieBase {Q : Type} [LinearOrder Q]
    (pos : Nat → Nat) (ps : List (Pen Q)) (fuel : Nat) :
    walkLand pos ps fuel = walkTieBase pos ps fuel

theorem traceSegLand_eq_v12b {Q : Type} [LinearOrder Q] (pens : List (Pen Q)) (start : Nat) :
    traceSegLand pens start = traceV12b pens start

theorem runSegLand_eq_v12b {Q : Type} [LinearOrder Q] (pens : List (Pen Q)) (start : Nat) :
    runSegLand pens start = runV12b pens start

theorem observeTieBase_noGap_eq_scanLand (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (hc : (f :: xs).IsChain links) (hg : geometry d (f :: xs)) (hr : f.dir ≠ d) :
    observeTieBase d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      scanLand d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme xs

theorem observeTieBase_kind (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (ft st : Bool) (xs : List (Pen P)) (r : SegTermKind)
    (h : observeTieBase d kind tip base i u v ft st xs = some r) : r = kind

theorem locate_land_all (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (ch : (f :: xs).IsChain links) (hr : f.dir ≠ d)
    (hit : landIdx d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    ∃ (pre : List (Pen P)) (b' : Pen P) (mid' : List (Pen P)) (s t : Pen P) (tail : List (Pen P)),
      f :: xs = pre ++ b' :: (mid' ++ s :: t :: tail) ∧
      k = pre.length + mid'.length + 2 ∧
      markTieBase d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k) = pre.length ∧
      f.start.pivot.first ≤ b'.start.pivot.first ∧
      b'.dir = f.dir ∧
      (b' = f ∨ advances d f.start.pivot.extreme b'.stop.pivot.extreme = false) ∧
      skips d f.start.pivot.extreme b'.stop.pivot.extreme mid' ∧
      advances d f.start.pivot.extreme s.stop.pivot.extreme = false ∧
      advances d f.start.pivot.extreme t.stop.pivot.extreme = false ∧
      s.dir = d ∧ t.dir ≠ d ∧
      ((t.start.pivot.extreme ≠ f.start.pivot.extreme ∧ advances d.flip b'.stop.pivot.extreme t.stop.pivot.extreme = true) ∨
       (t.start.pivot.extreme = f.start.pivot.extreme ∧ advances d.flip f.stop.pivot.extreme t.stop.pivot.extreme = true))

theorem walkLand_fuel_indep (pos : Nat → Nat) (ps : List (Pen P)) (f1 f2 : Nat)
    (h1 : ps.length ≤ f1) (h2 : ps.length ≤ f2) :
    walkLand pos ps f1 = walkLand pos ps f2

theorem segLand_deterministic (pens : List (Pen P)) (start fuel : Nat)
    (hf : (pens.drop start).length ≤ fuel) :
    walkLand (start + ·) (pens.drop start) fuel = traceSegLand pens start

theorem segLand_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    let rs

```

### `ChanExplore/SegLand.lean`

```lean
theorem rewrite_tail_no_winner_land (d : Dir) (tip : P) (u0 : Pen P) (mid : List (Pen P))
    (s cX : Pen P) (rem : List (Pen P))
    (hu : u0.dir ≠ d) (hs : s.dir = d) (hcX : cX.dir ≠ d)
    (hs_stop : s.stop.pivot = cX.start.pivot)
    (hs_not : advances d tip s.stop.pivot.extreme = false)
    (hsk : skips d tip u0.stop.pivot.extreme mid)
    (hrem : rem = [] ∨ ∃ x, rem = [x] ∧ x.dir = d ∧ advances d cX.start.pivot.extreme x.stop.pivot.extreme = false)
    (ch : (u0 :: (mid ++ s :: cX :: rem)).IsChain links)
    (hg : ∀ d', geometry d' (u0 :: (mid ++ s :: cX :: rem))) :
    winnerLand 0 0 (u0 :: (mid ++ s :: cX :: rem)) = none

theorem walkLand_stable (pos : Nat → Nat) {xs ys : List (Pen P)} (f g : Nat)
    (hp : xs <+: ys) (hf : f ≤ g)
    (chY : ys.IsChain links) (hgY : ∀ d, geometry d ys) :
    confirmedRows (walkLand pos xs f) <+: confirmedRows (walkLand pos ys g)

theorem segLand_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceSegLand (pens.take k) start) <+: confirmedRows (traceSegLand pens start)

theorem segLand_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceSegLand pens start) <+: confirmedRows (traceSegLand (pens ++ extra) start)

theorem segLand_stable_endpoints (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    projRows (confirmedRows (traceSegLand pens start)) <+:
      projRows (confirmedRows (traceSegLand (pens ++ extra) start))

theorem segLand_rawValidAll (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValidAll pens (runSegLand pens start)

theorem segLand_rawValid (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValid pens (runSegLand pens start)

theorem v12b_deterministic (pens : List (Pen Q)) (start fuel : Nat)
    (hf : (pens.drop start).length ≤ fuel) :
    FM33.Step5.walkTieBase (start + ·) (pens.drop start) fuel = traceV12b pens start

theorem v12b_wellformed (pens : List (Pen Q)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    let rs

theorem v12b_rawValidAll (pens : List (Pen Q)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValidAll pens (runV12b pens start)

theorem v12b_rawValid (pens : List (Pen Q)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValid pens (runV12b pens start)

theorem v12b_stable (pens : List (Pen Q)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceV12b (pens.take k) start) <+: confirmedRows (traceV12b pens start)

theorem v12b_stable_append (pens extra : List (Pen Q)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceV12b pens start) <+: confirmedRows (traceV12b (pens ++ extra) start)

```

### `ChanExplore/SegLandMain.lean`

```lean
theorem rawSegmentOfRowLand_of_valid (pens : List (Pen P)) (r : Row P)
    (hv : RawSegValid pens (rowProjLand r)) :
    ∃ s : Segment P,
      rawSegmentOfRowLand pens r = some s ∧
      s.firstPen = r.seg.firstPen ∧
      s.firstPen + 3 + s.more.length = r.endVertex ∧
      s.endedBy = r.seg.endedBy ∧
      s.a :: s.b :: s.c :: s.more = rawSlice pens r.seg.firstPen r.endVertex ∧
      s.penSpan.first = r.seg.firstPen ∧
      s.penSpan.last + 1 = r.endVertex

theorem segLandTrace_proj_eq (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    projSegs (segLandTrace pens start) = runSegLand pens start

theorem segLandTrace_length_eq (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    (segLandTrace pens start).length = (traceSegLand pens start).length

theorem segLandTrace_segment_fields (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    ∀ s ∈ segLandTrace pens start,
      let slice

theorem segLandTrace_toSeg_extrema (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    ∀ s ∈ segLandTrace pens start,
      let slice

theorem segLandTrace_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    let ss

theorem segLandTrace_confirmed_stable (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d', geometry d' (pens ++ extra))
    (hs : start ≤ pens.length) :
    ((segLandTrace pens start).filter fun s => s.endedBy.isSome) <+:
      ((segLandTrace (pens ++ extra) start).filter fun s => s.endedBy.isSome)

theorem segLandTrace_deterministic (pens : List (Pen P)) (start fuel : Nat)
    (hf : (pens.drop start).length ≤ fuel) :
    (walkLand (start + ·) (pens.drop start) fuel).filterMap (rawSegmentOfRowLand pens) =
      segLandTrace pens start

```

### `ChanExplore/SegLandRelations.lean`

```lean
theorem step_confirm_strength (d : Dir) (tip base L : P) (p : Pen P)
    (hL : advances d.flip base L = false) :
    let e

theorem scanLand_eq_scanTieL_of_noTieInGap (d : Dir) (tip base L : P) (xs : List (Pen P))
    (hL : advances d.flip base L = false)
    (hnt : NoTieInGap d tip base L xs) :
    scanLand d tip base L xs = scanTieL d tip L xs

theorem observeTieBase_noGap_eq_observeTieL_of_noTieInGap (d : Dir) (f : Pen P) (xs : List (Pen P))
    (i j : Nat) (hc : (f :: xs).IsChain links) (hg : geometry d (f :: xs)) (hr : f.dir ≠ d)
    (hnt : NoTieInGap d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme xs) :
    observeTieBase d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      observeTieL d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs

theorem markTieBase_eq_markTieL_of_noTieInGap (d : Dir) (tip base L : P) (i last : Nat)
    (xs : List (Pen P))
    (hL : advances d.flip base L = false)
    (hnoAbort : ∀ p ∈ xs, advances d tip p.stop.pivot.extreme = false)
    (hnt : NoTieInGap d tip base L xs) :
    markTieBase d tip base L i last xs = markTieL d L i last xs

theorem scanLand_eq_scanMain_of_noNonTieInGap (d : Dir) (tip base L : P) (xs : List (Pen P))
    (hL : advances d.flip base L = false)
    (hnt : NoNonTieInGap d tip base L xs) :
    scanLand d tip base L xs = scanMain d tip base xs

theorem observeTieBase_noGap_eq_main_of_allTies (d : Dir) (f : Pen P) (xs : List (Pen P))
    (i j : Nat) (hc : (f :: xs).IsChain links) (hg : geometry d (f :: xs)) (hr : f.dir ≠ d)
    (hties : AllRevStartAtTip d f.start.pivot.extreme xs) :
    observeTieBase d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      observeBreak d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs

theorem main_hasInclusion_iff_bar_contains (a b : Bar P) :
    hasInclusion a b ↔ (a.lo ≤ b.lo ∧ b.hi ≤ a.hi) ∨ (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)

theorem sweep1_uses_bar_contains (a x b : Pen P) (bs : List (Pen P)) :
    (a.range.contains b.range → hasInclusion a.range b.range) ∧
    (sweep1 a (x :: b :: bs) =
      if a.range.lo ≤ b.range.lo ∧ b.range.hi ≤ a.range.hi then
        match splice? a b with
        | some g => ⟨g, 2⟩
        | none => ⟨a, 0⟩
      else ⟨a, 0⟩)

theorem sweep1_eq_sweep1Strict_of_noBoundaryEq (a : Pen P) (xs : List (Pen P))
    (h : NoBoundaryEqAt a xs) :
    sweep1 a xs = sweep1Strict a xs

theorem traceSegLand_eq_strict_of_noBoundaryEq (pens : List (Pen P)) (start : Nat)
    (h : NoStrictConfirmDiffPath (pens.drop start) (pens.drop start).length) :
    traceSegLand pens start = traceSegLandStrict pens start

theorem runSegLand_eq_strict_of_noBoundaryEq (pens : List (Pen P)) (start : Nat)
    (h : NoStrictConfirmDiffPath (pens.drop start) (pens.drop start).length) :
    runSegLand pens start = runSegLandStrict pens start

theorem sweep1_eq_sweep_of_noSecondContain (a : Pen P) (xs : List (Pen P))
    (h : NoSecondContainAt a xs) :
    sweep1 a xs = sweep a xs

theorem traceSegLand_eq_sweep_of_noSecondContain (pens : List (Pen P)) (start : Nat)
    (h : NoSecondContainPath (pens.drop start) (pens.drop start).length) :
    traceSegLand pens start = traceSegLandSweep pens start

theorem runSegLand_eq_sweep_of_noSecondContain (pens : List (Pen P)) (start : Nat)
    (h : NoSecondContainPath (pens.drop start) (pens.drop start).length) :
    runSegLand pens start = runSegLandSweep pens start

theorem breakTieBase_eq_segmentBreak_main (d : Dir) (before after : List (Pen P))
    (hch : after.IsChain links) (hg : geometry d after)
    (hnd : CandNoBreakDiffLand d before after) :
    breakTieBase d before after = segmentBreak .main d before after

theorem segLandTrace_eq_main_of_agreePath (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hap : AgreePathLand (pens.drop start) (pens.drop start).length) :
    segLandTrace pens start = segmentTrace .main pens start

theorem segLandTrace_eq_main_of_globalAgree (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hga : GlobalAgreeLand pens) :
    segLandTrace pens start = segmentTrace .main pens start

theorem runSegLand_eq_main_of_agreePath (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hap : AgreePathLand (pens.drop start) (pens.drop start).length) :
    runSegLand pens start = runC1 pens start

```

### `ChanExplore/SegLandPatchEquiv.lean`

```lean
theorem patched_segmentBreak_eq_base_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (d : Dir) (before after : List (Pen P)) :
    segmentBreak cfg d before after = Chan.Defs.Base.segmentBreak cfg d before after

theorem patched_nextSegment_eq_base_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (i : Nat) (pens : List (Pen P)) :
    nextSegment cfg i pens = Chan.Defs.Base.nextSegment cfg i pens

theorem patched_segmentTrace_eq_base_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (pens : List (Pen P)) (start : Nat) :
    segmentTrace cfg pens start = Chan.Defs.Base.segmentTrace cfg pens start

theorem patched_parseSegments_eq_base_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (pens : List (Pen P)) (start : Nat) :
    parseSegments cfg pens start = Chan.Defs.Base.parseSegments cfg pens start

theorem patched_three_nonmain_arms_unchanged (pens : List (Pen P)) (start : Nat) :
    (segmentTrace ⟨.thirdPenBreaksFirst, .extremeVertex⟩ pens start =
      Chan.Defs.Base.segmentTrace ⟨.thirdPenBreaksFirst, .extremeVertex⟩ pens start ∧
     parseSegments ⟨.thirdPenBreaksFirst, .extremeVertex⟩ pens start =
      Chan.Defs.Base.parseSegments ⟨.thirdPenBreaksFirst, .extremeVertex⟩ pens start) ∧
    (segmentTrace ⟨.anyThreePens, .eachTurningPoint⟩ pens start =
      Chan.Defs.Base.segmentTrace ⟨.anyThreePens, .eachTurningPoint⟩ pens start ∧
     parseSegments ⟨.anyThreePens, .eachTurningPoint⟩ pens start =
      Chan.Defs.Base.parseSegments ⟨.anyThreePens, .eachTurningPoint⟩ pens start) ∧
    (segmentTrace ⟨.anyThreePens, .extremeVertex⟩ pens start =
      Chan.Defs.Base.segmentTrace ⟨.anyThreePens, .extremeVertex⟩ pens start ∧
     parseSegments ⟨.anyThreePens, .extremeVertex⟩ pens start =
      Chan.Defs.Base.parseSegments ⟨.anyThreePens, .extremeVertex⟩ pens start)

theorem patched_segmentBreak_main_eq_breakTieBase (d : Dir) (before after : List (Pen P)) :
    segmentBreak .main d before after = FM33.Step5.breakTieBase d before after

theorem patched_segmentTrace_main_eq_segLandTrace (pens : List (Pen P)) (start : Nat) :
    segmentTrace .main pens start = FM33.SegLand.Main.segLandTrace pens start

theorem patched_parseSegments_main_eq_segLandParseSegments (pens : List (Pen P)) (start : Nat) :
    parseSegments .main pens start = FM33.SegLand.Main.segLandParseSegments pens start

theorem patched_main_segment_fields (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) (hs : start ≤ pens.length) :
    ∀ s ∈ segmentTrace .main pens start,
      let slice

theorem patched_main_toSeg_extrema (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) (hs : start ≤ pens.length) :
    ∀ s ∈ segmentTrace .main pens start,
      let slice

theorem patched_main_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) (hs : start ≤ pens.length) :
    let ss

theorem patched_main_confirmed_stable (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain FM33.links)
    (hg : ∀ d', FM33.geometry d' (pens ++ extra))
    (hs : start ≤ pens.length) :
    ((segmentTrace .main pens start).filter fun s => s.endedBy.isSome) <+:
      ((segmentTrace .main (pens ++ extra) start).filter fun s => s.endedBy.isSome)

theorem patched_main_deterministic (pens : List (Pen P)) (start : Nat) :
    ∀ fuel ≥ (pens.drop start).length,
      segmentTrace.walkMain pens (start + ·) (pens.drop start) fuel = segmentTrace .main pens start

```

### `ChanTest/Step6Verify.lean`

```lean
theorem segLand_nine_sourced_cells :
    projSegs (segLandTrace q79_upper     0) = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    projSegs (segLandTrace q79_lower     0) = [(0, 3, some .noGap), (3, 10, none)] ∧
    projSegs (segLandTrace q79_lower_mod 0) = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    projSegs (segLandTrace q81_1a 0) = [(0, 9, none)] ∧
    projSegs (segLandTrace q81_2a 0) = [(0, 9, none)] ∧
    projSegs (segLandTrace q81_1d 0) = [(0, 9, none)] ∧
    projSegs (segLandTrace q81_2d 0) = [(0, 9, none)] ∧
    projSegs (segLandTrace q81_1g 0) = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    projSegs (segLandTrace q81_2g 0) = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]

theorem segLand_all26_eq_d3 :
    projSegs (segLandTrace q79_upper     0) = runD3 q79_upper     0 ∧
    projSegs (segLandTrace q79_lower     0) = runD3 q79_lower     0 ∧
    projSegs (segLandTrace q79_lower_mod 0) = runD3 q79_lower_mod 0 ∧
    projSegs (segLandTrace q79_upper_nt1 0) = runD3 q79_upper_nt1 0 ∧
    projSegs (segLandTrace q79_upper_nt2 0) = runD3 q79_upper_nt2 0 ∧
    projSegs (segLandTrace q81_1a 0) = runD3 q81_1a 0 ∧ projSegs (segLandTrace q81_1b 0) = runD3 q81_1b 0 ∧ projSegs (segLandTrace q81_1c 0) = runD3 q81_1c 0 ∧
    projSegs (segLandTrace q81_1d 0) = runD3 q81_1d 0 ∧ projSegs (segLandTrace q81_1e 0) = runD3 q81_1e 0 ∧ projSegs (segLandTrace q81_1f 0) = runD3 q81_1f 0 ∧
    projSegs (segLandTrace q81_1g 0) = runD3 q81_1g 0 ∧ projSegs (segLandTrace q81_1h 0) = runD3 q81_1h 0 ∧ projSegs (segLandTrace q81_1i 0) = runD3 q81_1i 0 ∧
    projSegs (segLandTrace q81_2a 0) = runD3 q81_2a 0 ∧ projSegs (segLandTrace q81_2b 0) = runD3 q81_2b 0 ∧ projSegs (segLandTrace q81_2c 0) = runD3 q81_2c 0 ∧
    projSegs (segLandTrace q81_2d 0) = runD3 q81_2d 0 ∧ projSegs (segLandTrace q81_2e 0) = runD3 q81_2e 0 ∧ projSegs (segLandTrace q81_2f 0) = runD3 q81_2f 0 ∧
    projSegs (segLandTrace q81_2g 0) = runD3 q81_2g 0 ∧ projSegs (segLandTrace q81_2h 0) = runD3 q81_2h 0 ∧ projSegs (segLandTrace q81_2i 0) = runD3 q81_2i 0 ∧
    projSegs (segLandTrace q78_52 0) = runD3 q78_52 0 ∧ projSegs (segLandTrace q67_28_up 0) = runD3 q67_28_up 0 ∧
    projSegs (segLandTrace q67_28_down 0) = runD3 q67_28_down 0

theorem score_r2_segLand :
    scoreR2_drawn4 (fun ps => projSegs (segLandTrace ps 0)) = 4 ∧
    scoreR2_textMod5 (fun ps => projSegs (segLandTrace ps 0)) = 5 ∧
    scoreR2_rest17 (fun ps => projSegs (segLandTrace ps 0)) = 17 ∧
    scoreAll26GradeAB (fun ps => projSegs (segLandTrace ps 0)) = 26

theorem score_r2_segLandStrict :
    scoreR2_drawn4 (runSegLandStrict · 0) = 4 ∧
    scoreR2_textMod5 (runSegLandStrict · 0) = 5 ∧
    scoreR2_rest17 (runSegLandStrict · 0) = 17 ∧
    scoreAll26GradeAB (runSegLandStrict · 0) = 26

theorem score_r2_segLandSweep :
    scoreR2_drawn4 (runSegLandSweep · 0) = 4 ∧
    scoreR2_textMod5 (runSegLandSweep · 0) = 5 ∧
    scoreR2_rest17 (runSegLandSweep · 0) = 17 ∧
    scoreAll26GradeAB (runSegLandSweep · 0) = 26

theorem segLand_lesson79_actual_highs :
    ((segLandTrace q79_upper 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (4, 12)) ∧
    ((segLandParseSegments q79_upper 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (4, 12)) ∧
    ((segLandTrace q79_lower 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (2, 10)) ∧
    ((segLandParseSegments q79_lower 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (2, 10)) ∧
    ((segLandTrace q79_lower_mod 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (2, 10)) ∧
    ((segLandTrace q79_upper_nt1 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (4, 12)) ∧
    ((segLandTrace q79_upper_nt2 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (8, 24)) ∧
    ((segLandParseSegments q79_upper_nt2 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (8, 24))

theorem witness_A_tie6 :
    pA_tie6.length = 6 ∧
    penSummaryRat pA_tie6 = expectedSummaryRat .up (toRatList vA_tie6) ∧
    pA_tie6.IsChain links ∧
    projSegs (segLandTrace pA_tie6 0) = [(0, 3, some .noGap), (3, 6, none)] ∧
    runSegMin pA_tie6 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runC1 pA_tie6 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runD3 pA_tie6 0 = [(0, 5, none)]

theorem witness_A_gap8 :
    pA_gap8.length = 8 ∧
    penSummaryRat pA_gap8 = expectedSummaryRat .up (toRatList vA_gap8) ∧
    pA_gap8.IsChain links ∧
    projSegs (segLandTrace pA_gap8 0) = [(0, 7, none)] ∧
    runC1 pA_gap8 0 = [(0, 7, none)] ∧
    runSegMin pA_gap8 0 = [(0, 3, some .noGap), (3, 8, none)]

theorem witness_B_strict9 :
    pB_strict9.length = 9 ∧
    penSummaryRat pB_strict9 = expectedSummaryRat .up (toRatList vB_strict9) ∧
    pB_strict9.IsChain links ∧
    projSegs (segLandTrace pB_strict9 0) = [(0, 3, some .noGap), (3, 8, none)] ∧
    runSegLandStrict pB_strict9 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)] ∧
    runC1 pB_strict9 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)]

theorem witness_B_sweep11 :
    pB_sweep11.length = 11 ∧
    penSummaryRat pB_sweep11 = expectedSummaryRat .up (toRatList vB_sweep11) ∧
    pB_sweep11.IsChain links ∧
    projSegs (segLandTrace pB_sweep11 0) = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runSegLandSweep pB_sweep11 0 = [(0, 3, some .noGap), (3, 10, none)]

theorem witness_B_sweepBad15 :
    pB_sweepBad15.length = 15 ∧
    penSummaryRat pB_sweepBad15 = expectedSummaryRat .down (toRatList vB_sweepBad15) ∧
    pB_sweepBad15.IsChain links ∧
    runSegLandSweep pB_sweepBad15 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 15, none)] ∧
    ¬ RawSegValid pB_sweepBad15 (8, 15, none) ∧
    (∀ r ∈ runSegLand pB_sweepBad15 0, RawSegValid pB_sweepBad15 r)

theorem witness_C_onlyFScan8 :
    pC_fScan8.length = 8 ∧
    penSummaryRat pC_fScan8 = expectedSummaryRat .up (toRatList vC_fScan8) ∧
    pC_fScan8.IsChain links ∧
    projSegs (segLandTrace pC_fScan8 0) = [(0, 3, some .noGap), (3, 8, none)] ∧
    runC1 pC_fScan8 0 = [(0, 7, none)]

theorem witness_C_onlyFAbsorb13 :
    pC_fAbsorb13.length = 13 ∧
    penSummaryRat pC_fAbsorb13 = expectedSummaryRat .up (toRatList vC_fAbsorb13) ∧
    pC_fAbsorb13.IsChain links ∧
    projSegs (segLandTrace pC_fAbsorb13 0) = [(0, 3, some .noGap), (3, 12, none)] ∧
    runC1 pC_fAbsorb13 0 = [(0, 3, some .noGap), (3, 10, some .noGap), (10, 13, none)]

theorem witness_C_onlyCStrict9 :
    pC_cStrict9.length = 9 ∧
    penSummaryRat pC_cStrict9 = expectedSummaryRat .up (toRatList vC_cStrict9) ∧
    pC_cStrict9.IsChain links ∧
    projSegs (segLandTrace pC_cStrict9 0) = [(0, 3, some .noGap), (3, 8, none)] ∧
    runSegLandStrict pC_cStrict9 0 = [(0, 3, some .noGap), (3, 8, none)] ∧
    runC1 pC_cStrict9 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)]

theorem witness_C_onlyS9 :
    pC_sOrder9.length = 9 ∧
    penSummaryRat pC_sOrder9 = expectedSummaryRat .up (toRatList vC_sOrder9) ∧
    pC_sOrder9.IsChain links ∧
    projSegs (segLandTrace pC_sOrder9 0) = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    runC1 pC_sOrder9 0 = [(0, 9, none)]

theorem witness_C_onlyT12 :
    pC_tTime12.length = 12 ∧
    penSummaryRat pC_tTime12 = expectedSummaryRat .down (toRatList vC_tTime12) ∧
    pC_tTime12.IsChain links ∧
    projSegs (segLandTrace pC_tTime12 0) = [(0, 7, some .noGap), (7, 12, none)] ∧
    runC1 pC_tTime12 0 = [(0, 3, some .noGap), (3, 12, none)]

theorem witness_C_multi11 :
    pC_multi11.length = 11 ∧
    penSummaryRat pC_multi11 = expectedSummaryRat .up (toRatList vC_multi11) ∧
    pC_multi11.IsChain links ∧
    projSegs (segLandTrace pC_multi11 0) = [(0, 3, some .noGap), (3, 10, none)] ∧
    runC1 pC_multi11 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]

```

### `drafts/Patched26.lean`（直接导入打补丁后主干 `Chan.Defs.Base.Segment`）

```lean
theorem patchedTable26 :
    allCases.length = 26 ∧
    (allCases.all fun (_, _, vs, expected) => cuts (pensOfRat (toRatList vs)) == expected) = true

theorem patchedLesson79Highs :
    ((segmentTrace .main (pensOfRat (toRatList v79_upper)) 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (4, 12)) ∧
    ((parseSegments .main (pensOfRat (toRatList v79_upper)) 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (4, 12)) ∧
    ((segmentTrace .main (pensOfRat (toRatList v79_lower)) 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (2, 10)) ∧
    ((parseSegments .main (pensOfRat (toRatList v79_lower)) 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (2, 10)) ∧
    ((segmentTrace .main (pensOfRat (toRatList v79_upper_nt1)) 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (4, 12)) ∧
    ((segmentTrace .main (pensOfRat (toRatList v79_upper_nt2)) 0)[1]?.map (fun s => (s.toSeg.range.lo, s.toSeg.range.hi)) = some (8, 24)) ∧
    ((parseSegments .main (pensOfRat (toRatList v79_upper_nt2)) 0).items[1]?.map (fun s => (s.range.lo, s.range.hi)) = some (8, 24))

```

---

## 八、没做完或证不出的

本步 A 至 F 项全部预定目标均已完成，核心定理无一遗留或降级顶替（`V12b` / `SegLand` 四项一般定理均在任意宇宙 `P : Type u` 上证毕，非主配置不变与主配置等价定理均在任意宇宙 `P : Type u` 上证毕，26 格、全量 12,377,622 链、随机 208,000 链、独立替换试验 60 模块语句锁与三道审计门禁、文档串与台账建议稿、`#2500` 衔接分析均已完成）。

如实登记三项边界说明：
1. **备选变体 `traceSegLandStrict` 的独立四项一般定理未在 `V12b` 底上重复书写**：本步对第 14 项备选「双端严格包含」在 `SegLand`（`V12b`）底上证出了 26 组判例满分（`score_r2_segLandStrict`）以及与 `SegLand` 的一致域定理（`traceSegLand_eq_strict_of_noBoundaryEq`），并在全量 12,377,622 链与随机 208,000 链上实测 `RAW_BAD = 0/0`、`REWRITES = 0`；因其并非定稿候选（定稿取对齐主干 `Bar.contains` 的闭包含），未在 `V12b` 底上重复书写其独立的四项一般定理（其在 `SegMin` 底上的四项一般定理已由第五步独审 `audit5/logs/strict-all4.log` 证出）。另一备选「递归闭包含」`traceSegLandSweep` 则已在 `SegLand` 底上被 15 笔反例（`witness_B_sweepBad15`）证伪原始切片有效性。
2. **形式化等价桥接的代码体比对机制**：因 Lean 单环境中同名模块 `Chan.Defs.Base.Segment` 不能同时加载改前与改后两份，`ChanExplore/SegLandPatchEquiv.lean` 在 `research/` 中将补丁改动后的 9 个函数置于 `FM33.SegLand.Patched` 命名空间，与未改动的基准 `Chan.Defs.Base.*` 及研究定稿 `FM33.SegLand.Main.*` 做全称宇宙多态等价证明，并通过自动脚本逐字节核验这 9 个定义的代码体与 `drafts/Segment.patched.lean` 完全相同；真实打补丁副本 `build/replace_trial/` 则由 `drafts/Patched26.lean`、`drafts/ArmProbe.lean` 与 `fm_audit` 直接验证。
3. **本步边界之外的正式发布手续**：按任务要求，本步不推代码分支、不开 PR、不改主干，也不修改 `statement-lock.json`、`HISTORY.md`、`formalization.yaml` 的主干正本；正式合入时须在 PR 中同步刷新锁文件与两份台账并执行完整发布门禁。

---

## 九、产物清单与 sha256、基准副本摘要对比、公理日志与构建日志位置、镜像提交 SHA

### 9.1 基准副本摘要对比

- 固定主干提交：`0e3f7ebcc228008d3c5a83478e91869aad74fb2b`
- `formal_math` 树对象：`143f69e47c418ea629a3997aff718ff11c378a37`
- `formal_math/` 全量 956 个文件（67 个核心文件在 `baseline/formal_math/`，其余 `sources/` 与 `verification/` 在 `build/baseline_extra/`）逐一核对 GitHub tree API blob SHA：`checked = 956, missing = 0, mismatches = 0`。
- `baseline/formal_math/` 全部 67 个核心文件经 `shasum -a 256 -c baseline.sha256` 全数 `OK`（完整清单见 `baseline.sha256`）。
- `formal_math/Chan/Defs/Base/Segment.lean` 基准 sha256：`0c1a9492e54f85a6360d393f404e2bfa08d43a69a98ed11a125d2daa0576a557`（自 `d30836a667` 以来未变）。
- 只读边界核验：`diff -ru baseline/formal_math/Chan/Defs research/Chan/Defs` 零差异；主检出 `/Users/silencehan/Projects/NewChanlun`、只读 Mathlib 缓存与冻结控制器均未触碰。

### 9.2 关键日志与验证产物位置

- 替换补丁与整文件：`drafts/segland-main-only.patch.txt`、`drafts/Segment.patched.lean`
- 研究区新增 6 个 Lean 模块：`research/ChanExplore/{SegLandBase,SegLand,SegLandMain,SegLandRelations,SegLandPatchEquiv}.lean`、`research/ChanTest/Step6Verify.lean`
- 独立替换试验构建日志：`logs/baseline-build.log`（基准 3,656 jobs 零错零告警）、`logs/replace-build.log`（补丁后 3,656 jobs 零错零告警）
- 语句锁与三道审计门禁日志：`logs/lock-baseline.log`（60 模块，3,424 锁 0 差异）、`logs/lock-diff.log`（60 模块 `env` 绿灯，改 5、删 0、增 31，重算 3,455 锁）、`logs/headers-segment.log`（`headers` 绿灯）、`logs/shape-segment.log`（`shape` 绿灯）
- 补丁后 26 格、实际高点与宇宙签名日志：`logs/patched26.log`、`logs/signatures.log`
- 四配置替换前后实测对照：`logs/arms-before.log`、`logs/arms-after.log`
- 全量枚举与随机长链日志：`logs/step6-enum-full.log`（12,377,622 条链）、`logs/step6-random.log`（208,000 条链）
- 全覆盖公理与静态卫生日志：`logs/axioms.log`（6 模块 876 条公开与私有定理，越界公理 0 条）、`logs/hygiene.log`（8 个新增/修改 Lean 文件静态扫描 0 命中）

### 9.3 产物清单与 sha256（见 `logs/artifacts.sha256`）

```text
aa0effac78391b2554bcaffe46379dd5a6c5bd946aa017449edc57661153b43f  baseline.sha256
f8505e80c6ca101d3ee767d1fab2ae89bbea40cab87dfbaf4d2ae181057c4652  research/ChanExplore/SegLandBase.lean
999a2f3b1f1ca4292ad1739e76f638e7fadc793e420db9c300314781f532278e  research/ChanExplore/SegLand.lean
bfaac429908db2d6a66ed4bed9131749691bcb26ff30bfa4b6f95c06e47f36de  research/ChanExplore/SegLandMain.lean
a34fc16bee3775ee17a0292b028450abb593184a9f73436db00f599492ed6ede  research/ChanExplore/SegLandRelations.lean
5d1791f9b733319ec3fcda8f1e12b46ae1bef1e75f4eca769c1a0944217839c8  research/ChanExplore/SegLandPatchEquiv.lean
6d5ae88e0f47a66f12ceb009835efbcf157b37fec36ce5adeb432a1affa99f4e  research/ChanTest/Step6Verify.lean
a5222a3614218615fef8d746b3c309dbe8e76619c417d563da6e216be02c13e3  drafts/Segment.patched.lean
5b775ad35e780808675b6b051fc93ea615d53f75e56974143c50cb09b472abed  drafts/segland-main-only.patch.txt
a99ecf07abceebeacdbebdabbe89c47aeb3efac535eb84af0449e278f777f686  drafts/Patched26.lean
e03ee31aa98e965cd4055965030148ce3d8712ce338f868ca81d6a1423e64dd6  drafts/ArmProbe.lean
54b2e451bc0dd58284695b408b7d12bab1eedecd7a2f5333c354956926d4bdeb  drafts/CheckStep6Axioms.lean
d2e8c90415fe08f9852c612a7c7770fa4d69616e53376749e05e8c43ddcae664  drafts/Step6Random.lean
cb7089c644c85e70d0a4f1ba11d2d6434d6b423684bffbdd224dfe9d700cbddc  drafts/Step6EnumFull.lean
18a9b07a57b94a7673b1f43a13127745dee6300b490eb597b3a3d606e67914de  logs/baseline-build.log
936d49a08a95b68691cbd3dc4226c46fcc17077d5e3532e3b1bc96011e80abac  logs/replace-build.log
6bddeaeebc9f36b3c1df2e781e0a515f8a92c82b57817df2ea638bd129df1ba6  logs/lock-baseline.log
035274ae2ff6857769dfbbbdbf526a7ad999980d377e52b72538602f53390d41  logs/lock-diff.log
3e2eae85d92d2513fe63da35a3b06f91cac233290b1e1c11630e7468f74df712  logs/headers-segment.log
ece4e993fb4a699455864c6ac82d3b80fe800ecaf249aab7361c7ca3e7717014  logs/arms-before.log
e1808961650edf119e175e728489cdcf9ee9e35c80847691bdd6dad2a65c2626  logs/arms-after.log
8f50e0a41d3f07a42b02c5bcbf5586245868de8039cd4c24e342c9980b5eab16  logs/patched26.log
d41e3fc75a06b8a3c826b8fee9294f1c3cea04b548b35d9c956dc8284a5e90e2  logs/axioms.log
15a6c5154d54d74400f96dadd298369efa696180965124cc9ce3498cfe934fac  logs/signatures.log
c3d7f5d85258c074361781614e380f3a4c861a537c9412cfe8e051024f31bc00  logs/hygiene.log
92f7b80f1e7b48bfe47d754510af7ca5be108d82b6e0017cf2924d64349ce8fc  logs/step6-random.log
79a056f4ddc4969925b7e3b9df6f48f9faf06b728d2c82384f44063605892e3c  logs/step6-enum-full.log
e2971fbee5f0724fe47a072840a9ea6404719255466feeef0ae6c2194e7d733c  evidence/modules.txt
56f86178f88681d8cdd516fa18f4c963f0c92f244317f193e2a2ee9888e08f3f  evidence/issue2474.txt
6dff1e48929ffd1a187a3d06ac2c386d20353575a77f1ccc7fba786b5c329e09  evidence/issue2500.txt
93d418387d8120c34995b26fc543a841c7d5e3173c548cf8959d7227e9aa1164  logs/shape-segment.log
```

### 9.4 镜像提交 SHA

镜像已由 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "2474-step6"` 同步至分支 `wip/fm-pre-research-mirror`（`build/` 与 `.lake/` 不随镜像同步；同步提交内容本身不含自身 SHA，以下提交 SHA 系推送并读回核对后写入本地本节）。

镜像提交 SHA：`40558b0795c8f5ad72d95ffcf58b2038ebd858ac`（提交消息：`mirror(pre-research): 2474-step6`；已读回核对 `pre-research/fm33-pre-2474-step6/REPORT.md`、补丁、日志与 6 个新增 Lean 模块）。
