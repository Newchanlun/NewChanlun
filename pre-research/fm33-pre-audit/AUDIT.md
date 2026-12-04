# 独立审计报告：fm33-pre 四个探索目录（A1–D7）

- **审计角色**：非作者独立审查
- **审计目录（全部只读，未改动）**：
  - `/Volumes/AgentStorage/fm/tmp/fm33-pre-079-check/`（A 组）
  - `/Volumes/AgentStorage/fm/tmp/fm33-pre-closed-form/`（B 组）
  - `/Volumes/AgentStorage/fm/tmp/fm33-pre-stability/`（C 组）
  - `/Volumes/AgentStorage/fm/tmp/fm-pre-canonical-tower/`（D 组）
  - 基准定义目录：`/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Defs/`
  - 上游定理参考：`/Volumes/AgentStorage/fm/tmp/2296-expand-branch-proof/ExpandBranchProof.lean`
- **隔离复跑目录**：`/Volumes/AgentStorage/fm/tmp/fm33-pre-audit/`（全程在 `sandbox-exec` 禁网且仅允许写入本审计目录的沙盒内复跑，未运行 `lake update`，未重建 Mathlib，未写共享缓存）。

---

## 0. 总体结论与基础核查摘要

### 总体结论

**无阻断性数学错误或作弊问题，但存在 10 条「支持但须加限定」的表述问题（其中 B2 的「经本包笔构造得到的笔满足该前提」属超出 Lean 已证范围的过度声称，D7 的「只出现在扩展单独闭合分支」在 `firstBreakOrExpand?` 的布尔返回分量 `Prod.snd` 上有反例，且 A 组与 B 组存在同名异义的 `observeBreakFractal`）。** 在按各条限定修订对外措辞后，A1–D7 均可站住。

- **支持**：13 条（A1, A2, A3, B6, B7, C1, C2, C3, C4, D1, D2, D4, D5）
- **支持但须加限定**：10 条（A4, B1, B2, B3, B4, B5, C5, D3, D6, D7）
- **不支持**：0 条
- **未能核对**：0 条

### 基础六项审计检查结果

1. **开工磁盘与占用**：
   - 开工 `df -h /Volumes/AgentStorage`：可用 **16 GiB**（≥ 3 GiB 门槛，允许复制复跑）。
   - 完工 `du -sh /Volumes/AgentStorage/fm/tmp/fm33-pre-audit`：**155 MiB**（远低于 1 GiB 上限）。
2. **工作树 `Chan/Defs/**` 完整性（审计要点 4）**：
   - 对基准 `/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Defs/**` 全部 **27 个文件**做 `shasum -a 256`，与四个受审目录的 `NEW4/Chan/Defs/**` 逐文件 `diff -u` 均为空（**100% 逐字节一致**）。
   - `diff -rq` 确认四个目录的整个 `NEW4/Chan/`、`Chan.lean`、`lakefile.toml`、`lean-toolchain` 及 `2296-source-review-new4/work_NEW4/Chan/Defs` 均与基准完全一致。
3. **零作弊与 `#print axioms`（审计要点 3）**：
   - 全量 `rg` 扫描四个受审目录 `ChanExplore/`、`ChanTest/` 与 `ExpandBranchProof.lean`（关键词：`sorry`、`admit`、`axiom`、`native_decide`、`unsafe`、`implemented_by`、`partial`、`opaque`、`extern`、`ofReduceBool`、`trustCompiler`）：
     - 唯一命中：`/Volumes/AgentStorage/fm/tmp/fm33-pre-stability/NEW4/ChanTest/StabilityEval.lean:95` 的 `partial def enumUp`（仅用于 0..3 窄网格命令行穷举分支，**未被任何定理引用**）。
     - 其余全部零命中。
   - 在本审计目录删除各探索模块的 `.olean` 缓存后**从源码重新编译**并收集全部 `#print axioms` 输出（四个目录共 **113 条**声明 + 上游 `expandB_unreachable_on_zigzag`）：全部仅依赖 `{propext, Classical.choice, Quot.sound}` 的子集或无公理，无任何非标准公理、无 `sorryAx`、无 `Lean.ofReduceBool`/`Lean.trustCompiler`。
4. **测试输入忠实性（审计要点 5）**：
   - 通过独立脚本 `/Volumes/AgentStorage/fm/tmp/fm33-pre-audit/tmp/Audit079Extra.lean`、`AuditClosedExtra.lean`、`AuditTowerExtra.lean` 亲自求值核对 10 组以上输入：
     - `Pre079Input.pensOf`（经真实 `rawBars → klineNormalize ⟨.up⟩ → parsePens oldPenRule`）：`上图`（11 笔）、`下图`（11 笔）、`W`（13 笔），以及我们跨管线送入的 `laterPrices`（15 笔）、`short`（12 笔）、`[0,2,1,2,0]`（4 笔），全部 `endpoints+dir=true`、`range=true`、`chain=true`、`ValidPenPair=true`；且 `laterPrices` 与 `short` 经真实 `parsePens` 后复现与 `ClosedFixtures.pens` 完全相同的 `segmentTrace .main` 改写结果（`[(0,7)] → [(0,3),(3,9)]` 与 `[(0,7)] → [(0,3)]`）。
     - `ClosedFixtures.pens`（经人工分型 + `connectPivots`）：`[0,2,1,2,0]`、`[3,0,2,1,2,0]`、`short`、`laterPrices` 均 `loyal=true`，逐笔方向/起止/值域无误；`raw_T2_failure` 的 `fromDir .up [0,3,1,4,2,4,0,1,2]` 末笔确为 `("down", 1, 2, 1, 2)`（`loyal=false`）。
     - `PreTower.prices`（`bS`, `bC`, `bN`）：内核 `decide` 证得 `bS_zigzag`、`bC_zigzag`、`bN_zigzag` 均为真（严格交替且满足 `a.zigEnd = b.zigStart`）。
5. **读数可复现性（审计要点 6）**：
   - **完整复跑 1（B 组）**：`ClosedEval.lean`（4–8 笔全部 51,480 条折线、385,754 分界、1,748,936 次 T6 前缀比较）— 逐项 0 差异，与原 `REPORT.md` 完全吻合。
   - **完整复跑 2（C 组）**：`StabilityEval.lean 4000`（6–16 笔共 44,000 条抽样）— 逐行复现 `M 改写 = 19`、`T ≠ M = 19`、`E ≠ M = 2,477`、`T ≠ E = 2,495` 及全部 0 错项；`ShortSearch.py` 对拍 1,344 折线 / 3,072 候选 0 差异，Z3 5.1.0 复现 6–11 笔全 UNSAT、12 笔 SAT `[4,5,4,6,1,4,3,5,2,5,1,5,0]`。
   - **完整复跑 3（D 组）**：重编译运行 `enumerate.cpp 4 10`（428,884 条）与 `enumerate.cpp -1 9`（349,504 条），输出与原 `zig4.log`、`upper.log` `diff -u` 逐字节相同；重编译运行 `oracle.cpp` + `Oracle.lean`，1,006 条去重输入逐字段一致；**额外独立用 Lean 直接调用 NEW4 跑完 Z4 的 3–7 段全部 17,878 条折线**，得 `C fail=184, N fail=222, S0 fail=606, ties=0`，与 C++ `./enum 4 7` 逐项吻合。

---

## 1. A1–D7 逐条审计判定表

| 编号 | 判定 | 依据文件与核心符号 | 一句话摘要 |
|---|---|---|---|
| **A1** | 支持 | `fm33-pre-079-check/NEW4/ChanTest/Pre079Input.lean:25-34`, `Pre079Eval.lean:118` | 复跑确认两图在 `segmentTrace .main _ 0` 均为 `[([0,10], none)]`（`#eval`） |
| **A2** | 支持 | `Pre079Eval.lean:111,119,124` | 复跑确认两图均为 `[([0,2], some .noGap), ([3,9], none)]`，顶点 8 不分段（`#eval`） |
| **A3** | 支持 | `Pre079Eval.lean:114-115,121` | 复跑确认笔 3、5 依次 `pushFeature .down` 得单元素 `[[4,9]]`、`[[2,7]]`（`#eval`） |
| **A4** | **支持但须加限定** | `Pre079Eval.lean:15-57,98-107,122` | 仅测顶点 3 处 `Pre079.segmentBreakFractal`；五组指 5 组首笔向下变体（不含 W）；与 B 组同名函数 `FM33.observeBreakFractal` 定义不同 |
| **B1** | **支持但须加限定** | `fm33-pre-closed-form/NEW4/ChanExplore/RawMain.lean:71-75`, `Scans.lean:31-37` | `T1` 刻画观察器 `observeBreak d .noGap` 非全 `segmentBreak`；须补显式前提 `f.dir ≠ d`；撤销也检查命中笔自身终点 |
| **B2** | **支持但须加限定** | `Closed.lean:36-63,133-141`, `Scans.lean:7-29,39-47`, `ClosedWitnesses.lean:25-32` | **过度声称**：Lean 仅证 `ValidPenPair` 链经 `connectPivots` 满足几何前提，未证 `parsePens` 全解析器；另漏写撤销条件、`IsChain links`、`f.dir ≠ d`、极值方向，且本地判据同时删去平转折点支 |
| **B3** | **支持但须加限定** | `Compare.lean:32-33,67-70`, `ClosedWitnesses.lean:8-15` | `T3` 证于闭式下标函数 `mainIdx`/`fracIdx`；`noTie` 只管 `f` 之后的 `xs`；`0,2,1,2,0` 是观察器/闭式层见证（`before` 仅 1 笔，不能直接走 `segmentBreak`） |
| **B4** | **支持但须加限定** | `Compare.lean:74-77,107-113` | `T4` 证于闭式函数；`noInner` 在 `mainIdx=none`（含越 `tip` 撤销）时检查整条 `xs`，且在裸 `Pen` 上泛禁 `advances d base p.stop`（含 `≥ tip`） |
| **B5** | **支持但须加限定** | `Lattice.lean:6-170` | 核心定理全成立；`normalize_snoc` 为「末尾追加新根或只合并末元素」；`std_split_free` 陈述为存在 `l, r`（证明体以 `takeWhile`/`dropWhile` 两半作证） |
| **B6** | 支持 | `Stability.lean:29-51` | `segmentBreak_append` 直接绑定 NEW4 `segmentBreak`，无额外前提 |
| **B7** | 支持 | `ClosedFixtures.lean:34-38`, `ClosedWitnesses.lean:41-55` | `trace_not_prefix` 内核证得前 10 笔非全 15 笔前缀；已用原版 `parsePens` 交叉复现 |
| **C1** | 支持 | `fm33-pre-stability/NEW4/ChanExplore/ByTime.lean:32-94`, `ClockSpec.lean:15-65` | `S1` 证得 `segmentTraceByTime` 对任意 `cfg, pens, k, start` 前缀稳定，仅需 `[LinearOrder P]` |
| **C2** | 支持 | `Extreme.lean:110-149`, `Position.lean:78-116` | `S2` 直接绑定原版 `segmentTrace`，对两种 `BreakConfirmRule` 无额外前提成立 |
| **C3** | 支持 | `Race.lean:18-95` | `S3` 直接绑定原版 `segmentTrace`（`start = 0`，`walk_race` 对任意起点），充要刻画改写条件 |
| **C4** | 支持 | `StabilityWitnesses.lean:61-63`, `ShortSearch.py:1-129` | 12 笔见证已内核证明并经原版 `parsePens` 复现；11 笔及以下由 Z3 符号穷举支持，陈述已如实限定 |
| **C5** | **支持但须加限定** | `StabilityEval.lean:25-37,62-85,130-143`, `sample.log` | 数值 19 / 19 / 2,477 已逐行精确复现；须注明为 6–16 笔有放回非均匀抽样（0..8、首笔向上、种子 `12192026`），且极值臂特指 `.thirdPenBreaksFirst` |
| **D1** | 支持 | `fm-pre-canonical-tower/NEW4/ChanExplore/Greedy.lean:196-197` | `sameCuts_of_local` 直接绑定 `LocalCanonicalDecomp` 与 `sameCuts`，无需规则级前提 |
| **D2** | 支持 | `Greedy.lean:400-475` | `g2` 逐 `cuts` 证双向等价，`Trace` 归纳定义保证有限、每非顶层至少一条边可还原、顶层全起点空 |
| **D3** | **支持但须加限定** | `Greedy.lean:384-398,476-480` | `ht` 与 `hmin` 须对所有层深与一般段列 `List (Seg P)` 成立（不只 `AltSeq`）；结论形式为 `sameCuts` 唯一 |
| **D4** | 支持 | `Rules.lean:62-76,183-262` | `carry_det`、`nocap_det`、`sameLevel_det` 均直接绑定 NEW4 生产规则与 `DeterministicRule` |
| **D5** | 支持 | `Rules.lean:263-283` | `missing_C`、`missing_N`、`missing_S` 均由 `badTop_empty`（`k=0, i=1`）内核证得；三输入已内核证为 `Zigzag` |
| **D6** | **支持但须加限定** | `enumerate.cpp:1-86`, `zig4.log`, `Oracle.lean:1-92` | `14,638` 特指深度 0 的 `sameLevelRule 0`（深度 1 为 960/21,140）；428,884 为 C++ 普查（经 1,006 例 Lean 对拍及本审计 17,878 例 Lean 复核） |
| **D7** | **支持但须加限定** | `CarryNine.lean:85-105`, `Witnesses.lean:18-31`, `2296-expand-branch-proof/ExpandBranchProof.lean:634-755` | 「只出现在扩展分支」仅对 `noCapRule` 块闭合与 Prop 1/3/7 成立，**`firstBreakOrExpand?` 第三类分支的 `Prod.snd` 布尔标志仍可触发 A/C（本审计构造反例实测）**；定理在上游文件；三见证依赖 `W/L/M/H` 字母表且为 `#eval` |

---

## 2. 逐条详细审计记录

### A 组：`fm33-pre-079-check/`

#### 复跑命令与摘要

```sh
cd /Volumes/AgentStorage/fm/tmp/fm33-pre-audit/work/fm33-pre-079-check/NEW4
rm -f .lake/build/lib/lean/ChanTest/Pre079Input.* .lake/build/lib/lean/ChanTest/Pre079Eval.*
sandbox-exec -p "$SB" lake build --wfail --no-ansi ChanTest.Pre079Input ChanTest.Pre079Eval
sandbox-exec -p "$SB" lake env lean --run /Volumes/AgentStorage/fm/tmp/fm33-pre-audit/tmp/Audit079Extra.lean
```

- 完整日志：`/Volumes/AgentStorage/fm/tmp/fm33-pre-audit/logs/079-build.log`、`audit-079-extra.log`。
- `lake build --wfail` 退出码 0，重编译 `Pre079Input`（3.8s）与 `Pre079Eval`（885ms），无警告。
- `#print axioms`：`_private.ChanTest.Pre079Eval.0.Pre079.strictUp_mergePair` 与 `strictDown_mergePair` 均仅依赖 `[propext]`。

#### A1 — **支持**
- **源码位置**：`fm33-pre-079-check/NEW4/ChanTest/Pre079Input.lean:25-34`、`Pre079Eval.lean:109-118`。
- **核对**：
  - 构造流程：`rawBars` 用精确有理数单价 K 线 `[q, q]`（四等分插值 + 两端外侧中点）→ `klineNormalize ⟨.up⟩` → `parsePens oldPenRule`。
  - `Audit079Extra.lean` 独立核对：`[AUDIT-INPUT 上图] pens=11 endpoints+dir=true range=true chain=true ValidPenPair=true`、`[AUDIT-INPUT 下图] pens=11 endpoints+dir=true range=true chain=true ValidPenPair=true`。
  - `segmentTrace SegRuleConfig.main pens 0` 直接调用生产 `Chan.Defs.Base.segmentTrace`，复跑输出两图均为 `1 段 [([0,10], none)]`（`penSpan = [0,10]` 即覆盖 11 笔、`endedBy = none`）。
- **备注**：此项为 `#eval` 求值核对（非内核 `theorem`），起笔参数 `start = 0`。

#### A2 — **支持**
- **源码位置**：`Pre079Eval.lean:111,119,124`。
- **核对**：`segmentTrace ⟨.anyThreePens, .eachTurningPoint⟩ pens 0` 复跑输出两图均为 `2 段 [([0,2], some .noGap), ([3,9], none)]`（前三笔 0..2 为第一段，随后笔 3..9 组成 7 笔开放段，末笔 `10→11` 因奇数笔要求未纳入，顶点 8 即笔 `7→8` 末端处无分段；另第 124 行单独在顶点 8 测 `segmentBreak main .up` 也为 `none`）。

#### A3 — **支持**
- **源码位置**：`Pre079Eval.lean:114-115,121`。
- **核对**：筛选 `featureSeq .down pens` 中 0-based `penSpan.first = 3`（笔 `3→4`）与 `5`（笔 `5→6`），依次 `pushFeature .down` 压入空栈。复跑输出：上图 `[[4,9]]`、下图 `[[2,7]]`（手算：`[4,12]` 包含 `[5,9]`，`.down` 取 `min` 得 `[4,9]`；`[2,10]` 包含 `[3,7]`，取 `min` 得 `[2,7]`）。

#### A4 — **支持但须加限定**
- **源码位置**：`Pre079Eval.lean:15-57,98-107,122`；对照生产 `Chan/Defs/Base/Segment.lean:112-159`。
- **对照函数逐行 `diff`**：
  - `Pre079.observeBreakFractal` 与生产 `observeBreak` 的唯一逻辑差别在第 33 行：将 `p.dir ≠ d && advances d.flip base price && (turned || p.start.pivot.extreme = tip)` 改为 `p.dir ≠ d && (turned || p.start.pivot.extreme = tip)`，其余全部逐字相同。
  - `Pre079.segmentBreakFractal` 与生产 `segmentBreak` 的唯一差别是将末尾调用的 `observeBreak` 换为 `observeBreakFractal`。
- **复跑输出**：五组首笔向下输入（`上图`、`下图`、`下图改`、`上图去并列 A`、`上图去并列 B（×2）`）在顶点 3 处的 `segmentBreakFractal .main .down (pens.take 3) (pens.drop 3)` 全部返回 `some .noGap`，`firstFractalHit` 均首次返回 `7→8（第 8 笔）`。
- **须加限定**：
  1. 明确是**在顶点 3 处**（`segmentBreakFractal .main .down`）的 `#eval` 核对结果。
  2. 明确「五组输入」指 `Pre079Input.lean:25-30` 的五组首笔向下变体（含 `下图改`、`上图去并列 A`、`上图去并列 B（×2）`），不含第 6 组 `W`。
  3. **明确与 B 组「纯分型判据」的区别**：此处 `Pre079.observeBreakFractal` **保留了** `|| p.start.pivot.extreme = tip`，而 B 组同名函数 `FM33.observeBreakFractal`（`Scans.lean:25`）**删去了**该项（详见额外发现 §3.1；我们已实测在这五组输入顶点 3 处，因笔 78 前无笔起于 `tip`，两版命中位置恰同为笔 78）。

---

### B 组：`fm33-pre-closed-form/`

#### 复跑命令与摘要

```sh
cd /Volumes/AgentStorage/fm/tmp/fm33-pre-audit/work/fm33-pre-closed-form/NEW4
rm -f .lake/build/lib/lean/ChanExplore/{Scans,Closed,RawMain,Compare,Lattice,Stability}.* \
      .lake/build/lib/lean/ChanTest/{ClosedFixtures,ClosedWitnesses,ClosedEval}.*
sandbox-exec -p "$SB" lake build --wfail --no-ansi \
  ChanExplore.Scans ChanExplore.Closed ChanExplore.RawMain ChanExplore.Compare \
  ChanExplore.Lattice ChanExplore.Stability \
  ChanTest.ClosedFixtures ChanTest.ClosedWitnesses ChanTest.ClosedEval
sandbox-exec -p "$SB" lake env lean --run ChanTest/ClosedEval.lean
```

- 完整日志：`/Volumes/AgentStorage/fm/tmp/fm33-pre-audit/logs/closed-build.log`、`closed-eval.log`、`audit-closed-extra.log`。
- `lake build --wfail` 退出码 0，无警告；全部 56 条定理 `#print axioms` 仅含 `[propext, Classical.choice, Quot.sound]` 子集。
- `ClosedEval.lean` 完整复跑 4–8 笔全部 51,480 条折线：
  - `n=4`: lines=492, splits=1968, eligible3=76, eligible4=1374, checks6=9840, 全错项 0
  - `n=5`: lines=1414, splits=7070, eligible3=318, eligible4=4192, checks6=33936, 全错项 0
  - `n=6`: lines=4074, splits=24444, eligible3=1208, eligible4=12978, checks6=114072, 全错项 0
  - `n=7`: lines=11728, splits=82096, eligible3=4102, eligible4=38472, checks6=375296, 全错项 0
  - `n=8`: lines=33772, splits=270176, eligible3=13404, eligible4=114688, checks6=1215792, 全错项 0

#### B1（T1）— **支持但须加限定**
- **源码位置**：`fm33-pre-closed-form/NEW4/ChanExplore/RawMain.lean:71-76`、`Scans.lean:31-37`。
- **定理原文**：
  ```lean
  theorem T1 (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
      (hc : (f::xs).IsChain follows) (hr : f.dir ≠ d) :
      observeBreak d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
        scanMain d f.start.pivot.extreme f.stop.pivot.extreme xs
  ```
- **公理**：`FM33.T1` 依赖 `[propext, Classical.choice, Quot.sound]`；左端直接绑定生产 `Chan.Defs.Base.observeBreak`。
- **须加限定**：
  1. **作用域为观察器层，非全入口 `segmentBreak`**：`T1` 刻画进入 `.noGap` 分支后的 `observeBreak`，前提已隐含通过了 `segmentBreak` 的入口检查（至少 3 笔、三笔公共交、`leftTip` 推进、无特征缺口）。
  2. **缺少显式前提「首笔与受检方向相反」**：源码有 `hr : f.dir ≠ d`，不是「只需相邻笔方向交替且共端」。若 `f.dir = d`，`T1` 不成立（例：`d = .up`，`f` 为 `10→20` 向上、`xs = [20→5]` 向下时，`observeBreak` 因合并 `[10,20]` 与 `[5,20]` 未成转折且起点 `20 ≠ 10` 返回 `none`，而 `scanMain` 返回 `some .noGap`）。
  3. **撤销条件亦检查命中笔自身终点**：`scanMain` 对每笔 `p` 先判 `advances d tip p.stop.pivot.extreme` 后判突破 `base`（对未限定价格方向的裸 `Pen` 这点有实质区别）。

#### B2（T2）— **支持但须加限定**
- **源码位置**：`Closed.lean:13-14,31-63,133-142`、`Scans.lean:7-29,39-47`、`ClosedWitnesses.lean:24-33`。
- **定理原文**：
  ```lean
  theorem T2 (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
      (hc : (f :: xs).IsChain links) (hg : geometry d (f :: xs)) (hr : f.dir ≠ d) :
      observeBreakFractal d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
        scanFractal d f.start.pivot.extreme f.stop.pivot.extreme xs
  ```
- **公理**：`FM33.T2`、`forward_fits`、`valid_forward`、`connected_valid_forward` 均依赖 `[propext, Classical.choice, Quot.sound]`；`raw_T2_failure` 依赖 `[propext, Quot.sound]`。
- **须加限定（含一处重要过度声称）**：
  1. **「经本包笔构造得到的笔满足该前提」过度声称**：Lean 源码仅证明了 `connected_valid_forward` + `forward_fits`（即**若分型链满足 `.IsChain (ValidPenPair r bars)`，则经 `connectPivots` 得到的笔满足 `geometry`**）。**并未在 Lean 中证明 `parsePens` 的输出总是满足 `.IsChain (ValidPenPair r bars)`**（`fm33-pre-closed-form/REPORT.md:43` 明确说明该步仅据源码阅读推断）；而裸用 `connectPivots` 不保此性质（`raw_T2_failure` 即用 `connectPivots` 构造的反例）。对外应改为：「**满足 `ValidPenPair` 链的 `connectPivots` 输出已在 Lean 中证得满足该前提**（`parsePens` 仅经源码检视，尚未形式化全解析器定理）」。
  2. **「纯分型判据」须明示其对生产定义的改动**：此处左端为本地 `FM33.observeBreakFractal`（`Scans.lean:25`），它相比生产 `observeBreak`（`Segment.lean:130`）**同时去掉了** `advances d.flip base price` **与** `|| p.start.pivot.extreme = tip`，仅保留 `p.dir ≠ d && turned`（与 A4 的 `Pre079.observeBreakFractal` 不同）；且仅在观察器层成立。
  3. **陈述遗漏撤销条件、前提与极值方向**：`scanFractal` 同样包含「此前及本笔无笔终点严格沿 `d` 越过转折点 `tip`」的撤销条件；`T2` 另显式要求 `(f :: xs).IsChain links`（相邻共端）与 `hr : f.dir ≠ d`；「此前全部同侧笔终点之最」须指明是**靠受检方向 `d` 一侧之最**（向上段取最大、向下段取最小，且初值含首笔 `f` 终点）。

#### B3（T3）— **支持但须加限定**
- **源码位置**：`Compare.lean:6-18,32-33,67-71`、`ClosedWitnesses.lean:8-15`。
- **定理原文**：
  ```lean
  theorem T3 (d : Dir) (tip base : P) (xs : List (Pen P)) (k : Nat)
      (nt : noTie d tip xs) (h : mainIdx d tip base 0 xs = some k) :
      ∃ j ≤ k, fracIdx d tip base 0 xs = some j
  ```
- **公理**：`FM33.T3` 依赖 `[propext, Classical.choice, Quot.sound]`；`tied_witness` 依赖 `[propext, Quot.sound]`。
- **须加限定**：
  1. `T3` 是对两个闭式下标扫描器 `mainIdx`/`fracIdx`（从 `f` 之后第一笔 0-based 计数）证得的定理；连回观察器 `observeBreak`/`FM33.observeBreakFractal` 需经 `T1`/`T2` 及其前提（及前缀应用）。
  2. `noTie d tip xs` 只量化**首笔 `f` 之后的 `xs`** 中的反向笔（不含 `f` 本身）。
  3. 见证 `0,2,1,2,0`（`compareAt [0,2,1,2,0] 1 = (some 1, none)`）中分界前仅 1 笔，属于观察器/闭式层反例而非完整 3 笔成段的 `segmentBreak` 输入。

#### B4（T4）— **支持但须加限定**
- **源码位置**：`Compare.lean:74-77,107-113`。
- **定理原文**：
  ```lean
  theorem T4 (d : Dir) (tip base : P) (xs : List (Pen P))
      (nt : noTie d tip xs) (ni : noInner d base (beforeHit d tip base 0 xs)) :
      mainIdx d tip base 0 xs = fracIdx d tip base 0 xs ∧
      scanMain d tip base xs = scanFractal d tip base xs
  ```
- **公理**：`FM33.T4` 依赖 `[propext, Quot.sound]`。
- **须加限定**：
  1. 同 B3，定理建立在闭式函数 `mainIdx`/`fracIdx`/`scanMain`/`scanFractal` 上，且 `noTie` 限于 `f` 之后的 `xs`。
  2. `noInner d base (beforeHit d tip base 0 xs)` 的字面定义是：在主线命中下标之前的前缀（**当 `mainIdx = none` 时——包括中途越 `tip` 撤销的情形——取整条 `xs`**）中，所有反向笔满足 `advances d base p.stop.pivot.extreme = false`（向上段即 `p.stop ≤ base`）。在无正向笔几何与未越 `tip` 约束的一般 `Pen` 上，该条件禁止一切落在 `base` 的 `d` 侧（含 `≥ tip`）的终点，略强于字面「严格落在首笔之内」。

#### B5（T5）— **支持但须加限定**
- **源码位置**：`Lattice.lean:6-170`。
- **定理核对与公理**：
  - `merge_range`, `join_coords`, `meet_coords`, `barOp_assoc`, `barOp_comm`, `barOp_idem`, `source_tie_not_comm`：全部仅 `[propext]`，绑定生产 `mergePair`。
  - `inclusion_iff`：`[propext, Classical.choice, Quot.sound]`，绑定生产 `hasInclusion`, `Bar.strictUp`, `Bar.strictDown`。
  - `normalize_free`（`[propext, Classical.choice, Quot.sound]`）、`normalize_snoc` 与 `normalize_prefix`（`[propext, Quot.sound]`）：绑定生产 `klineNormalize`、`IsInclusionFree`。
  - `std_free`, `std_split_free`（`[propext, Classical.choice, Quot.sound]`）：绑定生产 `stdFeatureSeq`。
- **须加限定（措辞精度）**：
  1. `normalize_snoc`（`lastEdit`）的精确语义是「追加一根后，**要么在末尾追加新单根，要么仅与原末元素合并替换末元素**」（即 `(klineNormalize cfg xs).dropLast` 为新输出前缀），「只改末元素」略去了末尾新增这一支。
  2. `std_split_free` 的类型签名是存在量词 `∃ l r, stdFeatureSeq d xs (some i) = l ++ r ∧ FeatFree l ∧ FeatFree r`，虽其证明体确以 `takeWhile`/`dropWhile` 两半作证，但类型本身未命名两侧即 `< i` 与 `≥ i` 分段。

#### B6 — **支持**
- **源码位置**：`Stability.lean:14-51`。
- **定理原文**：`segmentBreak_append (cfg : SegRuleConfig) (d : Dir) (before xs ys : List (Pen P)) (k : SegTermKind) (h : segmentBreak cfg d before xs = some k) : segmentBreak cfg d before (xs++ys) = some k`。
- **公理**：`FM33.observe_append` 仅 `[propext]`；`FM33.segmentBreak_append` 仅 `[propext, Quot.sound]`。直接绑定生产 `Chan.Defs.Base.segmentBreak`，无任何额外前提，陈述与源码完全一致。

#### B7（T6 反例）— **支持**
- **源码位置**：`ClosedFixtures.lean:34-38`、`ClosedWitnesses.lean:35-55`。
- **定理核对与公理**：`later_loyal`（`[propext, Classical.choice, Quot.sound]`）、`candidate_race`、`earlier_replaces`、`trace_not_prefix`（`[propext, Quot.sound]`）。直接调用生产 `segmentTrace .main _ 0`。
- **独立跨管线核验**：虽原文件用 `ClosedFixtures.pens` 造笔，我们在 `Audit079Extra.lean` 用原版 `rawBars → klineNormalize ⟨.up⟩ → parsePens oldPenRule` 重跑 `0,3,1,10,6,8,4,9,5,7,4,8,2,6,3,7`，全部 15 笔通过 `ValidPenPair`，且 `segmentTrace .main` 前 10 笔已确认段为 `[(0,7)]`、全 15 笔为 `[(0,3),(3,9)]`，完全一致。

---

### C 组：`fm33-pre-stability/`

#### 复跑命令与摘要

```sh
cd /Volumes/AgentStorage/fm/tmp/fm33-pre-audit/work/fm33-pre-stability/NEW4
rm -f .lake/build/lib/lean/ChanExplore/{ByTime,ClockSpec,Extreme,Position,Race,Minimum}.* \
      .lake/build/lib/lean/ChanTest/{StabilityEval,StabilityWitnesses}.*
sandbox-exec -p "$SB" lake build --no-ansi \
  ChanExplore.ByTime ChanExplore.ClockSpec ChanExplore.Extreme ChanExplore.Position \
  ChanExplore.Race ChanExplore.Minimum ChanTest.StabilityEval ChanTest.StabilityWitnesses
sandbox-exec -p "$SB" lake env lean --run ChanTest/StabilityEval.lean 4000
sandbox-exec -p "$SB" lake env lean --run ChanTest/StabilityEval.lean cross > "$AUDIT/logs/stability-cross.txt"
sandbox-exec -p "$SB" python3 -B ChanTest/ShortSearch.py "$AUDIT/logs/stability-cross.txt"
sandbox-exec -p "$SB" python3 -B ChanTest/ShortSearch.py
```

- 完整日志：`/Volumes/AgentStorage/fm/tmp/fm33-pre-audit/logs/stability-build.log`、`stability-sample.log`、`stability-cross.log`、`stability-solver.log`。
- 全部 39 条新增定理 `#print axioms` 仅依赖 `{propext, Classical.choice, Quot.sound}` 子集（注意：带 `--wfail` 会因 `ByTime.lean` 与 `Position.lean` 的两条非致命警告退出，见额外发现 §3.2）。

#### C1（S1）— **支持**
- **源码位置**：`ByTime.lean:8-94`、`ClockSpec.lean:6-65`、`Position.lean:101-108`。
- **对照函数核查**：`Position.lean:101` 的 `original_walk` 证得 `segmentTrace.walk cfg i xs f = walkWith (nextSegment cfg) i xs f`；`segmentTraceByTime` 仅把 `nextSegment cfg` 换为 `nextSegmentByTime cfg`。`ClockSpec.lean` 的 `idx_first_iff`、`time_winner_iff`、`pos_at_time` 完整证明了 `nextSegmentByTime` 确按「最早确认前缀时刻 `t`，同刻按块长 `3+2j` 最小」选闭段，无闭段时退回原开放段。
- **定理原文**：`S1 (cfg : SegRuleConfig) (pens : List (Pen P)) (k start : Nat) : confirmed (segmentTraceByTime cfg (pens.take k) start) <+: confirmed (segmentTraceByTime cfg pens start)`。除 `[LinearOrder P]` 外无任何前提。
- **公理**：`S1` 依赖 `[propext, Classical.choice, Quot.sound]`；`ClockSpec` 4 条均仅 `[propext, Quot.sound]`。

#### C2（S2）— **支持**
- **源码位置**：`Extreme.lean:6-149`、`Position.lean:6-116`。
- **定理原文**：`S2 (bc : BreakConfirmRule) (pens : List (Pen P)) (k start : Nat) : confirmed (segmentTrace ⟨bc,.extremeVertex⟩ (pens.take k) start) <+: confirmed (segmentTrace ⟨bc,.extremeVertex⟩ pens start)`。
- **核对**：直接绑定生产 `Chan.Defs.Base.segmentTrace`，全称量化两种 `BreakConfirmRule`，且通过 `cand_facts` 从获选段自身提取 `s.chain` 与 `isExtremeVertex`，无需全局共端或交替前提。公理仅 `[propext, Classical.choice, Quot.sound]`。

#### C3（S3）— **支持**
- **源码位置**：`Race.lean:18-95`。
- **定理原文**：`S3 (cfg : SegRuleConfig) (pens : List (Pen P)) (k : Nat) : (¬ confirmed (segmentTrace cfg (pens.take k) 0) <+: confirmed (segmentTrace cfg pens 0)) ↔ racesAlong cfg 0 (pens.take k) pens (pens.take k).length`。
- **核对**：直接绑定生产 `segmentTrace`（`S3` 在 `start = 0`，`walk_race` 对任意起点 `i`），且适用于全部 `cfg`（含现状 `.main`）。`racesAlong` 沿旧轨迹已选闭段依次检查 `smaller`，即新输入同一起点上存在奇数长 `width j < 3 + s.more.length` 使 `cand`（`pivot` 门 + `segmentBreak` + `segmentOfPens`）返回 `some`。公理仅 `[propext, Classical.choice, Quot.sound]`。

#### C4（S5）— **支持**
- **源码位置**：`StabilityWitnesses.lean:8,16-26,61-63`、`Minimum.lean:49-53`、`ShortSearch.py:1-129`。
- **核对**：
  - `S5_line_witness` 内核证得 `short = [4,5,4,6,1,4,3,5,2,5,1,5,0]` 长 12 笔、`loyal = true`、前 10 笔已确认段非全 12 笔前缀（公理 `[propext, Classical.choice, Quot.sound]`）；且经本审计 `Audit079Extra.lean` 用原版 `klineNormalize + parsePens oldPenRule` 重跑复现相同改写（`[(0,7)]` vs `[(0,3)]`）。
  - 审读 `ShortSearch.py`：在 `left[1] < tip = f[1]` 下不可能出现 `gapDown`，故仅检 `left[1] < f[0]` 等价于 `hasFeatureGap`；值域压缩至 `0..length`、只查首笔向上、只查首段分歧均无损；复跑 `ShortSearch.py cross` 确认 1,344 条折线 / 3,072 候选 / 288 真 / 0 差异；复跑 Z3 5.1.0 确认 6–11 笔全 UNSAT、12 笔 SAT。陈述明确写出「只有符号穷举支持，不是 Lean 全称定理」，完全诚实。

#### C5（S4）— **支持但须加限定**
- **源码位置**：`StabilityEval.lean:6,25-37,62-85,130-143`、`sample.log`。
- **复跑结果**：亲自运行 `lake env lean --run ChanTest/StabilityEval.lean 4000`，逐长度汇总与原 `sample.log` 100% 一致：
  - `M 改写`（flag 0）：`0+0+0+0+0+0+0+1+3+5+10 = 19`
  - `T ≠ M`（flag 1）：`19`（仅比已确认段 flag 4 同为 `19`）
  - `E ≠ M`（flag 2）：`0+0+44+35+137+136+268+306+468+449+634 = 2,477`（仅比已确认段 flag 5 同为 `2,477`）
  - `T ≠ E`（flag 3）：`2,495`；其余 `err`/`eb`/`ab`/`!loyal`/`t != indexedNext` 全为 `0`。
- **须加限定**：
  1. 须标明该 44,000 条是**6–16 笔各 4,000 条的有放回非均匀随机抽样**（价位 `0..8`、首笔向上、Park–Miller 种子 `12192026`），非去重折线或均匀抽样。
  2. 须标明「极值顶点」仅指 `⟨.thirdPenBreaksFirst, .extremeVertex⟩`（未在此三数中计 `.anyThreePens`）。

---

### D 组：`fm-pre-canonical-tower/`

#### 复跑命令与摘要

```sh
cd /Volumes/AgentStorage/fm/tmp/fm33-pre-audit/work/fm-pre-canonical-tower/NEW4
sandbox-exec -p "$SB" "$bin" -o ../private-lib/ChanExplore/Greedy.olean ChanExplore/Greedy.lean
sandbox-exec -p "$SB" "$bin" ChanExplore/Rules.lean
sandbox-exec -p "$SB" "$bin" -o ../private-lib/ChanExplore/Oracle.olean ChanExplore/Oracle.lean
sandbox-exec -p "$SB" "$bin" ChanExplore/Witnesses.lean
cd ..
sandbox-exec -p "$SB" clang++ -O3 -std=c++17 NEW4/ChanExplore/enumerate.cpp -o enum
sandbox-exec -p "$SB" ./enum 4 10 > "$AUDIT/logs/tower-zig4.log"
sandbox-exec -p "$SB" ./enum -1 9 > "$AUDIT/logs/tower-upper.log"
sandbox-exec -p "$SB" clang++ -O2 -std=c++17 NEW4/ChanExplore/oracle.cpp -o oracle-gen
sandbox-exec -p "$SB" ./oracle-gen
(cd NEW4 && sandbox-exec -p "$SB" "$bin" --run ChanExplore/Oracle.lean ../cases.txt ../expected.txt)
(cd NEW4 && sandbox-exec -p "$SB" "$bin" "$AUDIT/tmp/AuditTowerExtra.lean")
```

- 完整日志：`/Volumes/AgentStorage/fm/tmp/fm33-pre-audit/logs/tower-greedy.log`、`tower-rules.log`、`tower-witnesses.log`、`tower-oracle.log`、`tower-zig4.log`、`tower-upper.log`、`audit-tower-extra.log`、`tower-zig4-len7.log`、`expand-raw-check.log`。
- 全部定理 `#print axioms` 仅含 `{propext, Classical.choice, Quot.sound}` 子集。

#### D1（G1）— **支持**
- **源码位置**：`fm-pre-canonical-tower/NEW4/ChanExplore/Greedy.lean:188-199`。
- **定理原文**：`sameCuts_of_local {base : AltSeq P} (a b : LocalCanonicalDecomp r dir base) : a.val.sameCuts b.val`。
- **核对**：直接绑定生产 `LocalCanonicalDecomp`（`ValidDecomp ∧ IsLocalCanonical`）与 `LevelTower.sameCuts`，对固定 `(r, dir, base)` 无需任何规则级前提（甚至证明只用到 `IsLocalCanonical`）。公理 `[propext, Classical.choice, Quot.sound]`。

#### D2（G2）— **支持**
- **源码位置**：`Greedy.lean:400-475`。
- **定理原文**：`g2 {base : AltSeq P} (cuts : List (List Nat)) : (∃ t : LocalCanonicalDecomp r dir base, t.val.cuts = cuts) ↔ Trace r dir 0 (Stage.bottom base) cuts`。
- **核对**：逐 `cuts` 证得双向等价，取 `∃ cuts` 即局部规范塔存在的充要条件。`Trace` 归纳定义确保轨迹**有限**、每非顶层至少一条唯一占优边且能 `Stage.ascend`、顶层所有起点 `< s.items.length` 的 `ends` 均空。公理 `[propext, Classical.choice, Quot.sound]`。

#### D3（G3）— **支持但须加限定**
- **源码位置**：`Greedy.lean:384-399,476-483`。
- **定理原文**：
  ```lean
  theorem g3 {base : AltSeq P} (hd : DeterministicRule r)
      (ht : ∀ (k : Nat) (xs : List (Seg P)), r.ends k xs [] 0 = [] → ∀ i, r.ends k xs [] i = [])
      (hmin : ∀ (k : Nat) (xs : List (Seg P)) p i j sc, r.rank k xs p i j = some sc → i+3≤j) :
      ∃ a : LocalCanonicalDecomp r dir base, ∀ b : LocalCanonicalDecomp r dir base, a.val.sameCuts b.val
  ```
- **公理**：`g3` 与 `localSpec` 均依赖 `[propext, Classical.choice, Quot.sound]`。
- **须加限定**：
  1. `ht`（零起点无尾蕴含任意起点无尾，在 `past = []` 下）与 `hmin`（合法块至少 3 段）均须对**所有层深 `k` 与所有一般段列 `List (Seg P)`**成立，不仅限于底层交替 `AltSeq`（因为粗化后的上层段列不一定交替）。
  2. 定理结论以 `a.val.sameCuts b.val` 表达唯一性（符合 `CanonicalUniqueSpec`；因 `LevelTower` 其余字段均为 `Prop`，按证明无关性实与塔相等等价，但字面陈述是切点唯一）。

#### D4 — **支持**
- **源码位置**：`Rules.lean:62-76,183-262`。
- **核对**：`carry_det : DeterministicRule (carryNineRule CarryNineParams.default)`、`nocap_det : DeterministicRule noCapRule`、`sameLevel_det (d : Nat) (sub : BlockRule.{u}) (hs : DeterministicRule sub) : DeterministicRule (sameLevelRule d sub)` 均直接绑定 NEW4 生产定义，宇宙多态。公理均为 `[propext, Classical.choice, Quot.sound]`。

#### D5 — **支持**
- **源码位置**：`Rules.lean:78-90,263-283`。
- **核对**：
  - `bC = [0,2,0,3,2,3,0,1]`、`bN = [0,1,0,3,2,3,0,1]`、`bS = [1,0,3,2,3]`；三定理 `missing_C`、`missing_N`、`missing_S` 均通过 `badTop_empty (i:=1)` 证得 `¬ Nonempty (LocalCanonicalDecomp _ d _)`（对任意 `CoarseDirPolicy`），即在 `k = 0`（塔顶层，无升层）处 `ends 0 = []` 而 `ends 1 ≠ []`（`#eval` 得 `[(6,0)]`、`[(6,0)]`、`[(4,0)]`）。
  - 本审计在 `AuditTowerExtra.lean` 用内核 `decide` 额外证实三输入均满足 `Zigzag`（严格交替且 `a.zigEnd = b.zigStart`）。
  - `missing_S` 在源码中实例化了 `sameLevelRule 0 noCapRule`，但 `SameLevel.lean:18` 在 `atDepth = 0` 时 `k < 0` 恒假，结果与子规则无关。

#### D6 — **支持但须加限定**
- **源码位置**：`enumerate.cpp:1-86`、`zig4.log`、`oracle.cpp:1-21`、`Oracle.lean:1-92`。
- **复跑核对**：
  - 重编译运行 `./enum 4 10`，与原 `zig4.log` `diff -u` 零差异：`total 428884`、`R0 427924 0 960`、`R1 407744 0 21140`、`R2 414246 0 14638`、`R3 414246 0 14638`、`R4 427924 0 960`、`R5 407744 0 21140`，`ctxTie` 全为 0。
  - 重编译运行 `oracle-gen` + `Oracle.lean`：`Lean checked 1006 distinct inputs; all fields identical.`。
  - **独立 Lean 原生复核（3–7 段全部 17,878 条）**：`AuditTowerExtra.lean` 直接调用 NEW4 `carryNineRule`、`noCapRule`、`sameLevelRule 0`，得 `total=17878, C(fail=184, tie=0), N(fail=222, tie=0), S0(fail=606, tie=0)`，与 C++ `./enum 4 7`（`R0 fail=184, R1 fail=222, R2 fail=606, ties=0`）完全吻合。
- **须加限定**：
  1. 第三个数字 `14,638` 特指**目标深度 0** 的同级别规则 `sameLevelRule 0`（深度 1 规则在该域无塔数随子规则为 `960` 或 `21,140`）。
  2. 428,884 条全量读数由独立 C++ 程序 `enumerate.cpp` 算出，非直接由 Lean 跑完 428,884 条（一致性依托 1,006 例逐字段 Lean 对拍及本审计 3–7 段 17,878 例 Lean 复核）。

#### D7 — **支持但须加限定**
- **源码位置**：
  - 生产定义：`Chan/Defs/Level/CarryNine.lean:85-105`、`Chan/Defs/Level/NoCap.lean:17-27`。
  - 见证求值：`fm-pre-canonical-tower/NEW4/ChanExplore/Witnesses.lean:18-31`、`Oracle.lean:8-36`。
  - 定理来源：`/Volumes/AgentStorage/fm/tmp/2296-expand-branch-proof/ExpandBranchProof.lean:35-53,129-183,634-773`。
- **核对与复跑**：
  - `Witnesses.lean` 复跑输出与原 `witnesses.log` 完全一致：三例 `[2,2,100,111,2,111,122,2,2]`（`WWLMWMHWW`）、`[2,2,100,111,2,2,111]`（`WWLMWWM`）、`[2,2,111,2,122,2,2]`（`WWMWHWW`）在点区间与正宽区间（`[2l, 2h+1]`）上均分别触发问题 A、B、C，并在对应候选修法下使在线块尾从 `some 3 / some 3 / some 4` 变为 `none`。
  - `ExpandBranchProof.lean` 直接对 NEW4 运行：`expandB_unreachable_on_zigzag` 编译通过，公理为 `[propext, Classical.choice, Quot.sound]`；我们在 `AuditTowerExtra.lean` 用内核 `rfl` 证得 `new4_eq_expandB : @Chan.Defs.Level.firstBreakOrExpand? = @copyOfExpandB`（逐字等于 `firstBreakOrExpandB?`）。
- **须加限定（含重要反例发现）**：
  1. **「三处只出现在非第三类、由扩展单独闭合的分支」必须限定作用域为「块闭合（`noCapRule` / `Prod.fst`）及 Prop 1/3/7 定义域（`hit.branch = .viaExpand`）」**：`CarryNine.lean:101` 的第三类分支（`if third then some (cutEnd, hasExpansionAfter xs z k)`）同样调用 `hasExpansionAfter xs z k`，因此在其**第二返回分量 `hasExp : Bool`** 上同样会出现问题 A（跳过完整中间枢 `[k, k+3)`）与问题 C（异侧扩展）。我们在 `AuditTowerExtra.lean` 亲自构造并运行了两条一般段列：
     - `thirdOppExp`：`firstBreakOrExpand? thirdOppExp 0 true = some (3, true)`（`requireThird = true`，严格走第三类向上突破 `thirdAtUp3 = true`，却由向下扩展 `isExpansionDown = true` 置 `hasExp = true`）。
     - `thirdSkipMid`：`firstBreakOrExpand? thirdSkipMid 0 true = some (3, true)`（`requireThird = true`，`win36 = true` 存在完整中间枢 `[3,6)`，但 `firstSeedFrom 4 = some 7` 将其跳过后置 `hasExp = true`）。
     因为 `noCapRule` 只读 `Prod.fst`（`NoCap.lean:20`），且 `ExpandBranchProof` 的 Prop 1/3/7 显式以 `hit.branch = .viaExpand` 为前件，三处问题才只影响 `.viaExpand` 块闭合；对外若不加此限定，会与 `firstBreakOrExpand?` 的布尔分量行为相矛盾。
  2. **定理位置**：`expandB_unreachable_on_zigzag` 位于上游目录 `2296-expand-branch-proof/ExpandBranchProof.lean:634`（作用于 `scanHitB?`，与 NEW4 `firstBreakOrExpand?` 通过 `firstBreakOrExpandB?` 对应），不在 `fm-pre-canonical-tower/` 目录中。
  3. **见证字母表与校验形态**：`WWLMWMHWW`、`WWLMWWM`、`WWMWHWW` 依赖局部四字母编码（`W=↓[0,2], L=↑[0,0], M=↑[1,1], H=↑[2,2]`），对外须附字母表定义；且 `Witnesses.lean` 为 `#eval` 验证而非内核 `theorem`，同时未证明这些一般段列可由交替底层 `AltSeq` 经生产规则粗化可达。

---

## 3. 额外发现（不在 A1–D7 清单内的问题）

1. **A 组与 B 组存在同名异义的对照函数 `observeBreakFractal`**：
   - `fm33-pre-079-check/NEW4/ChanTest/Pre079Eval.lean:33` 定义 `Pre079.observeBreakFractal`，仅删去 `advances d.flip base price`，**保留** `|| p.start.pivot.extreme = tip`；
   - `fm33-pre-closed-form/NEW4/ChanExplore/Scans.lean:25`（亦被 `fm33-pre-stability` 复用）定义 `FM33.observeBreakFractal`，**同时删去** `advances d.flip base price` 与 `|| p.start.pivot.extreme = tip`（仅剩 `p.dir ≠ d && turned`）。
   - 我们在 `Audit079Extra.lean` 实测 `[0,2,1,2,0]` 分界 1 处：`prod = some .noGap`、`Pre079.observeBreakFractal = some .noGap`、`FM33.observeBreakFractal = none`（二者实质不等价）。只在第 79 课五组图的顶点 3 处因笔 78 前无笔起于转折点，两版碰巧同在笔 78 命中。对外整合叙述时切勿把两处「去掉越过首笔终点 / 纯分型判据」当成同一定义。
2. **`fm33-pre-stability` 存在 2 处编译警告，无法通过 `lake build --wfail`**：
   - `ChanExplore/ByTime.lean:2`：`imports Mathlib.Data.List.Infix ... consider adding module to the start of this file`。
   - `ChanExplore/Position.lean:70:18`：`This simp argument is unused: ite_false`。
   - 原目录 `build.log:47,53,64` 确含这两条警告，但 `REPORT.md:160` 只写「默认 lake build 成功」，未提及警告存在。虽不影响证明正确性，但若纳入 `--wfail` 门禁前需清理。
3. **`StabilityEval.lean:95` 含一处 `partial def enumUp`**：
   - 这是全部四个受审目录 `rg` 扫描的唯一命中项，用于 `enum` 命令行分支（0..3 窄网格穷举），不被任何 Lean 定理引用；`fm33-pre-stability/REPORT.md` 未提及此 `partial`。
4. **`ClosedFixtures.pens` 跳过 K 线包含合并与 `parsePens`**：
   - B、C 两组所有反例见证和抽样均经 `ClosedFixtures.pens`（人工拼合左右翼 `x±1` 的 `LocalFractal Int` 后直接调 `connectPivots`）生成，未经过 `klineNormalize` 与 `parsePens`。尽管 `segmentTrace` 不读取分型左右翼，且本审计已用 `Pre079Input.pensOf`（真实 K 线 + `parsePens oldPenRule`）在 `laterPrices` 与 `short` 上复现了完全一致的改写（证实非伪反例），但对外表述「真实原生笔」时应如实区分直接 `connectPivots` 构造与全管线 `parsePens` 构造。
5. **`fm33-pre-closed-form/REPORT.md` 与 `STATEMENTS.md` 存在文档摘录错位**：
   - `REPORT.md:134-152`（`join_coords`、`meet_coords`）与 `STATEMENTS.md:193-211, 355-360`（`join_coords`、`meet_coords`、`same`）把下一行的 `#print axioms` 和下一条定理头混入了前一条定理的代码块（纯摘录脚本截断 bug，Lean 源码本身无误）。
6. **上游 `ExpandBranchProof.lean` 直接对 NEW4 运行有 2 处历史遗留报错**：
   - `2296-expand-branch-proof/ExpandBranchProof.lean` 针对 NEW3 编写，直接对 NEW4 编译时 `firstBreakOrExpand_eq_scanHit`（第 297 行）与依赖它的 `prop5_S0` 会失败（因为 NEW4 的 `firstBreakOrExpand?` 已升级为方案乙而非 NEW3 的 `scanHitS0?`）。`expandB_unreachable_on_zigzag` 本身编译无误且无 `sorryAx`，后续若迁入正式仓应直接绑定 `Chan.Defs.Level.firstBreakOrExpand?`。
7. **`Pre079Eval.lean` 模块可见性**：
   - `fm33-pre-079-check/NEW4/ChanTest/Pre079Eval.lean` 声明了 `module` 但未开 `@[expose] public section`，导致其中 `observeBreakFractal` 与两条合并单调定理均落入 `_private` 命名空间，无法被外部测试模块直接 `import` 调用（不影响本文件求值与证明）。
