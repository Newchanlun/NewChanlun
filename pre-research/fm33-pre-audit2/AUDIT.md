# 独立审计报告：甲（`fm33-pre-parsepens`）与乙（`fm33-pre-absorb`）

- **审计角色**：非作者独立审计（全程只读受审树，所有构建与试验均在 `/Volumes/AgentStorage/fm/tmp/fm33-pre-audit2/` 内经 APFS 克隆及 `sandbox-exec` 禁网写隔离完成）
- **受审对象（全部只读、零字节改动）**：
  - 甲：`/Volumes/AgentStorage/fm/tmp/fm33-pre-parsepens/`
  - 乙：`/Volumes/AgentStorage/fm/tmp/fm33-pre-absorb/`
  - 基准原件：`/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Defs/`
  - 对照参考：`/Volumes/AgentStorage/fm/tmp/fm33-pre-079-check/`、`fm33-pre-closed-form/`、`fm33-pre-stability/`、`fm33-pre-audit/AUDIT.md`
- **资源与时间**：开工 `df -h /Volumes/AgentStorage` 可用 **16 GiB**（≥ 6 GiB）；完工本审计目录 `du -sh` 为 **113 MiB**（远低于 4 GiB 上限）；完工核对 `date -u` 远早于硬性截止 UTC 2026-12-03 16:50。

---

## 0. 总体结论

**甲、乙全部 20 + 19 条 Lean 定理均经本审计删缓存从源码重编译核验，公理全在 `{propext, Classical.choice, Quot.sound}` 之内，无作弊、无 `sorryAx`，两树 `Chan/Defs` 27 个文件与原件逐字节一致。甲的 `lake build --wfail` 零警告通过，真正补上了上轮审计 B2 缺失的全解析器定理。但本审计发现四类实质问题，使乙的多条对外表述及起草句 D2 不能按原样使用：**

1. **D2 不支持（以所列三条前提对字面判据计）**：D2 仅列「共端、首笔反向、无并列」三条闭式前提，却声称「纯分型判据恰好等于约化笔列上的『第三笔破第一笔』」。不加 `geometry` 时实际观察器有直接反例（`[4,2,1,3]`、`[2,1,0,1]`）；即便来自真实 `parsePens`（自动满足 `geometry`），在完整 `segmentBreak` 层也有造缺口反例（`[0,6,2,10,5,9,7,8,4]`，首笔收缩后凭空产生特征缺口，导致 `segmentBreak .main` 从 `some .noGap` 退回 `none`）；且两棵树中均未形式化观察器层的组合定理。
2. **乙 `trace` 在有并列输入上吞掉确认笔本身**：`breakPure` 调用 `FM33.observeBreakFractal`（遇到 `p.start = tip` 的内包并列笔会合并并抬高基准 `L`），而 `atTime` 随后调用的 `cutAt`→`mark` 因条件 `p.start.pivot.extreme ≠ tip` 跳过该并列笔、不抬高 `L`，从而把击穿新 `L` 却未破旧 `L` 的**确认笔自身**当成不越界一并吸收（`cut.extra = confirmIdx` 而非 `confirmIdx - 2`）。在 `0..4` 长 8 笔 16,886 条链的穷举中，279 例触发吸收里有 **75 例（26.9%，全为有并列；204 例无并列为 0 例）**吞掉确认笔；真实 `parsePens` 管线例 `[0,6,2,10,4,10,6,8,5,7,3]` 亦复现。这不破坏 A5 的前缀稳定性定理，但与「并入命中前被包住的回撤」的文字描述不符。
3. **乙无法通过 `lake build --wfail`**：乙新增的 `ChanTest/AbsorbEval.lean:3` 引入 1 处新警告（Mathlib 非 `module` 导入），叠加继承自 `fm33-pre-stability` 的 `ByTime.lean` 与 `Position.lean` 共 3 处警告；因 `Absorb.lean:1` 导入 `ByTime`，连单独 `lake build --wfail ChanExplore.Absorb ChanExplore.AbsorbProof` 也失败（`Absorb.lean` 与 `AbsorbProof.lean` 自身 0 警告）。
4. **多处前提/作用域省略与同名异义**：`FM33.observeBreakFractal`（甲、乙共用，删去了 `|| p.start.pivot.extreme = tip`）不同于 `Pre079.observeBreakFractal`（保留并列支；0..5 长 3–6 有并列链 4,921 例中 3,143 例不同，无并列 6,565 例 0 差）；`noTie` 量化整条后缀 `xs` 导致原第 79 课**`上图`**完整后缀 `ps.drop 4` 因命中后才出现的 `p9=4→6` 而 `noTie=false`；D1/A3 缺 `geometry d` 时在 `[4,1,2,3,2,1]` 等 144 例上失效；A4 缺 `noTie` 时在 `[10,4,10,6,8,5,9,7,8,4]` 上失效。

统计（共 18 项）：**支持 7 项**（P1, P2, P4, P6, P7, P8, E1）、**支持但须加限定 10 项**（P3, P5, A1, A1附带, A2, A3, A4, A5, A6, D1）、**不支持 1 项**（D2）。

---

## 1. 逐条主张审计总表

| 编号 | 结论 | 证据文件与行号 | 限定语或反例摘要 |
|---|---|---|---|
| **P1** | **支持** | `fm33-pre-parsepens/NEW4/ChanExplore/ParsePens.lean:217-222`; `Chan/Defs/Base/Pen.lean:43,145` | 直接绑定 `penPivots`/`ValidPenPair`，全称量化 `r, bars : List (MergedBar P), tie`；注输入是合并 K 线列且只证 `IsChain (ValidPenPair r bars)`，不含 `ValidPenDecomp` 其余子句。 |
| **P2** | **支持** | `ParsePens.lean:251-260`; `Closed.lean:31-34` | 直接绑定 `parsePens`，证明 `IsChain links ∧ ∀ d : Dir, geometry d`，无附加前提；正式闭合上轮审计 B2 的解析器缺口。 |
| **P3** | **支持但须加限定** | `ParsePens.lean:262-268`; `Scans.lean:7-29`;对照 `fm33-pre-079-check/NEW4/ChanTest/Pre079Eval.lean:15-37` | 左端是本地 `FM33.observeBreakFractal`（非 `Chan/Defs` 生产定义，且删去 `|| p.start = tip`，与 `Pre079.observeBreakFractal` 在 `[2,1,2,0]` 等有并列链上不等）；仅限 `.noGap` 观察器层及标准初态 `[elem f j], [], false, false`，不含 `segmentBreak` 入口门。 |
| **P4** | **支持** | `ParsePens.lean:270-279`; `RawMain.lean:6` | 无条件推出 `(parsePens r bars tie).IsChain follows`（由 `links` + `Pen.stop.separated` 自动得方向交替）。 |
| **P5** | **支持但须加限定** | `ParsePens.lean:281-286`; `Chan/Defs/Base/Segment.lean:112-135` | 左端确绑定生产 `Chan.Defs.Base.observeBreak`；须限定为标准初态（`tip=f.start, base=f.stop, [elem f j], [], false, false`）下的 `.noGap` 观察器层，不覆盖 `segmentBreak` 入口门、`.secondFractal` 与 `.anyThreePens`。 |
| **P6** | **支持** | `ParsePens.lean:217,251,262,277,281`; `audit-pp.log`; `audit-pp-tie.log` | 全称量化 `PenRule` 与 `PenTiePolicy` 两构造子，不含 `IsInclusionFree` 或 `klineNormalize` 前提；已用 `¬IsInclusionFree nonFreeBars`（6 笔）与 `tieInput`（两策略结果不同）实证非平凡。注输入类型为 `List (MergedBar P)`。 |
| **P7** | **支持** | `ParsePens.lean:288-307`; `pp-build-default.log`; `pp-build-wfail.log`; `audit-pp.log` | 删缓存重编译后默认 `lake build` 与 **`lake build --wfail` 均退出码 0、0 警告**（3648 jobs）；全部 20 条定理（5 公开 + 15 私有）公理均在 `{propext, Classical.choice, Quot.sound}` 之内；关键词扫 0 命中。 |
| **P8** | **支持** | `orig-defs.sha256` vs `pp-defs.sha256` | `Chan/Defs` 全部 27 个文件 SHA-256 与 `2296-new4` 逐字节一致（整个 `Chan/`、`ChanDyn/`、`ChanChallenge/`、`lakefile.toml`、`lean-toolchain` 亦一致）。 |
| **A1** | **支持但须加限定** | `fm33-pre-absorb/NEW4/ChanExplore/AbsorbProof.lean:104-119,133-150`; `Absorb.lean:17-44`; `audit-ab-enum.log` | 0..5 长 2..8 共 65,163 条无并列链 0 错（有并列 77,525 条中 28,199 条失效，见 `[2,1,2,0]` 与 `[2,1,2,0,1,0]`）。须限定：① 仅在闭式 `fracIdx`/`mainIdx` 上成立，`reduce` 依赖 `fracIdx` 结果；② `A1_reverse` 另带 `rc` 前提且需联用 `A1_forward` 得同一原始 `Pen`；③ `noTie` 量化整条 `xs`（致原第 79 课**`上图`**完整后缀 `ps.drop 4` 因 `p9=4→6` 而不满足 `noTie`）；④ `mark` 允许等端 `p.stop = L` 被并入。 |
| **A1附带** | **支持但须加限定** | `AbsorbProof.lean:104,133,157`; `drafts/AbsorbBoundary.lean:26`; `audit-ab.log`; `audit-ab-extra.log` | 前半句完全成立（0..3 共 2,414 条 `noTie ∧ ¬geometry` 链 A1 0 错）。后半句须限定：① 纯分型观察器侧确需 `geometry`（内核 `decide` 证实 `[4,2,1,3]` 及更小 `[2,1,0,1]` 使 `FM33.observeBreakFractal ≠ scanFractal`）；② 约化主线侧 `T1` 数学上其实不需 `geometry`（仅因 `A2` 捆绑要求）；③ 观察器层组合定理**尚未在 Lean 中立项证明**，且在完整 `segmentBreak` 层不成立（`parsePens` 造缺口反例 `[0,6,2,10,5,9,7,8,4]`）。 |
| **A2** | **支持但须加限定** | `AbsorbProof.lean:157-188` | 定理已证且 65,163 条无并列链 0 错。须明示前提 `f.dir ≠ d`、`noTie d f.start xs`、`reduce = some c`，且所保几何仅限单方向反向笔的端点 `geometry d`（含等值），不认证 `c.head` 满足 `ValidPenPair`（如 `4→9` 跨过顶点 `12`）。 |
| **A3** | **支持但须加限定** | `AbsorbProof.lean:191-193,240-266`; `Chan/Defs/Base/Segment.lean:65`; `audit-ab.log`; `audit-ab-extra.log` | `rfl` 证实确调生产 `Chan.Defs.Base.pushFeature`；65,163 条无并列链 0 错。须限定：① 依赖完整前提 `links, geometry d, f.dir ≠ d, noTie, reduce = some c`（缺 `geometry d` 时 `[4,1,2,3,2,1]` 等 144 例失败：`pushed=[(2,4)] ≠ c.head.range=(3,4)`）；② 仅区间 `n.range = c.head.range` 相等，不比 `penSpan`/`source`；③ 未命中时 `c.extra = 0` 为空折叠。 |
| **A4** | **支持但须加限定** | `AbsorbProof.lean:283-306`; `audit-ab.log`; `audit-ab-enum.log` | 定理覆盖命中与未命中两支且不需 `geometry`（无并列 65,163 + 非几何 2,414 例全 0 错）。须明示前提 `links, f.dir ≠ d, noTie, reduce = some c`——去掉 `noTie` 在 9 笔链 `[10,4,10,6,8,5,9,7,8,4]` 上反例成立（一次 `extra=4, 10→5`，二次 `extra=2 ≠ 0, 10→7`）。 |
| **A5** | **支持但须加限定** | `Absorb.lean:47-105`; `AbsorbProof.lean:309-350`; `audit-ab.log`; `audit-ab-extra.log`; `audit-ab-swallow.log` | 定理无附加前提成立，`trace` 确非退化函数（0..4 长 8 共 16,886 条链 151,974 次前缀比较 0 错）。须限定：① **定义偏差**：有并列输入上 `breakPure`（`observeBreakFractal`）在并列笔抬高 `L` 而 `cutAt`（`mark`）跳过并列笔，导致**吞掉确认笔本身**（0..4 长 8 的 279 次吸收中 75 例 = 26.9% 吞确认笔，全属有并列；`parsePens` 例 `[0,6,2,10,4,10,6,8,5,7,3]` 实测 `confirmIdx=4, cut.extra=4`）；② 纯分型特指 `FM33.observeBreakFractal`、无极值顶点门、有缺口不收缩；③ 未另立类似 `ClockSpec` 的确认时刻等价定理。 |
| **E1** | **支持** | `ChanTest/AbsorbEval.lean:31-42`; `ab-eval.log`; `audit-ab.log` | 独立重跑与逐点核对通过：五组均为 47 根原始点 K 线，经 `klineNormalize ⟨.up⟩` → `parsePens oldPenRule` 得 11 笔且解析顶点序列与题面五组 100% 逐项吻合；`trace` 全得 `(0,3,some 4,3), (3,8,some 2,3), (8,11,none,3)`（`#eval` 验证；注乙组第 6 顶点 `11` 对齐本次题面而非旧 `Pre079Input` 的 `12`）。 |
| **A6** | **支持但须加限定** | `AbsorbProof.lean:7-350`; `ab-build-default.log`; `ab-build-wfail.log`; `ab-build-wfail-mod.log`; `ab-defs.sha256` | 19 条新定理（全公开）公理均在标准三项内，默认 `lake build` 通过，`Chan/Defs` 27 文件摘要与原件完全一致。但 **`lake build --wfail` 失败（退出码 1）**：除继承警告（`ByTime.lean`、`Position.lean`）外，乙新增 `ChanTest/AbsorbEval.lean:3` 引入新警告，且因 `Absorb.lean` 导入 `ByTime`，连单独 `lake build --wfail ChanExplore.Absorb ChanExplore.AbsorbProof` 也失败（两新证明文件自身 0 警告）；另继承的 `StabilityEval.lean:95` 含一处不被定理引用的 `partial def enumUp`。 |
| **D1** | **支持但须加限定** | `AbsorbProof.lean:74-102,240-266`; `audit-ab.log`; `audit-ab-extra.log` | 证据（`A3`）仅支持**价格区间相等**（`n.range = c.head.range`），而非 `FeatureElem` 与 `Pen` 对象等同，且合成笔非 `ValidPenPair` 笔；另原句漏写必需前提 `links, geometry d, f.dir ≠ d, noTie`（缺 `geometry d` 时 `[4,1,2,3,2,1]` 反例显示区间 `[2,4] ≠ [3,4]`）及仅限确认前被并入的前缀。 |
| **D2** | **不支持** | `AbsorbProof.lean:104-150`; `Closed.lean:133`; `Segment.lean:141-159`; `audit-ab.log`; `audit-ab-extra.log` | **以原句文字与括号内仅有的三条前提（共端、首笔反向、无并列）计，证据不够且存在直接反例**：① 若指实际观察器，缺必需前提 `geometry`，在 `[4,2,1,3]` / `[2,1,0,1]` 上 `FM33.observeBreakFractal = some .noGap` 而约化主线为 `none`；② 即使补 `geometry`（甚至用真实 `parsePens`），在完整 `segmentBreak` 层也有造缺口反例 `[0,6,2,10,5,9,7,8,4]`（原无缺口 `some .noGap` → 约化后生缺口变 `none`）；③ Lean 中尚无观察器层组合定理。仅当把主语收窄为两闭式 `fracIdx`/`mainIdx`，或补 `geometry`/来自 `parsePens`、限 `.noGap` 观察器层并补证组合引理后方成立。 |

---

## 2. 逐项深度核查记录

### 2.1 甲（`fm33-pre-parsepens/`）：P1–P8

- **增量范围确认**：`diff -rq -x .lake fm33-pre-closed-form/NEW4 fm33-pre-parsepens/NEW4` 确认甲相对闭式树**仅新增 1 个文件** `NEW4/ChanExplore/ParsePens.lean`（309 行），未改动任何其他文件。
- **定理与证明核查**：
  - `penPivots_chain`（`:217`）：通过 `stackOK` 不变量证在线阶段 `online_chain`（`:111`），再通过 `chainFrom` + `penRepair_ok`（`:147`）与 `saturatePivots_ok`（`:204`）证任意燃料步数修补保持 `Chain edge`，最终用 `of_decide_eq_true` 还原为 `ValidPenPair r bars` 链。完全不依赖修补是否饱和，也不要求 `IsInclusionFree bars`。
  - `parsePens_T2_preconditions`（`:251`）：对 `penPivots r bars tie` 分空/非空，结合 `connectPivots_links`（`:235`）、已有 `connected_valid_forward`（`Closed.lean:50`）与 `forward_fits`（`Closed.lean:36`）得出 `IsChain links ∧ ∀ d, geometry d`。
  - `parsePens_follows`（`:277`）：利用 `Pen.stop.separated` 的异型性（`follows_of_links`，`:270`）直接由 `IsChain links` 推出 `IsChain follows`。
  - `parsePens_T2`（`:262`）与 `parsePens_T1`（`:281`）：通过 `IsChain.infix` 与 `hs.sublist.subset` 将全局不变量继承到任意连续切片 `(f :: xs) <:+: parsePens r bars tie`，再分别套用 `T2`（`Closed.lean:133`）与 `T1`（`RawMain.lean:71`）。
- **非平凡实例化验证**（`/Volumes/AgentStorage/fm/tmp/fm33-pre-audit2/tmp/AuditParsePens.lean`、`AuditTiePolicy.lean`）：
  - 在第 79 课 `上图`（47 根归一化 K 线）上测 5 种 `PenRule`（`oldPenRule`、`newPenRule`、`sixBarPenRule`、`disjointFractalPenRule newPenRule`、自定义 `⟨2,1,false⟩`）× 2 种 `PenTiePolicy`（`.preferEarlier`、`.preferLater`），全部 `valid=true, links=true, follows=true, geo=(true,true), T1ok=true, T2ok=true`。
  - 构造直接含包含关系（`nonFree_not_inclusion_free : ¬ IsInclusionFree nonFreeBars`）且未经 `klineNormalize` 的 `List (MergedBar Int)`，内核 `decide` 证得 `parsePens` 产出 6 根合法笔，且切片 `drop 1` 上 `observeBreak`、`scanMain`、`observeBreakFractal`、`scanFractal` 全部非平凡返回 `some .noGap`（`nonFree_T1_T2_nontrivial`）。
  - 构造等顶输入 `tieInput`，实测 `.preferEarlier` 产出 `[(0,0),(4,10),(12,0)]` 而 `.preferLater` 产出 `[(0,0),(8,10),(12,0)]`（`different=true`），两者均满足 `IsChain (ValidPenPair ...)`。
- **构建、警告、关键词与公理卫生**：
  - 删除 `ChanExplore/ParsePens.*` 后重跑 `lake build` 与 `lake build --wfail`：两者均退出码 0、3648 jobs、0 警告（`pp-build-default.log`、`pp-build-wfail.log`）。
  - `ParsePens.lean` 共 20 条定理（5 公开 + 15 `private`），公理全在 `{propext, Classical.choice, Quot.sound}` 子集；外部 `AuditParsePens.lean` 重跑 5 条公开定理 `#print axioms` 结果完全一致。
  - 全文检索 `sorry|admit|axiom|native_decide|partial|unsafe|implemented_by|extern|opaque|ofReduceBool|trustCompiler`：0 命中。

---

### 2.2 乙（`fm33-pre-absorb/`）：A1–A6、E1 与草稿见证

- **增量范围确认**：`diff -rq -x .lake fm33-pre-stability/NEW4 fm33-pre-absorb/NEW4` 确认乙在 `NEW4/` 中仅新增 3 个文件：`ChanExplore/Absorb.lean`（106 行）、`ChanExplore/AbsorbProof.lean`（351 行）、`ChanTest/AbsorbEval.lean`（44 行）；另在 `NEW4/` 外留有未过编译的草稿 `drafts/AbsorbBoundary.lean`。
- **定义名实核查（审计要点 3）**：
  - `splice?`（`Absorb.lean:10-14`）：保留 `f.start` 与 `p.stop.pivot`，把 `stop.previous` 重接为 `some f.start.pivot` 并校验异型及 `f.start.pivot.first + 3 ≤ p.stop.pivot.first`。不会也不声称重新认证 `ValidPenPair`。
  - `mark`（`:17-23`）：遍历 `xs.take k`，仅在 `p.dir ≠ d ∧ p.start.pivot.extreme ≠ tip` 时检查 `advances d.flip L p.stop.pivot.extreme`；为真则停并返回 `last`，为假（包括 `p.stop = L` 等端情形）则更新 `L := p.stop.pivot.extreme, last := i`。注意 `mark` **不检查越 `tip` 撤销**，依赖上游 `fracIdx = some k` 保证无撤销；且在**有并列**时跳过 `p.start = tip` 不更新 `L`，与 `fracIdx`（`Scans.lean:62-63`）和 `FM33.observeBreakFractal`（`Scans.lean:16`）的并列更新 `L` 语义不一致。
  - `Cut` / `Cut.apply`（`:26-31`）：`c.apply xs = c.head :: xs.drop c.extra`，确实把前 `c.extra` 根笔（连同原首笔 `f` 共 `c.extra + 1` 根）压缩为单根 `c.head`（净删 `c.extra` 根），且可直接作用于同前缀的更长后缀 `xs`。
  - `reduce`（`:41-44`）：先调用 `fracIdx ... 1 xs`；`none` 返回 `some ⟨f, 0⟩`，`some k` 调用 `cutAt d f xs k`。它是以已知确认下标 `k` 为依据的离线/事后收缩算子（在线划分由 `atTime` 用当前前缀长 `k = after.length - 1` 调用 `cutAt` 冻结处方）。
  - `breakPure` / `atTime` / `winner` / `walk` / `trace`（`:47-104`）：
    - `breakPure` 复制 `segmentBreak` 的入口门（`stdFeatureSeq` 末元素、三笔方向、三笔共交、`leftTip` 推进、缺口判别），尾部调用 `FM33.observeBreakFractal`；不含 `extremeVertex` 与 `anyThreePens`。
    - `atTime` 对 `sizes ps.length` 从小到大找首个通过 `breakPure` 与 `segmentOfPens` 的 `n`，仅在 `r = .noGap` 时调用 `cutAt a.dir f after.tail k`（`k = after.length - 1`），有缺口时取 `⟨f, 0⟩`。
    - `winner` 扫描 `ps.inits`，按最短确认前缀（即最早确认时刻）、同刻最小奇数块长取赢家。
    - `walk` 确非退化：每步输出 `w.row`（`endVertex = i + carry + n`, `confirmIdx = some k`），向后传递 `carry := w.cut.extra` 与约化序列 `w.cut.apply (ps.drop (w.size + 1))`；无赢家时走 `openRow`（`confirmIdx = none`）。
    - `confirmedRows`（`AbsorbProof.lean:309`）：保留全部 `confirmIdx.isSome` 的整条 `Row`（含约化段、原终点与确认下标）。
    - **已发现的定义偏差**：如总体结论 #2，当确认前缀中存在 `p.start = tip` 的内包并列笔时，`breakPure` 抬高 `L` 并确认，但 `atTime` 的 `cutAt`→`mark` 未抬高 `L` 而**把确认笔自身吸收进 `c.head`**（`w.cut.extra = confirmIdx`）。
  - `pushPens`（`AbsorbProof.lean:191-193`）：经 `pushPens_uses_real_pushFeature` 以 `rfl` 证实调用的是生产 `Chan.Defs.Base.pushFeature`（`Segment.lean:65`），无阴影定义。
- **前提可满足性与 `noTie` 评估（审计要点 2）**：
  - `witness_nontrivial_satisfiable`（`AuditAbsorb.lean`）经内核 `decide` 证得在 `[10,4,8,6,7,3]` 上 `links`、`f.dir ≠ .up`、`geometry .up`、`noTie` 全部同时成立，且 `fracIdx = some 4`、`c.extra = 2`（非平凡吸收）、`mainIdx = some 2`、`reduce₂.extra = 0`、`pushPens` 单元素且 `n.range = c.head.range`、`(c.apply xs)[2]? = (f::xs)[4]?`。
  - `noTie` 远非空洞：在 0..5 长 2..8 笔的 142,688 条交替共端链中，**65,163 条（45.7%）**满足 `noTie`（含 12,578 例命中、5,595 例发生实际吸收）。但因 `noTie d tip xs` 量化整条剩余后缀而非仅命中前缀，原第 79 课**`上图`**在顶点 3 处的完整后缀 `ps.drop 4` 因命中（`p7=7→11`）之后才出现的 `p9=4→6` 而使 `noTie(full xs) = false`（仅确认前缀 `(ps.drop 4).take 4` 为 `true`）；其余四组（`下图`、`下图改`、`去并列甲`、`去并列乙`）完整后缀均 `noTie = true`。
- **边界草稿见证独立判定（审计要点 5）**：
  - 作者 `drafts/AbsorbBoundary.lean` 仅因 `inspect` 中 lambda 缺 `Pen Int` 类型注解与 `.up` 歧义编译失败（`drafts/boundary-build.log:162-255`）。
  - 本审计在 `AuditAbsorb.lean` 中补全类型注解后（未改原文件），经 Lean 内核 `decide` 证实**两条见证均成立**：
    - `tied_three_check`：`inspectFixed [2, 1, 2, 0] = some (none, none, some 2, true, true, false)`（`links=true, geo=true, noTie=false` 时 `fracIdx = none` 而 `mainIdx = some 2`，反证 `A1_reverse` 不可去 `noTie`）。
    - `skew_three_check`：`inspectFixed [4, 2, 1, 3] = some (some .noGap, none, none, true, false, true)`（`links=true, geo=false, noTie=true` 时闭式同为 `none` 而 `FM33.observeBreakFractal = some .noGap`，反证观察器层不可去 `geometry`）。
    - `short_impossible_check`（对应草稿第 30–41 行）：原样编译通过。
- **独立全量穷举与定向反例（审计要点 5）**：
  1. **0..5 价位、长 2..8 笔全部交替共端链（`d = .up, f = .down`）**（`AuditAbsorbEnum.lean` → `audit-ab-enum.log`）：
     - 总计 **142,688** 条（各长 55 / 190 / 671 / 2,353 / 8,272 / 29,056 / 102,091）。
     - `noTie` 成立 **65,163** 条（命中 12,578、净吸收 5,595）：`reduce=none`、`A1_forward`、`A1_reverse`、`none↔none`、`A2`、`A3`、`A4`、观察器等式 `FM33.observeBreakFractal = Chan.Defs.Base.observeBreak(reduced)` **全部 0 错**。
     - 对偶方向 `d = .down, f = .up` 长 2..6 共 **11,541** 条（`noTie` 6,620、命中 1,199、净吸收 393）：**全部 0 错**。
     - `noTie` 不成立（有并列）**77,525** 条：**28,199 条违反 A1**（`A1_forward` 失效 16,844 例、`A1_reverse` 失效 11,355 例、吞确认笔 3,150 例）；最小 `A1_reverse` 反例为 `[2,1,2,0]`（3 笔），最小 `A1_forward` 反例为 `[2,1,2,0,1,0]`（5 笔）。
  2. **非几何（任意非单调价位）全量穷举 `0..3` 长 3..5 笔**（`AuditExtra.lean` → `audit-ab-extra.log`）：
     - 总计 5,376 条，其中 `noTie ∧ ¬geometry` 共 **2,414** 条（命中 551）：`errA1 = 0, errA4 = 0`；但 `FM33.observeBreakFractal ≠ scanFractal` 检出 **129 例**（最小 `[2,1,0,1]`），`A3`（及 D1）在长 5 上检出 **144 例失效**（最小 `[1,0,0,1,0,0]`，更直观例 `[4,1,2,3,2,1]` 得 `pushed=[(2,4)] ≠ c.head.range=(3,4)`）。
  3. **`trace` 与 A5 穷举**（`AuditAbsorbEnum.lean`、`AuditExtra.lean`、`AuditSwallowCheck.lean`）：
     - `0..4` 长 6（2,037 条）、长 7（5,864 条）、长 8（16,886 条）及 `0..5` 长 6（8,272 条）：`A5` 前缀稳定检查 **0 错**。
     - `0..4` 长 8 的 1,598 条闭段中，279 例触发吸收：`noTie` 204 例中吞确认笔 **0 例**；有并列 75 例中吞确认笔 **75 例（100%）**，最小例 `[0,1,0,3,0,3,1,2,0]`。
  4. **定向反例实测**（`AuditAbsorb.lean` → `audit-ab.log`）：
     - `A4` 去 `noTie` 反例：`[10,4,10,6,8,5,9,7,8,4]`（9 笔），一次收缩 `extra=4, head=10→5`，二次收缩 `extra=2 ≠ 0, head=10→7`。
     - 真实 `parsePens` `trace` 吞确认笔例：`[0,6,2,10,4,10,6,8,5,7,3]`，`winner@0` 得 `size=3, confirmIdx=some 4, cut.extra=4, cut.head=10→5`，确认笔 `8→5` 被并入首笔。
     - 真实 `parsePens` 完整 `segmentBreak` 造缺口反例：`[0,6,2,10,5,9,7,8,4]`（`noTie=true`），旧段末特征 `l=[2,6]` 与原 `f=[5,10]` 无缺口（`breakPure = segmentBreak.main = some .noGap`）；收缩后 `c.head=[7,10]` 与 `l=[2,6]` 产生特征缺口（`hasFeatureGap = true`），观察器 `.noGap` 两边仍同为 `some .noGap`，但完整 `segmentBreak .main` 对约化列返回 **`none`**！
- **E1 第 79 课五组输入复核（审计要点 7）**：
  - 独立运行 `lake env lean ChanTest/AbsorbEval.lean` 与 `AuditAbsorb.lean`：五组均为 `raw=47, pens=11`，解析出的顶点序列与题面所列五组 100% 逐项一致（`vertsMatch=true`），全部输出 `rows=[(0, 3, some 4, 3), (3, 8, some 2, 3), (8, 11, none, 3)]`，第二段首笔分别收缩为 `4→9`、`2→7`、`2→7`、`4→9`、`8→18`。

---

### 2.3 闭式与观察器衔接及同名 `observeBreakFractal` 排查（审计要点 4）

#### 1. `parsePens` 到 A1 再到观察器的逐环衔接表

| 环节 | 形式化命题 | 所在树与位置 | 状态与缺口 |
|---|---|---|---|
| ① 笔解析器不变量 | `parsePens` → `IsChain links ∧ ∀ d, geometry d` | 甲 `ParsePens.lean:251` | **已证**（甲树） |
| ② 原列观察器 = 闭式 | 切片 + `f.dir ≠ d` → `FM33.observeBreakFractal d .noGap ... = scanFractal ...` | 甲 `ParsePens.lean:262` | **已证**（甲树；仅 `.noGap` 观察器层，非 `Pre079` 版） |
| ③ 闭式 ↔ 闭式下标 | `(fracIdx ... 1 xs).map (fun _ => .noGap) = scanFractal ...` | 甲/乙同本 `Compare.lean:13` | **已证**（仅投射是否命中，不保留下标） |
| ④ 首笔并入统一定理 | `links + f.dir ≠ d + noTie` → `fracIdx` 与约化 `mainIdx` 命中同一原笔（第 3 笔） | 乙 `AbsorbProof.lean:104,133` | **已证**（乙树；**新增市场前提 `noTie`，`parsePens` 不保证**；且甲乙未合入同树） |
| ⑤ 约化闭式下标 ↔ 闭式 | `(mainIdx ... 1 ...).map (fun _ => .noGap) = scanMain ...` | 甲/乙同本 `Compare.lean:6` | **已证** |
| ⑥ 约化几何 + 主线观察器 | `A2` + `dir_next` + `T1` → `Chan.Defs.Base.observeBreak d .noGap ... = scanMain ...` | 乙 `AbsorbProof.lean:12,157` + `RawMain.lean:71` | **各分环已证，但 ②–⑥ 的观察器层端到端组合定理在两树均未立项证明（仅口头衔接）** |
| ⑦ 上升到完整 `segmentBreak` | `breakPure` / `segmentBreak` 前后对比 | `Segment.lean:141-159` | **不成立**：反例 `[0,6,2,10,5,9,7,8,4]` 证明收缩可凭空造出特征缺口，令 `segmentBreak .main` 变 `none` |

- 另确认：A1 使用的 `fracIdx`/`mainIdx`（`Scans.lean:49-64`）与 P3/P5 使用的 `scanFractal`/`scanMain`（`Scans.lean:31-47`）同出一份逐字节一致的 `ChanExplore/Scans.lean`，并由 `Compare.lean:6-18` 的 `mainIdx_spec`/`fracIdx_spec` 绑定。

#### 2. 两版同名 `observeBreakFractal` 溯源

| 符号 | 定义位置 | `.noGap` 判定行 | 使用方 | 差异实测 |
|---|---|---|---|---|
| `FM33.observeBreakFractal` | `ChanExplore/Scans.lean:7-29`（`closed-form` / `stability` / `parsepens` / `absorb` 四树完全相同） | `if p.dir ≠ d && turned`（`:25`，删去破首笔终点与 `p.start = tip` 两项） | 甲 `ParsePens.lean:265`；乙 `Absorb.lean:58`（`breakPure`）、`drafts/AbsorbBoundary.lean:17,34` | `[2,1,2,0]` 返回 `none`；0..5 长 3–6 无并列 6,565 例与 `Pre079` 0 差，有并列 4,921 例中 **3,143 例不同** |
| `Pre079.observeBreakFractal` | `fm33-pre-079-check/NEW4/ChanTest/Pre079Eval.lean:15-37` | `if p.dir ≠ d && (turned || p.start.pivot.extreme = tip)`（`:33`，保留并列支） | 仅 `Pre079Eval.lean`（甲、乙两树均无此文件） | `[2,1,2,0]` 返回 `some .noGap`（与生产 `observeBreak` 同）；第 79 课五组顶点 3 处因确认前无并列笔而与 `FM33` 同为 `some .noGap` |

---

## 3. 跑过的命令与结果清单

全部命令在受限目录 `/Volumes/AgentStorage/fm/tmp/fm33-pre-audit2/`（日志在 `logs/`，自写验证脚本在 `tmp/`）执行；所有 Lean 构建与求值均经 `sandbox-exec` 禁网且仅允许写入 `fm33-pre-audit2/`：

1. **资源与基线**：`date -u && df -h /Volumes/AgentStorage`（可用 16 GiB）；`cp -cRP` 克隆甲、乙两树至 `work/`，最终 `du -sh` 113 MiB。
2. **`Chan/Defs` 完整性与增量差异**：
   - `find Chan/Defs -type f | sort | xargs shasum -a 256` 对比 `2296-new4` 与甲、乙：各 27 文件，0 差异（`logs/{orig,pp,ab}-defs.sha256`）；`diff -rq` 确认整个 `Chan/`、`ChanDyn/`、`ChanChallenge/`、`lakefile.toml`、`lean-toolchain` 一致。
   - `diff -rq -x .lake` 确认甲相对 `closed-form` 仅增 `ParsePens.lean`，乙相对 `stability` 仅增 `Absorb.lean`、`AbsorbProof.lean`、`AbsorbEval.lean`。
3. **关键词扫描**：`rg -n '\b(sorry|admit|axiom|native_decide|partial|unsafe|implemented_by|extern|opaque|ofReduceBool|trustCompiler)\b'` 扫甲、乙（含 `drafts/`）：甲 0 命中；乙仅继承的 `ChanTest/StabilityEval.lean:95` 含 1 处 `partial def enumUp`（无定理引用）。
4. **甲重编译（默认与 `--wfail`）**：删除 `ChanExplore/ParsePens.*` 后分别运行 `lake build --no-ansi` 与 `lake build --wfail --no-ansi`：均退出码 0、3648 jobs、0 警告（`logs/pp-build-{default,wfail}.log`）。
5. **乙重编译（默认、`--wfail`、定向 `--wfail` 与 E1 求值）**：删除 `Absorb.*`、`AbsorbProof.*`、`AbsorbEval.*` 后运行：
   - `lake build --no-ansi`：退出码 0、3668 jobs、3 处警告（`logs/ab-build-default.log`）。
   - `lake build --wfail --no-ansi`：退出码 1，失败目标 `ChanExplore.ByTime`、`ChanExplore.Position`、`ChanTest.AbsorbEval`（`logs/ab-build-wfail.log`）。
   - `lake build --wfail --no-ansi ChanExplore.Absorb ChanExplore.AbsorbProof`：退出码 1，因依赖 `ChanExplore.ByTime` 警告失败，`Absorb`/`AbsorbProof` 自身 0 警告（`logs/ab-build-wfail-mod.log`）。
   - `lake env lean ChanTest/AbsorbEval.lean`：退出码 0，五组均输出 `raw=47 pens=11 exact=true rows=[(0, 3, some 4, 3), (3, 8, some 2, 3), (8, 11, none, 3)]`（`logs/ab-eval.log`）。
6. **独立 Lean 验证脚本**：
   - `lake env lean tmp/AuditParsePens.lean`（甲树）：退出码 0，重验 5 条公开定理公理、5×2 规则策略组合、`nonFreeBars` 非无包含 6 笔实例及 `nonFree_T1_T2_nontrivial`（`logs/audit-pp.log`）。
   - `lake env lean tmp/AuditTiePolicy.lean`（甲树）：退出码 0，证实 `.preferEarlier` 与 `.preferLater` 在 `tieInput` 上产出不同合法链（`logs/audit-pp-tie.log`）。
   - `lake env lean tmp/AuditAbsorb.lean`（乙树）：退出码 0，重验 19 条公理、`pushPens_uses_real_pushFeature`（`rfl`）、内核 `decide` 证得 `tied_three_check` / `skew_three_check` / `tied_three_pre079_vs_fm33` / `witness_nontrivial_satisfiable`、复核 E1 五组精确顶点、复现 A4 反例 / `trace` 吞确认笔 / D1 非几何反例 / `segmentBreak` 造缺口反例（`logs/audit-ab.log`）。
   - `lake env lean --run tmp/AuditAbsorbEnum.lean`（乙树）：退出码 0，穷举 `0..5` 长 2..8（142,688 条 `d=.up` + 11,541 条 `d=.down`）及 `trace`（`logs/audit-ab-enum.log`）。
   - `lake env lean --run tmp/AuditExtra.lean` 与 `tmp/AuditSwallowCheck.lean`（乙树）：退出码 0，穷举 `0..3` 非几何 5,376 条、`FM33` vs `Pre079` 对比 11,486 条、`trace` `0..4` 长 8 共 16,886 条并拆分有/无并列吞确认笔统计（`logs/audit-ab-extra.log`、`logs/audit-ab-swallow.log`）。

---

## 4. 未覆盖项

- **前序模块全量清缓存重编译**：甲乙两树复用自前序任务的未改动模块（`Chan/`、`Scans`、`Closed`、`RawMain`、`Compare`、`Lattice`、`Stability`、`ByTime`、`ClockSpec`、`Extreme`、`Position`、`Race`、`Minimum`）本次依赖上轮审计 `fm33-pre-audit/AUDIT.md` 的全量重编译结果与本轮的字节级 `diff -rq` 一致性核对，未再次删除 Mathlib 或前序模块 `.olean` 做全量冷编译（但本轮新增的 `ParsePens`、`Absorb`、`AbsorbProof`、`AbsorbEval` 全部删除 `.olean`/`.ir` 从源码冷编译）。
- **更大规模穷举**：`AuditAbsorbEnum.lean` 对 `d = .up` 完整覆盖 `0..5` 长 2..8 笔，对偶方向 `d = .down` 覆盖至长 6 笔（因序对偶对称未重复跑长 7–8）；`trace` 穷举覆盖 `0..4` 长 6–8 笔与 `0..5` 长 6 笔，未跑 `0..5` 长 8 笔 `trace`（因有 10 万+ 链且 `0..4` 长 8 已充分暴露吞确认笔机制与验证 A5）。
- **跨两树合并后的端到端组合定理**：受「不改受审树、不替作者补证明」边界限制，未把甲的 `ParsePens.lean` 与乙的 `AbsorbProof.lean` 合并编译并补写观察器层组合定理。
