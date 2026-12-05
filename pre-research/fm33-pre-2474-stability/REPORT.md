# 票 #2474 第二步：组合候选的结构定理与剩余分歧一致域（`fm33-pre-2474-stability`）

> 状态：进行中（A、B 项核心定理已通过 `--wfail` 内核编译；C、D 项与全量 10 笔枚举收尾中，完成后更新本报告）。

## 一、结论汇总

1. **A 项（组合候选延拓稳定，对应原文 `071:38`）**：**成立，已由 Lean 内核定理证毕**（`FM33.Combo.Stable.combo_stable`、`combo_stable_append`、`combo_stable_endpoints`）。最小前提为共端链（`pens.IsChain links`）与双向几何（`∀ d, geometry d pens`），**不需要无并列前提**，适用于任意线序价位 `P`、任意起点 `start` 与任意截断或追加长度。
2. **B 项（良构与确定性）**：**全部由 Lean 内核定理证毕**（`FM33.Combo.WellFormed.walkB81_fuel_indep`、`combo_deterministic`、`combo_wellformed_uncond`、`combo_wellformed`）。
3. **C 项（端点与实际高低点）**：待补枚举全量数字与最短反例内核定理（初测已确认：已确认线段的起点与终点均可非原始笔区间实际极值，起点违反最短 6 笔，终点违反与未完成末段将分开列明）。
4. **D 项（原文未讲三处分歧变体）**：三处变体（D1 分界前 K 线式方向、D2 按并入后元素判缺口、D3 确认笔只并紧邻一根）在 26 组正文判例上初测全部为 `26 / 26` 全合（内核求值 `ComboVariantsTable26.lean` 与一致域定理 `ComboVariantsAgree.lean` 正在编译与整理）。

## 二、A 项：组合候选的延拓稳定

### 2.1 枚举检查

（待全量 0 至 5、1 至 10 笔双向枚举 `ENUM.log` 及 11 至 18 笔随机样本结果落盘后填入。）

### 2.2 形式化定理与前提说明

核心产物：`NEW4/ChanExplore/ComboStable.lean`。

组合候选 `FM33.Combo.traceB81` 在 `FM33.Absorb.B.traceB`（M4b + 按确认时刻取候选）基础上新增的唯一成分，是 `observeBreakFractal81` 中第二种情况（`.secondFractal`）的同笔检查顺序调整（先更新两列特征序列并认分型，分型未成再查是否创出原方向新极值）。证明围绕以下三点闭合：

1. **第一种情况恒等**（`observeBreakFractal81_noGap_eq`）：当 `kind = .noGap` 时，`observeBreakFractal81` 与原纯分型观察器 `observeBreakFractal` 对任意笔列逐笔相等。因此 `r = .noGap` 的确认提取、闭式 `T2`、定位引理 `locate_all` 与确认笔 `sweep` 二分分析完全沿用。
2. **第二种情况无并入收缩**：当赢家以 `r = .secondFractal` 确认时，`atTime81` 固定取恒等处方 `⟨f, 0⟩`，`reduceB` 不做 `edit` / `sweep` 收缩，余尾严格保持前缀且继承共端链与双向几何；且 `winner81` 通过 `ps.inits.findSome?` 按确认时刻取最早赢家，只要 `xs <+: ys` 即自动满足 `winner81 0 0 ys = some w`。
3. **新增顺序下的关键无赢家引理**（`secondFractal81_two_none` 与 `rewrite_tail_no_winner81`）：当确认笔在旧前缀余尾触发 `sweep` 延拓改写时，旧约化笔列余尾在唯一可能进入 `.secondFractal` 分支的情形下只剩两笔 `[cX, x]`（首笔同向、次笔反向），第二特征序列栈长至多为 1，不可能形成三元分型（`recentFeatureTurn` 恒为 `false`）。即使改为「先认分型、后查新极值」，该分支仍恒返 `none`，从而旧约化笔列必无已确认段（`winner81 0 0 qsX = none`）。

所用全部前提仅两项：
- `ch : pens.IsChain links`（相邻笔共端，进而方向严格交替且起止 K 线间距满足拼接条件）；
- `hg : ∀ d, geometry d pens`（双向几何，即每根笔的区间包络与其起止分型方向一致，真实 `parsePens` 输出自动满足）。
不需要无并列前提（`(starts pens).Nodup` 或 `noTie` 均已去除）。

## 三、B 项与 C 项

### 3.1 B 项：良构与确定性

核心产物：`NEW4/ChanExplore/ComboWellFormed.lean`。

1. **确定性与燃料无关**（无任何前提）：`walkB81_fuel_indep` 证明对任意 `ps.length ≤ f₁, f₂`，`walkB81 pos ps f₁ = walkB81 pos ps f₂`（每确认一段至少消耗 3 笔，永不因燃料耗尽截断）；`combo_deterministic` 给出 `traceB81 pens start` 由输入唯一确定。
2. **无条件基础良构**（`combo_wellformed_uncond`，仅需 `start ≤ pens.length`）：输出的每一段内部至少 3 笔且为奇数笔（`3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1`），原始顶点跨度满足 `start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧ r.endVertex ≤ pens.length`，相邻段首尾相接（`r₁.endVertex = r₂.seg.firstPen`），首段起于 `start`，除末段外全部已确认（`∀ r ∈ rs.dropLast, r.seg.endedBy.isSome`）。
3. **共端链完整良构**（`combo_wellformed`，仅需 `pens.IsChain links` 与 `start ≤ pens.length`，无需几何前提）：在基础良构上进一步证明每段覆盖的原始笔数恒为奇数（`(r.endVertex - r.seg.firstPen) % 2 = 1`），且相邻段方向严格交替（`r₁.seg.a.dir ≠ r₂.seg.a.dir`）。

### 3.2 C 项：端点与实际高低点

（待全量枚举结果与最短反例内核定理完成后填入。）

## 四、D 项：原文未讲三处分歧面与一致域

（待 `ComboVariantsTable26`、`ComboVariantsAgree` 与 `ENUM.log` 完成后填入三张小表。）

## 五、每条定理的陈述原文

（待全部模块编过并核完公理后逐字汇总全部新增公开定理。）

## 六、没做完或证不出的

（进行中。）

## 七、产物清单、摘要与日志位置

（收尾时补齐全部 sha256、日志路径与镜像提交 SHA。）
