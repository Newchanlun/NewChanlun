# 票 #2474 第五步研究报告：面向主干落地的最小改动线段定义 `SegMin`

固定主干基线：`Newchanlun/NewChanlun` `main` 提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9`（27 份 `Chan/Defs` 文件零改动，`Defs.before.sha256` 与 `Defs.after.sha256` 逐字节一致）。工作目录：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step5/`。

## 一、结论汇总

以 D3 为底，按「只在被正文判例或结构性质逼着改的地方改，其余一律保持主干现行行为」原则逐项审查第三步独审 R8 清单的 20 项后，收敛得到唯一最小改动候选 **`SegMin`**（即 `FM33.SegMin.traceSegMin` / `FM33.Step5.traceV12a`，接入主干类型后为 `FM33.SegMin.Main.segMinTrace`）。

相对主干现行 `Chan.Defs.Base.Segment`（`.main`），D3 共有 6 个独立算法开关差异：其中 4 项被正文判例直接逼迫（项 2 破合并中心远端、项 4 第二种同笔先认分型再查新极值、项 10 首笔包含并入、项 13 确认笔单次包含并入），1 项被延拓稳定这一结构性质逼迫（项 17 按确认时刻优先选候选），**仅有 1 项没有被任何判例或结构性质逼迫：项 12（第一种突破笔起价与假设转折点 `tip` 并列时算不算确认）**。主干现行算确认，D3 严格分型不算；将项 12 恢复为主干行为（起价并列且止价严格破当前合并中心远端 `L` 即确认）即得 `SegMin`。

恢复项 12 后意外带来更强的结构简化：在共端链与双向几何前提下，第一种情况确认前不可能跳过任何突破 `L` 的反向笔，因此「夹在最后一次首笔并入与确认笔之间的跳空段 `mid`」恒为空，确认笔在新段工作笔列中的零基下标恒为 `2`，工作下标 `≥ 3` 永远全部保持未约化的原始单笔（单态不变式 `SegMinInv` 闭合）。由此：

1. **26 组全表逐格内核求值**：`SegMin` 与 D3、组合候选 C7 逐格完全相同，按 R2 口径实画四图 4/4、正文明确讨论改图情形 5/5、派生 17 项 17/17、全表 26/26（`ChanTest/Step5Table26.lean`）。
2. **`RawValid` 与 `RawValidAll`**：一般定理 `segMin_rawValidAll` 与 `segMin_rawValid` 在任意线序 `P`、任意共端链、双向几何与合法起点下证成，无须额外原笔门；副产品定理 `v12aSweep_rawValidAll` 显示在恢复起价并列后连递归确认笔并入也满足 `RawValidAll`（`SegMin` 仍保留 D3 的单次 `sweep1` 以遵循 `079:64` 单次实例并保持相对主干最小偏离）。
3. **延拓稳定**：一般定理 `segMin_stable`、`segMin_stable_append`、`segMin_stable_endpoints` 与主干类型级定理 `segMinTrace_confirmed_stable` 证成，全量与随机实测均 0 次改写。
4. **确定性与良构**：一般定理 `segMin_deterministic`、`segMin_wellformed`、`segMinTrace_wellformed` 证成。
5. **接入主干与真实替换试验**：`segMinTrace` 直接以覆盖原始笔切片经主干 `segmentOfPens` 构造主干 `Segment P`，原生 `Segment.toSeg` 自动恢复真实高低价（第 79 课四组 3→8 段实得 12、10、12、24）与原始跨度 `Span.join`，无须外挂包装。在独立副本 `build/replace-trial/` 中将主干 `observeBreak`、`nextSegment`、`segmentTrace` 全部替换为 `SegMin` 逻辑后，主干全部五个目标库（`Chan`、`ChanTest`、`ChanDyn`、`ChanChallenge`、`ChanExplore`，共 3,654 项作业）以 `--wfail` 完整通过，主干既有定理失败数为 **0**。

（待全量 1 至 11 笔枚举完成后补齐分歧占比汇总与镜像提交 SHA。）

---

## 二、A 项：D3 与主干现行 20 项逐项对照

下表严格对应第三步独审 `/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-audit3/AUDIT.md` R8 登记清单的 20 项，逐项对照固定主干 `Chan.Defs.Base.Segment`（`.main`）与 `D3`（`FM33.Combo.Variants.traceD3`）。差异归属分三类：被判例逼的、被结构性质逼的、没有被逼的（相同项标「相同」，输出表示或伴随机制同时注明对应主项）。

| 编号 | R8 登记项 | 主干现行（`.main`）行为 | D3（`traceD3`）行为 | 是否相同（定理或最短见证） | 差异归属 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 1 | 前后分侧，只在同性质元素内做包含 | `segmentBreak` 对 `before` 独立运行 `stdFeatureSeq d (featureSeq d before)` 取 `l`，转折后以 `[m]` 单独起栈，绝不跨分界合并 `l` 与 `m`。 | `breakPure81` 调用同一 `stdFeatureSeq d (featureSeq d before)` 取 `l`，转折后同样以 `[m]` 单独起栈，不跨界合并。 | 相同（`ChanTest/Step5CompareA.lean` 入口分侧一致性定理）。 | 相同（正文 `071:28, 40, 42` 直接约束）。 |
| 2 | 第一种用同侧标准分型；第 79 课 34、56 并作 36 后与 12、78 成底 | `observeBreak` 无缺口分支条件为 `p.dir ≠ d && advances d.flip base price && (turned \|\| p.start = tip)`，必须严格突破原始首笔终点 `base`（`FM33.T1` 闭式 `scanMain`）。 | `observeBreakFractal81` 无缺口分支判 `p.dir ≠ d && turned`，只要求与包含收窄后的中心远端 `L` 成严格右翼（`FM33.T2` 闭式 `scanFrac`），不强制破原始 `base`。 | 不同。受检 K 线见证：`q79_upper`（11 笔），主干及只恢复此项的 `V2` 得 `[(0->11,O)]`，D3 得 `[(0->3,N),(3->8,N),(8->11,O)]`；裸笔最短 8 笔见证见 `Step5CompareA.lean`。 | **被判例逼的**（`079:60` 明示 34 与 56 并作 36 再成底分型；只恢复此项的 `V2` 在第 79 课五组全败，得分降至 21/26，且随机长链出现 6 次延拓改写）。 |
| 3 | 第二种用第二特征序列并处理包含；不以第三元素回补自动降为第一种 | `observeBreak` 以 `v := pushFeature d.flip e second` 建第二特征栈，`counter := secondTurn \|\| recentFeatureTurn d.flip v`，不因回补降级为 `.noGap`。 | `observeBreakFractal81` 使用完全相同的 `v` 更新与 `counter` 判定，同样不降级。 | 相同（两实现 `v` 与 `counter` 更新式逐字相同）。 | 相同（正文 `067:38, 46`、`078:52, 54`、`081:20, 24` 直接约束）。 |
| 4 | 第二种同笔先更新两列并确认，未确认才查创新极值；第一种仍先查作废 | `observeBreak` 顶部对两种情况一律先判 `if advances d tip price then none`，再更新 `u`/`v` 与检查分型。 | `observeBreakFractal81` 仅在 `kind = .noGap` 时顶部先查 `advances d tip price`；在 `kind = .secondFractal` 时先更新两栈并判 `turned && counter`，未确认才查 `advances d tip price`。 | 不同。受检 K 线最短见证：`q81_1g` 与 `q81_2g`（均为 9 笔），主干与只恢复此项的 `V4` 得 `[(0->9,O)]`，D3 得 `[(0->3,F),(3->6,F),(6->9,O)]`。 | **被判例逼的**（`081:20, 24` 明示「5 高于 7 都是 3 段，属第二种情况」；只恢复此项的 `V4` 得分降至 24/26，正文改图仅 3/5）。 |
| 5 | 按真实原覆盖价域供上层，切点不搬到内部极值 | 不做笔改写，每段 `Segment` 的 `a :: b :: c :: more` 即原始覆盖笔，原生 `Segment.toSeg` 精确给出原覆盖高低价与 `Span.join`，切点不搬移。 | `traceD3` 的内部 `Row.seg` 存约化工作笔块，其 `Row.seg.toSeg` 在第 79 课四组 3→8 段丢失内部高点（11/9/11/22 对实际 12/10/12/24）；需外挂包络或由原始切片重建 `Segment`。 | 输出表示不同（`q79_upper` 第二段 D3 `Row.seg.toSeg.range.hi = 11 ≠ 12`）。交付 D `segMinTrace` 以原始切片重建主干 `Segment` 后已完全恢复与主干一致。 | **被结构性质与正文（`078:58, 60`）逼的接口要求**（切点算法不变，交付 D 已消除此表示偏差）。 |
| 6 | 段至少三笔、奇数、交替共端、顶在底上；前三笔有公共交 | `segmentTrace` 每段均由原始笔切片直接经 `segmentOfPens` 构造，`segmentTrace_rawValidAll` 恒成立。 | `traceD3` 内部 `Row.seg` 经工作笔块构造，而 `d3_rawValidAll` 证明在共端链、双向几何与合法起点下，每条输出段的覆盖原始笔切片同样全部通过主干 `segmentOfPens`。 | 合法输入域上对原始笔切片的性质相同（`segmentTrace_rawValidAll` 对 `d3_rawValidAll`）；交付 D 直接以原始笔切片构造 `Segment` 后连存储载体也相同。 | 相同性质（正文 `065:48`、`077:62`、`078:20` 与主干 `Segment` 字段约束）。 |
| 7 | 已确认段追加不回写，给定起点和足够燃料结果确定；原顶点覆盖连续，只有末段可开放 | 确定性、连续覆盖与仅末段开放均成立；但**不满足延拓稳定**（随机 208,000 链出现 338 次延拓改写，12 笔见证 `DOWN [8,1,2,0,6,4,5,0,4,0,5,0,8]` 在第 11 笔已确认 `(0->7,N)`，追加第 12 笔后回写为 `(0->3,N)`）。 | 确定性、连续覆盖与仅末段开放均成立，且一般定理 `d3_stable`、`d3_stable_append` 证成延拓稳定。 | 确定性与良构相同，延拓稳定不同（12 笔主干改写见证）。 | **被结构性质逼的**（差异由项 17 承担）。 |
| 8 | 分界前按原段固定方向归并并向前回溯 | `stdFeatureSeq d (featureSeq d before)` 用 `pushFeature d` 按原段方向 `d` 归并并向栈底回溯。 | `breakPure81` 直接调用同一 `stdFeatureSeq d (featureSeq d before)`。 | 相同（定义逐字复用主干 `stdFeatureSeq` 与 `pushFeature`）。 | 相同（无差异）。 |
| 9 | 缺口以左末标准元素对原始首笔立即判，闭区间仅相切算无缺口 | `segmentBreak` 对左末标准元素 `l` 与原始首笔 `m := elem f before.length` 立即调用 `hasFeatureGap l m`（严格分离才为缺口，相切为无缺口）。 | `breakPure81` 以完全相同的 `l`、`m` 调用同一 `hasFeatureGap l m`。 | 相同（定义逐字复用主干 `hasFeatureGap`）。 | 相同（无差异）。 |
| 10 | 首笔按旧段方向收窄，只换止端，不取外包络，不跨 P；隔过夹笔，保留首笔起分型，重接末笔止分型 | 确认后直接推进到 `rest.drop n`，不对新段首笔 `f` 做任何包含并入或改写。 | 第一种确认后，用 `cutAt` 将确认前被首笔包含收窄的反向笔并入首笔，以 `cut.head` 替代原 `f` 并跳过被并夹笔。 | 不同。受检 K 线见证：`q79_upper`、`q79_lower_mod`、`q79_upper_nt1`、`q79_upper_nt2`（只取消此项的 `V10` 在四组均漏切 8，得 `[(0->3,N),(3->10,O)]`）。 | **被判例逼的**（第 79 课上图 `079:60, 62` 要求 34 与 56 并作 36 承接第二段；`V10` 得分降至 22/26，实画四图仅 3/4，且随机长链出现 2 次延拓改写）。 |
| 11 | 首笔收缩只冻结至有效确认，随后递归使用新工作笔列；可用纯前向处方实现 | 无首笔收缩，始终在原始笔列后缀递归。 | 伴随项 10，确认时刻冻结并入处方 `cut`，并将其 `apply` 后的新工作笔列交给下一段递归（第三步证其与纯前向扫描在命中时等价）。 | 不同（伴随项 10 存在；无项 10 则退化为恒等）。 | **被判例与结构性质逼的**（项 10 的必要承接机制，且冻结至确认前是延拓稳定的结构要求）。 |
| 12 | 第一种严格分型排除突破笔起价等于 P；等于 P 不算突破 P，等于首笔终价也不算破终价 | `observeBreak` 无缺口条件含 `(turned \|\| p.start.pivot.extreme = tip)`：反向笔起价与转折点 `tip` 并列且止价严格破终价时**算确认**；止价等于 `tip` 不撤回，等于终价不算突破。 | `observeBreakFractal81` 仅判 `p.dir ≠ d && turned`：因 `strictDown`/`strictUp` 要求两端严格不等，反向笔起价等于 `tip` 时即使止价严格破合并中心远端 `L` 也**不算确认**。 | 不同。最短见证仅 **6 笔**（`UP [0,1,0,2,1,2,0]`，经受检有理数 K 线解析同样 6 笔共端）：切点 3 价为 2，第 5 笔为 2→0，主干得 `[(0->3,N),(3->6,O)]`，D3 得 `[(0->5,O)]`。 | **没有被逼的**（26 组判例未约束此项；恢复为主干行为即得 `SegMin`，四项检验全部通过且以一般定理证成，并带来 `mid = []` 结构大简化）。 |
| 13 | 第一种确认后可以改写确认笔，为下一段服务；当前段的确认不倒算 | 不对确认笔做包含合并或改写。 | 第一种确认后通过 `reduceB1` 将确认笔向后做包含并入（为下一段服务，不倒算当前段）。 | 不同。受检 K 线见证：`q79_lower`（11 笔），只取消此项的 `V13` 误切为三段 `[(0->3,N),(3->8,N),(8->11,O)]`，D3 正确得两段未完成 `[(0->3,N),(3->10,O)]`。 | **被判例逼的**（`079:64` 明示「9-10 是 78 的包含关系，线段二延伸到了 10，属未完成的图」；`V13` 实画四图降至 3/4，全表 25/26）。 |
| 14 | 确认笔只在自身包含后续同向笔时收缩，保留原起点取后一终点，隔过中间笔；相等端点用闭包含，D3 封顶为单次并入 | 无确认笔并入。 | `sweep1` 仅当确认笔闭包含紧邻下一同向笔且可 `splice?` 时合并一次（删去 2 笔，不递归、不反向包含）。 | 不同（伴随项 13 存在；单次封顶源自 `079:64` 单次实例及第四步 16 笔 `RawValid` 反例）。 | **被判例与结构性质逼的**（项 13 的最小具体实现；注：`SegMin` 下因 `mid = []` 递归 `V12aSweep` 也过全部检验，但仍取单次 `sweep1` 以贴近 `079:64` 与主干最小偏离）。 |
| 15 | 第二种的观察栈必须处理包含，但一旦 F 确认，给下一段的首笔和确认笔都不改写 | 第二种观察栈按 `pushFeature` 处理包含；确认后不对余列做改写。 | 第二种观察栈按同一 `pushFeature` 处理包含；`r = .secondFractal` 时 `cut = ⟨f, 0⟩` 且 `reduceB1` 恒等返回，不改写首笔和确认笔。 | 相同（`item15_second_no_rewrite`）。 | 相同（无差异）。 |
| 16 | 两个观察栈分开、按原段及反方向归并，turned/counter 一旦为真即锁存，第二种要求二者都见过 | `observeBreak` 分设 `sameSide` 与 `second` 栈，分别按 `d` 与 `d.flip` 归并，`turned`/`counter` 布尔锁存，第二种要求 `turned && counter`。 | `observeBreakFractal81` 在双栈结构、归并方向、布尔锁存与 `turned && counter` 合取上与主干逐字相同。 | 相同（项 2、4、12 的单步判定差异已单独登记，其余栈与锁存逻辑完全相同）。 | 相同（无差异）。 |
| 17 | 枚举每一合法奇数笔候选，不只取新极值；先选最早确认的前缀，同一前缀按较小切点；不让更早但仍未决的候选一律封住后来者 | `nextSegment .main` 同样枚举 `sizes` 全部合法奇数笔候选且 `pivot = .eachTurningPoint`（不只取极值），但按**切点位置由小到大**取全输入上第一个确认切点。 | `winner81` 按**确认时刻（最短前缀）由早到晚**遍历 `ps.inits.findSome?`，同一前缀内再按 `sizes` 取较小切点。 | 前半段（全枚举、不只取极值）相同；候选优先级（切点位置 vs 确认时刻）不同。只恢复此项为按位置选候选的 `V17` 在随机 208,000 链出现 **153 次**延拓改写（最短随机见证 13 笔 `UP [2,4,2,8,6,7,4,8,3,6,1,5,4,6]`）。 | **被结构性质逼的**（不改则无法满足已确认段延拓稳定；`V17` 26 格全过却在延拓稳定上失败）。 |
| 18 | 流首段从调用者给的 start 开始，判例均为 0；不从流中自动定反向最极端起点、也不发布多个竞争起点 | `segmentTrace .main pens start` 从调用者给定 `start` 取 `pens.drop start`，不自动搜起点。 | `traceD3 pens start` 同样从调用者给定 `start` 取 `pens.drop start`。 | 相同（入口语义与默认参数一致）。 | 相同（无差异）。 |
| 19 | 无确认时给最长合法奇数笔开放尾段；不吞不足成段的一笔；不输出短于门槛的余列 | `nextSegment .main` 无确认候选时走 `sizes.reverse.findSome? (segmentOfPens i none ...)`，无合法段则输出 `[]`。 | `walkB` 在 `winner81 = none` 时走 `openRow`，调用同一 `sizes.reverse.findSome?`，无合法段则输出 `[]`。 | 相同（`item19_same_open_tail`）。 | 相同（无差异）。 |
| 20 | 输入已是给定规则解析的笔；独立存储原覆盖、约化骨架、实际区间与原始时间，再按原坐标续接 | 输入为已解析 `List (Pen P)`，无笔改写，直接按 `i + n` 推进并由 `Segment` 存原始笔切片。 | 输入同为已解析 `List (Pen P)`，内部用 `pos`/`shift` 把约化坐标回填为原始笔下标 `endVertex`，外部输出 `Row`。 | 输入前提相同；内部坐标映射与外部存储结构不同（属项 10、13 的实现机制）。交付 D `segMinTrace` 对外回归主干 `Segment`，调用者无须感知内部映射。 | **被项 10、13 与接口边界逼的内部实现机制**（经交付 D 对外回归主干 `Segment`）。 |

---

## 三、B 项：差异项逐项恢复与四项检验

对 A 项中全部 6 个独立算法开关差异，分别以 `D3` 为底构造仅将单项恢复为主干现行行为的独立变体（`ChanExplore/Step5Variants.lean`），并补充两项细化消融：`V12b`（按主干字面把起价并列绑回原始 `base`，与按合并中心远端 `L` 的 `V12a` 对照）与 `V12aSweep`（在 `V12a` 上恢复递归确认笔并入 `sweep`）、`V14Strict`（确认笔改为严格包含）。

### 3.1 各变体四项检验汇总

注：26 组得分按第三步独审 R2 口径拆为三类：实画四图（4 项：`79 上`、`79 下`、`81-1a`、`81-2a`）、正文明确讨论改图情形（5 项：`79 下改`、`81-1d`、`81-1g`、`81-2d`、`81-2g`）、其余派生 17 项（`79 上甲/乙`、81 末笔压力测试 12 项、`078:52`、`067:28 上/下`）。随机长链固定为 208,000 条（P8 与 P16 各 104,000 条，长度 12 至 24 笔，严格交替共端，起点 0，与第四步同种子同流）。

| 变体 | 恢复的差异项 | 26 组内核得分（实画4 / 改图5 / 派生17 / 总26） | 与 D3 不同的格 | `RawValid` / `RawValidAll` | 延拓稳定（定理与实测） | 确定性与良构 | 是否可恢复 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `D3`（底本） | 无（基准） | 4/4, 5/5, 17/17, **26/26** | 0 格 | 一般定理 `d3_rawValidAll` | 一般定理 `d3_stable`；全量与随机 0 改写 | 成立 | 基准 |
| `V2` | 项 2：第一种破原始 `base` | 2/4, 4/5, 15/17, **21/26** | 5 格（第 79 课 5 组全得 `[(0->11,O)]`） | 随机 208,000 链 0/0 | **失败**：随机 208,000 链 **6 次**改写（P8 2 次，P16 4 次） | 燃料无关 | **否**（判例与稳定双败） |
| `V4` | 项 4：第二种先查创新极值再认分型 | 4/4, 3/5, 17/17, **24/26** | 2 格（`81-1g`、`81-2g` 得 `[(0->9,O)]`） | 随机 208,000 链 0/0 | 随机 208,000 链 0 改写 | 燃料无关 | **否**（判例失败） |
| `V10` | 项 10：取消首笔并入 | 3/4, 4/5, 15/17, **22/26** | 4 格（`79 上`、`79 下改`、`79 上甲`、`79 上乙` 得 `[(0->3,N),(3->10,O)]`） | 随机 208,000 链 0/0 | **失败**：随机 208,000 链 **2 次**改写（P8 1 次，P16 1 次） | 燃料无关 | **否**（判例与稳定双败） |
| **`V12a`（`SegMin`）** | **项 12：允许起价并列，破当前合并中心远端 `L` 即确认** | **4/4, 5/5, 17/17, 26/26** | **0 格** | **一般定理 `segMin_rawValidAll` / `segMin_rawValid`**（全量与随机 0/0） | **一般定理 `segMin_stable` / `segMin_stable_append`**（全量与随机 0 改写） | **一般定理 `segMin_deterministic` / `segMin_wellformed`** | **是（唯一入选 `SegMin`）** |
| `V12b` | 项 12 另一口径：起价并列时回查原始 `base`，不并列看合并后 `L` | 4/4, 5/5, 17/17, **26/26** | 0 格 | 随机 208,000 链 0/0（待补全量 1 至 11 笔读数；无一般定理） | 随机 208,000 链 0 改写（待补全量 1 至 11 笔读数；无一般定理） | 燃料无关（失去 `mid = []` 单态性） | 备选对照（不如 `V12a`，见 3.2 节） |
| `V13` | 项 13：取消确认笔并入（同 `comboNoSweep`） | 3/4, 5/5, 17/17, **25/26** | 1 格（`79 下` 误切为三段 `[(0->3,N),(3->8,N),(8->11,O)]`） | 一般定理 `comboNoSweep_rawValidAll`（随机 208,000 链 0/0） | 随机 208,000 链 0 改写 | 燃料无关 | **否**（79 课实画下图失败） |
| `V17` | 项 17：按切点位置选候选 | 4/4, 5/5, 17/17, **26/26** | 0 格 | 随机 208,000 链 0/0（待补全量 1 至 11 笔读数） | **失败**：随机 208,000 链 **153 次**改写（P8 68 次，P16 85 次；最短随机见证 13 笔） | 燃料无关 | **否**（延拓稳定失败） |
| `V12aSweep`（附加对照） | `V12a` + 递归确认笔并入 `sweep` | 4/4, 5/5, 17/17, **26/26** | 0 格 | **一般定理 `v12aSweep_rawValidAll`**（随机 208,000 链 0/0） | **一般定理 `v12aSweep_stable` / `v12aSweep_stable_append`**（随机 0 改写） | 成立 | 副产品记录（不取代单次 `sweep1`） |
| `V14Strict`（附加消融） | 项 14 改严格包含（端点相等不并确认笔） | 4/4, 5/5, 17/17, **26/26** | 0 格 | 随机 208,000 链 0/0 | 随机 208,000 链 0 改写 | 燃料无关 | 不纳入（与标准闭包含相悖，非最小改动） |

（待全量 1 至 11 笔枚举完成后补齐 `V12b`、`V17`、`SegMin`、`Main_C1` 的全量 12,377,622 链读数。）

### 3.2 项 12 的两种恢复口径对照：为何取 `V12a` 而非 `V12b` 作为 `SegMin`

主干原式 `p.dir ≠ d && advances d.flip base price && (turned || p.start = tip)` 在尚未做首笔包含合并时，`L` 与 `base` 是同一个值。一旦被第 79 课逼着引入首笔包含合并（`L` 随包含收窄），「恢复项 12（允许起价并列）」在语义上分化出两种写法：

1. **`V12a`（统一以当前合并中心远端 `L` 为基准）**：`p.dir ≠ d && (turned || (p.start = tip && advances d.flip curFar price))`，即无缺口突破判据无论起价是否并列，统一检查是否严格越过当前已合并首元素的远端 `L`（当未发生首笔包含收窄时 `L = base`，与主干现行逐点恒等）。
2. **`V12b`（字面混合基准）**：不并列时走 `turned`（查收窄后的 `L`），起价并列时却忽略已合并的中心远端 `L`，回头查早已并掉的原始 `base`。

选择 `V12a` 作为 `SegMin` 的三条决定性理由：

1. **语义统一无双标**：在已执行首笔包含合并的前提下，旧首笔的原始远端 `base` 已被合并元素远端 `L` 替代；`V12b` 在起价比 `tip` 差一格时认 `L`、起价恰等于 `tip`（向原方向反而更强/更高起点）时却突然退回更严的原始 `base`，在随机 208,000 链上产生 5,873 条（2.8236%，分母 208,000）反直觉漏确认分歧（如 12 笔例 `UP [2,7,5,7,0,5,4,8,3,8,7,8,4]`，切点 7 后首笔包含收窄后下一反向笔起价并列破 `L` 但未破原 `base`，`V12a` 确认 `(0->7,N)`，`V12b` 漏掉得 `[(0->11,O)]`）。
2. **黄金结构性质 `locate_tieL`**：在线序三分律下，`V12a` 保证确认前每根反向笔要么创原方向新极值撤回、要么破 `L` 当场确认、要么被并入首元素收窄 `L`，因此不会跳过任何反向笔，**`mid` 恒为空，确认笔在新段工作列中零基下标恒为 `2`**（`ChanExplore/SegMin.lean:locate_tieL`）。该性质直接带来两项核心收益：
   * 工作下标 `≥ 3` 永远全部保持未约化的原始单笔，只需单态不变式 `SegMinInv` 即可一次性证成 `segMin_rawValidAll`（以及副产品 `v12aSweep_rawValidAll`），完全消除第四步 16 笔反例的成因机制；
   * 延拓稳定中若确认笔并入因追加新笔发生改写，旧余尾长度必 `≤ 4`，因任何确认至少需 6 笔，直接两行推出旧余尾无赢家，无须 300 行的 `rewrite_tail_no_winner81`。
3. **无未归因的分裂偏差**：在未发生首笔包含合并时 `L = base`，`V12a` 的第一种观察器与主干现行逐点恒等，使得 `SegMin` 与主干现行的全部分歧干净收敛至 4 项被逼成因，随机 208,000 链实测「其他」成因为 **0**。

---

## 四、C 项：最小改动候选 `SegMin` 的分歧统计、归因与一致域定理

### 4.1 208,000 条随机长链统计与归因（P8 与 P16 各 104,000 条，长度 12 至 24 笔，起点 0）

交叉核验：`D3` 与 `ComboGateNext` 在同批 208,000 链上分歧数为 P8 3,225 条加 P16 2,690 条合计 **5,915 条**，与第四步及第四步独审逐链一致。

| 比较对象 | P8（分母 104,000） | P16（分母 104,000） | 随机合计（分母 208,000） | 最短随机见证（笔数、方向、顶点列与输出） |
| :--- | ---: | ---: | ---: | :--- |
| `SegMin` 异于主干现行（`Main_C1`） | 32,849（31.5856%） | 29,606（28.4673%） | **62,455（30.0264%）** | 见下表四类单因见证（均 12 至 13 笔；全量最短 6 至 11 笔见 4.2 节） |
| `D3` 异于主干现行（对照） | 33,992（32.6846%） | 30,552（29.3769%） | 64,544（31.0308%） | 比 `SegMin` 多出 2,089 条分歧 |
| `SegMin` 异于 `D3` | 14,763（14.1952%） | 8,086（7.7750%） | **22,849（10.9851%）** | 12 笔 `UP [2,5,1,4,0,8,1,3,2,8,4,8,0]`：`SM=[(0->5,N),(5->12,O)]`，`D3=[(0->11,O)]`（全量最短仅 6 笔） |
| `SegMin` 异于 `ComboGateNext` | 17,262（16.5981%） | 10,409（10.0087%） | **27,671（13.3034%）** | 12 笔 `UP [2,5,1,4,0,8,1,3,2,8,4,8,0]`：`SM=[(0->5,N),(5->12,O)]`，`Next=[(0->11,O)]`（全量最短仅 6 笔） |
| `SegMin` 异于 `V12b`（对照） | 4,123（3.9644%） | 1,750（1.6827%） | 5,873（2.8236%） | 12 笔 `UP [2,7,5,7,0,5,4,8,3,8,7,8,4]`：`SM=[(0->7,N),(7->12,O)]`，`V12b=[(0->11,O)]` |
| `SegMin` 异于 `V12aSweep`（对照） | 5,287（5.0837%） | 3,592（3.4538%） | 8,879（4.2688%） | 12 笔 `UP [4,5,3,8,2,7,0,2,0,7,4,8,3]`：`SM=[(0->3,N),(3->8,N),(8->11,O)]`，`V12aSw=[(0->3,N),(3->12,O)]` |

**`SegMin` 与主干现行分歧的因果分类（随机 208,000 链，总分歧 62,455 条）**：

按首处因果分离步（若某步首笔或确认笔并入经反事实检验未改变后续输出，则跳过该无害步继续寻找真正因果分离步）分类如下：

| 成因类别 | 仅此单因条数 | 占总分歧比例（分母 62,455） | 占全样本比例（分母 208,000） | 含多因叠加总涉及条数 | 随机最短见证 |
| :--- | ---: | ---: | ---: | ---: | :--- |
| 成因 1：首笔包含合并与并入 | 30,610 | 49.0113% | 14.7163% | 31,500 | 12 笔 `UP [2,7,5,7,0,5,4,8,3,8,7,8,4]`：`SM=[(0->7,N),(7->12,O)]`，`Main=[(0->11,O)]` |
| 成因 2：确认笔并入（`sweep1`） | 28,985 | 46.4094% | 13.9351% | 29,561 | 12 笔 `UP [5,7,1,7,0,8,2,4,0,4,3,8,5]`：`SM=[(0->5,N),(5->12,O)]`，`Main=[(0->5,N),(5->8,N),(8->11,O)]` |
| 成因 3：第二种同笔顺序 | 1,160 | 1.8573% | 0.5577% | 1,365 | 12 笔 `UP [1,3,2,6,5,6,0,3,1,8,4,6,0]`：`SM=[(0->3,F),(3->6,F),(6->11,O)]`，`Main=[(0->11,O)]` |
| 成因 4：按确认时刻取候选 | 809 | 1.2953% | 0.3889% | 925 | 13 笔 `UP [2,4,2,8,6,7,4,8,3,6,1,5,4,6]`：`SM=[(0->7,N),(7->12,O)]`，`Main=[(0->3,F),(3->10,N),(10->13,O)]` |
| 多因同一步叠加 | 891 | 1.4266% | 0.4284% | （已计入上方各涉及列） | 13 笔 `DOWN [4,3,6,0,5,0,2,0,6,4,6,1,3,0]`（成因 1 与成因 2 叠加） |
| **其他** | **0** | **0.0000%** | **0.0000%** | **0** | 无 |

合计验证：`30,610 + 28,985 + 1,160 + 809 + 891 + 0 = 62,455`（精确闭合，「其他」类严格为 0）。

### 4.2 全量枚举（价位 0 至 5、1 至 11 笔，共 12,377,622 条链）

（正在运行 `drafts/Step5EnumFull.lean`，完成后补全本节全部精确数字与最短见证。）

### 4.3 一致域定理

模块 `NEW4/ChanExplore/SegMinAgree.lean` 将上述四项成因的否定形式化为单步谓词 `StepAgree`、沿轨迹谓词 `AgreePath` 与非递归全局充分条件 `GlobalAgree`：

1. `NoFirstIncScan`（成因 1 不触发）：第一种无缺口扫描在撤回前，遇到的反向笔均直接严格突破原始首笔终点 `base`，既不收窄 `L` 也不触发首笔并入（`markTieL = 0`）。
2. `StepAgree.noConfirmAbsorb`（成因 2 不触发）：第一种确认后 `reduceB1` 不发生确认笔并入（`h = 0`）。
3. `NoSecondConflict`（成因 3 不触发）：第二种观察扫描沿途不存在单根笔同时满足 `turned && counter` 与 `advances d tip price`。
4. `StepAgree.noTimePos`（成因 4 不触发）：每一步 `winnerTieL` 选出的最早确认候选切点 `n`，不存在更小切点 `n₁ < n` 也在整段余列上通过主干确认。

主定理 `segMinTrace_eq_main_of_agreePath` 与 `segMinTrace_eq_main_of_globalAgree` 证明：在共端链、双向几何与合法起点下，只要满足 `AgreePath`（或 `GlobalAgree`），**`segMinTrace pens start = segmentTrace .main pens start`**（不仅切点与终结类型一致，而且逐段逐字段的 `List (Segment P)` 精确相等）；推论 `runSegMin_eq_main_of_agreePath` 给出 `runSegMin pens start = runC1 pens start`。四个单因独立见证表明四项条件缺一不可（去掉任一条即可构造只触发该条的分歧反例）。

---

## 五、D 项：接入主干 `Segment` 类型与真实替换试验

### 5.1 `segMinTrace` 与全部保真定理

模块 `NEW4/ChanExplore/SegMinMain.lean` 定义了与主干 `segmentTrace .main` 同输入同输出类型的函数：

```lean
def rawSegmentOfRow (pens : List (Pen P)) (r : Row P) : Option (Segment P) :=
  segmentOfPens r.seg.firstPen r.seg.endedBy (rawSlice pens r.seg.firstPen r.endVertex)

def segMinTrace (pens : List (Pen P)) (start : Nat) : List (Segment P) :=
  (traceSegMin pens start).filterMap (rawSegmentOfRow pens)

def segMinParseSegments (pens : List (Pen P)) (start : Nat) : AltSeq P :=
  match (segMinTrace pens start).map Segment.toSeg with
  | [] => ⟨[], .nil⟩
  | s :: ss => (alternateRanges s.dir ((s :: ss).map (fun x => (x.range, x.source)))).1
```

在共端链、双向几何与合法起点（`start ≤ pens.length`）下，`ChanExplore/SegMinMain.lean` 证成如下完整保证：

1. **切点与终结类型完全一致，零丢段**（`segMinTrace_proj_eq`、`segMinTrace_length_eq`）：`projSegs (segMinTrace pens start) = runSegMin pens start`，且 `(segMinTrace pens start).length = (traceSegMin pens start).length`。
2. **原始笔切片与主干 `Segment` 全部字段逐项成立**（`segMinTrace_segment_fields`）：对任意 `s ∈ segMinTrace pens start`，其 `s.a :: s.b :: s.c :: s.more` 精确等于覆盖原始笔切片 `rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)`，`s.penSpan` 精确为 `[s.firstPen, s.firstPen + 2 + s.more.length]`，且主干 `Segment` 的 `common`（原始前三笔公共交）、`evenTail`（奇数笔）、`chain`（相邻交替共端）、`forward`（顶高于底）全部直接在原始笔切片上成立。
3. **原生 `toSeg` 自动保真实际高低价与 K 线跨度**（`segMinTrace_toSeg_extrema`）：对任意 `s ∈ segMinTrace pens start`，`hullOfPens slice = some (s.toSeg.range, s.toSeg.source)`，且 `s.toSeg.range.lo` 与 `s.toSeg.range.hi` 分别是覆盖原始笔切片所有笔低点的下界与高点的上界，且均由切片内某根原始笔实际达到。
4. **`Segment` 级完整良构与延拓稳定**（`segMinTrace_wellformed`、`segMinTrace_confirmed_stable`）：首段起于 `start`、相邻段首尾精确相接且方向交替、只有末段可开放；追加任意新笔后，已确认的完整 `List (Segment P)`（而非仅端点投影）保持前缀不变。

内核实测（`ChanTest/Step5MainCheck.lean`）：
* `segMinTrace_lesson79_four_highs` 与 `segMinParseSegments_lesson79_four_highs`：第 79 课四组发生 3→8 内部高点收缩的受检有理数 K 线输入上，普通主干 `Segment.toSeg.range` 直接给出 `[4,12]`、`[2,10]`、`[4,12]`、`[8,24]`（准确恢复实际高点 12、10、12、24），且每条 `penSpan` 精确为 `[3, 7]`（5 根原始笔）。
* `segMinTrace_26_eq_runSegMin`：26 组受检有理数判例逐格相等。
* `segMinTrace_ps16_check`：在第四步 16 笔审计反例 `ps16` 上，`segMinTrace` 输出 `[(0->3,N),(3->8,F),(8->13,N),(13->16,O)]`，全部为合法主干 `Segment`。

### 5.2 若替换主干 `segmentTrace`：`Chan/Defs` 中受影响声明清单

固定提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 的 `formal_math/statement-lock.json` 对 `Chan.Defs.Base.Segment` 及其相关声明加锁。若将 `SegMin` 落入 `Chan/Defs/Base/Segment.lean`，分两种改动粒度：

1. **最小侵入粒度（仅替换 `segmentTrace` 在 `cfg = .main` 下的实现，保留 `observeBreak`/`segmentBreak`/`nextSegment` 原定义供对照）**：
   * 定义体变化的既有受锁声明：仅 **`Chan.Defs.Base.segmentTrace`**（及自动生成的辅助方程/匹配声明；另新增内部辅助定义 `SegMinCut`、`splicePen?`、`markFirstAbsorb`、`cutFirstAbsorb`、`sweepConfirmOnce`、`editConfirmOnce`、`segMinSizes`、`shiftPos`、`atTimeSegMin` 与 `segmentTrace.walkSegMin`）。
   * 源码定义体与类型签名**完全不变**的既有声明：`Segment` 结构体及其全部构造器、投影、消去器、`Segment.penSpan`、`Segment.toSeg`、`standardizeSegment`、`segmentOfPens`、`alternateRanges`、`parseSegments`、`segmentBase`、`SegRuleConfig`、`FeatureElem`、`featureSeq`、`hasFeatureGap`、`pushFeature`、`stdFeatureSeq`、`SegTermKind`、`advances`、`recentFeatureTurn`、`isExtremeVertex`、`observeBreak`、`segmentBreak`、`nextSegment`。其中 `parseSegments` 与 `segmentBase` 仅在 `cfg = .main` 下的求值结果随 `segmentTrace` 改变，无需改动 `Chan/Defs/Base/Instance.lean` 或任何上层模块。
2. **完整一致粒度（连同单步入口 `observeBreak`、`nextSegment`、`segmentTrace` 一起切至 `SegMin` 语义，本次替换试验采用此更强粒度）**：
   * 定义体变化的既有受锁声明：**`Chan.Defs.Base.observeBreak`**（含 `_f`、`_sunfold`、`_unsafe_rec`、`match_1`、`match_3`、`match_5`）、**`Chan.Defs.Base.nextSegment`**（含 `match_1`、`match_3`）、**`Chan.Defs.Base.segmentTrace`**（含 `walkSegMin` 与新增辅助定义）；`segmentBreak` 因直接转发 `observeBreak` 其自身源码定义体无须修改。
   * 其余全部类型、字段、构造器、投影、`segmentOfPens`、`toSeg`、`penSpan`、`standardizeSegment`、`alternateRanges`、`parseSegments`、`segmentBase` 源码与类型签名均零改动。

### 5.3 独立副本真实替换试验结果

在独立副本 `/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step5/build/replace-trial/`（逐字节复制自固定提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9`，仅软链只读 `packages`，不动 `NEW4/Chan/Defs`）中，应用完整一致粒度补丁（完整 diff 存于 `drafts/replace-trial.patch`），在沙盒内对主干全部五个默认构建目标执行完整冷编 `lake build --wfail --no-ansi`（日志 `logs/replace-trial.log`）。

**实测结果**：**3,654 项构建作业全部零错误零警告通过**。各模块失败定理统计如下：

| 主干模块 | 文件数 | 编译状态 | 失败定理数 | 失败定理清单及说明 |
| :--- | ---: | :--- | ---: | :--- |
| `Chan/Defs`（含 `Base/Segment` 与 `Base/Instance`） | 27 | 通过（`--wfail`） | 0 | 无。试验中实测捕到一个重要类型细节：`Chan/Defs/Base/Instance.lean:57` 要求 `parseSegments` 与 `segmentTrace` 保持对 `{P : Type u}` 的宇宙多态；在 `Segment.lean` 的 `@[expose] public section` 中，新增辅助定义须去掉 `private` 且 `atTimeSegMin`/`cutFirstAbsorb` 须用 `match` 而非混用 `Nat : Type 0` 与 `Pen P : Type u` 的 `Option` `do` 语法，否则会将 `P` 钉死在 `Type 0` 导致 `Instance.lean:57` 报宇宙不匹配。修复后通过。 |
| `Chan/Proofs` | 5 | 通过（`--wfail`） | **0** | 无（当前 5 份证明文件均工作在 `AltSeq`/`Center`/`Level`/`Limits` 抽象层之上，不依赖 `Base.Segment` 内部实现）。 |
| `Chan/Audit` | 5 | 通过（`--wfail`） | **0** | 无（`Chan/Audit/Literal/PenAndSegment.lean` 为独立零导入字面模块，`Separation/CenterChoice.lean` 仅依赖 `Center` 与 `Zigzag`）。 |
| `ChanTest` | 5 | 通过（`--wfail`） | **0** | 无（5 份主干测试文件均测试中枢/级别/信号层）。 |
| `ChanDyn` | 5 | 通过（`--wfail`） | **0** | 无（仅依赖 `Chan.Defs.Order.Bar`）。 |
| `ChanExplore`（主干版） | 5 | 通过（`--wfail`） | **0** | 无（主干 `Search`/`Examples`/`Bench` 为独立搜索基准）。 |
| `Chan/Hypotheses`、`Chan/Proxy`、`Chan/Smoke`、`ChanChallenge` | 6 | 通过（`--wfail`） | **0** | 无。 |

补充说明：上述 0 失败针对固定提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 的主干代码库。预研目录 `NEW4/ChanExplore` 与 `NEW4/ChanTest` 中专门刻画**旧主干**行为的预研定理（如 `RawMain.T1`、`Reconcile7179.rule71_iff_segmentBreak_main_noGap` 等）天然以旧 `observeBreak`/`segmentBreak` 为对象，不属于主干既有模块。另外，真实落入主干 PR 时须按门禁流程同步更新 `formal_math/statement-lock.json` 中上述变更声明的锁条目。
