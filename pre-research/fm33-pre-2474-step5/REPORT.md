# 票 #2474 第五步研究报告：面向主干落地的最小改动线段定义 `SegMin`

固定主干基线：`Newchanlun/NewChanlun` `main` 提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9`（27 份 `Chan/Defs` 文件零改动，`Defs.before.sha256` 与 `Defs.after.sha256` 逐字节一致）。工作目录：`/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step5/`。

## 一、结论汇总

以 D3 为底，按「只在被正文判例或结构性质逼着改的地方改，其余一律保持主干现行行为」原则逐项审查第三步独审 R8 清单的 20 项后，收敛得到唯一同时通过全部四项检验且具一般定理保障的最小改动候选 **`SegMin`**（即 `FM33.SegMin.traceSegMin` / `FM33.Step5.traceV12a`，接入主干 `Segment` 类型后为 `FM33.SegMin.Main.segMinTrace`）。

1. **相对主干现行的全部改动与理由**：D3 相对主干现行 `Chan.Defs.Base.Segment`（`.main`）共有 6 个独立算法开关差异。经逐项恢复检验，其中 4 项被正文判例直接逼迫（项 2 第一种破合并中心远端 `L`、项 4 第二种同笔先认分型再查新极值、项 10 首笔包含并入、项 13 确认笔单次包含并入），1 项被延拓稳定这一结构性质逼迫（项 17 按确认时刻优先选候选），**仅有 1 项没有被任何判例或结构性质逼迫：项 12（第一种突破笔起价与假设转折点 `tip` 并列时算不算确认）**。主干现行算确认，D3 严格分型不算；将项 12 恢复为主干行为（起价并列且止价严格破当前合并中心远端 `L` 即确认）即得 `SegMin`。
2. **意外结构收获**：恢复项 12 后，在共端链与双向几何前提下，第一种确认前不可能跳过任何突破 `L` 的反向笔，因此夹在最后一次首笔并入与确认笔之间的跳空段 `mid` 恒为空，确认笔在新段工作笔列中零基下标恒为 `2`，工作下标 `≥ 3` 永远全部保持未约化的原始单笔（`locate_tieL` 与单态不变式 `SegMinInv`）。这直接使 `SegMin` 的 `RawValidAll` 与延拓稳定证明大幅简化，且副产品定理显示连递归确认笔并入（`V12aSweep`）在恢复项 12 后也同时满足 `RawValidAll` 与延拓稳定（`SegMin` 仍坚守单次 `sweep1`，贴近 `079:64` 单次实例并最小化偏离主干）。
3. **四项检验结果**：
   * 26 组全表逐格内核求值：与 D3、组合候选 C7 逐格相同，按 R2 三类口径得分 **实画四图 4/4、正文讨论改图 5/5、派生 17 项 17/17、全表 26/26**（`ChanTest/Step5Table26.lean`）。
   * `RawValid` 与 `RawValidAll`：一般定理 `segMin_rawValidAll`、`segMin_rawValid` 证成；全量 1 至 11 笔 12,377,622 条链与随机长链 208,000 条链实测违反数均为 0/0。
   * 延拓稳定：一般定理 `segMin_stable`、`segMin_stable_append`、`segMin_stable_endpoints` 及主干 `Segment` 级 `segMinTrace_confirmed_stable` 证成；全量 12,377,622 条链与随机 208,000 条链实测改写数均为 0。
   * 确定性与良构：一般定理 `segMin_deterministic`、`segMin_wellformed`、`segMinTrace_wellformed` 证成。
4. **分歧核心读数**：
   * 全量枚举（价位 0 至 5、严格交替、起点 0、1 至 11 笔，共 **12,377,622** 条链）：`SegMin` 异于主干现行 **1,431,622** 条（**11.5662%**，分母 12,377,622），较 D3 异于主干现行的 1,954,818 条（15.7932%）减少 523,196 条（降幅 26.7644%，分母 1,954,818）；全部 1,431,622 条分歧精确归入首笔包含合并与并入 905,866 条（63.2755%）、确认笔并入 523,680 条（36.5795%）、第二种同笔顺序 2,076 条（0.1450%），按确认时刻 0 条、多因 0 条、**其他 0 条**。`SegMin` 异于 D3 为 **1,444,412** 条（11.6695%），异于 `ComboGateNext` 为 **1,458,296** 条（11.7817%），最短见证均为 6 笔 `UP [0,1,0,2,1,2,0]`。
   * 随机长链（P8 与 P16 各 104,000 条、12 至 24 笔、起点 0，共 **208,000** 条链）：`SegMin` 异于主干现行 **62,455** 条（**30.0264%**，分母 208,000），较 D3 的 64,544 条（31.0308%）减少 2,089 条；按首处因果分离步分类为仅首笔包含合并与并入 30,610 条（49.0113%）、仅确认笔并入 28,985 条（46.4094%）、仅第二种同笔顺序 1,160 条（1.8573%）、仅按确认时刻 809 条（1.2953%）、多因叠加 891 条（1.4266%）、**其他 0 条**。`SegMin` 异于 D3 为 **22,849** 条（10.9851%），异于 `ComboGateNext` 为 **27,671** 条（13.3034%）。
   * 一致域定理（`ChanExplore/SegMinAgree.lean`）：在不触发上述四项成因的 `AgreePath` 或全局 `GlobalAgree` 下，证成主干类型级逐段精确相等 `segMinTrace pens start = segmentTrace .main pens start`，并为四项成因各自给出经主干 K 线解析的最短独立单因见证（8 笔、9 笔、9 笔、13 笔）。
5. **接入主干与真实替换试验**：`segMinTrace` 直接以覆盖原始笔切片经主干 `segmentOfPens` 构造主干 `Segment P`，原生 `Segment.toSeg` 自动保真实际高低价（第 79 课四组 3→8 段实得 12、10、12、24）与原始跨度 `Span.join`。在独立副本 `build/replace-trial/` 中将主干 `observeBreak`、`nextSegment`、`segmentTrace` 全部替换为 `SegMin` 逻辑后，主干全部五个目标库（`Chan`、`ChanTest`、`ChanDyn`、`ChanChallenge`、`ChanExplore`，3,654 项作业）以 `--wfail` 零错零警告通过，主干既有定理失败数为 **0**。

---

## 二、A 项：D3 与主干现行 20 项逐项对照

下表严格对应第三步独审 `/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-audit3/AUDIT.md` R8 登记清单的 20 项，逐项对照固定主干 `Chan.Defs.Base.Segment`（`.main`）与 `D3`（`FM33.Combo.Variants.traceD3`）。差异归属分三类：被判例逼的、被结构性质逼的、没有被逼的（相同项标「相同」，输出表示与伴随机制同时注明对应主项）。

| 编号 | R8 登记项 | 主干现行（`.main`）行为 | D3（`traceD3`）行为 | 是否相同（定理或最短见证） | 差异归属 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 1 | 前后分侧，只在同性质元素内做包含 | `segmentBreak` 对 `before` 独立运行 `stdFeatureSeq d (featureSeq d before)` 取 `l`，转折后以 `[m]` 单独起栈，绝不跨分界合并 `l` 与 `m`。 | `breakPure81` 调用同一 `stdFeatureSeq d (featureSeq d before)` 取 `l`，转折后同样以 `[m]` 单独起栈，不跨界合并。 | 相同（`ChanTest/Step5CompareA.lean:item1_8_9_entry_gate_none`，入口分侧与特征栈逐字复用）。 | 相同（正文 `071:28, 40, 42` 直接约束）。 |
| 2 | 第一种用同侧标准分型；第 79 课 34、56 并作 36 后与 12、78 成底 | `observeBreak` 无缺口分支条件为 `p.dir ≠ d && advances d.flip base price && (turned \|\| p.start = tip)`，必须严格突破原始首笔终点 `base`（`FM33.T1` 闭式 `scanMain`）。 | `observeBreakFractal81` 无缺口分支判 `p.dir ≠ d && turned`，只要求与包含收窄后的中心远端 `L` 成严格右翼（`FM33.T2` 闭式 `scanFrac`），不强制破原始 `base`。 | 不同。受检 K 线见证：`q79_upper`（11 笔，`item2_witness_79_upper`），主干及只恢复此项的 `V2` 得 `[(0->11,O)]`，D3 得 `[(0->3,N),(3->8,N),(8->11,O)]`；全量最短 8 笔 `UP [0,1,0,2,0,2,1,2,0]`（`cause1_and_v12b_diff_8pen`）。 | **被判例逼的**（`079:60` 明示 34 与 56 并作 36 再成底分型；只恢复此项的 `V2` 在第 79 课五组全败，得分降至 21/26，且随机 208,000 链出现 6 次延拓改写）。 |
| 3 | 第二种用第二特征序列并处理包含；不以第三元素回补自动降为第一种 | `observeBreak` 以 `v := pushFeature d.flip e second` 建第二特征栈，`counter := secondTurn \|\| recentFeatureTurn d.flip v`，不因回补降级为 `.noGap`。 | `observeBreakFractal81` 使用完全相同的 `v` 更新与 `counter` 判定，同样不降级。 | 相同（两实现 `v` 与 `counter` 更新式逐字相同）。 | 相同（正文 `067:38, 46`、`078:52, 54`、`081:20, 24` 直接约束）。 |
| 4 | 第二种同笔先更新两列并确认，未确认才查创新极值；第一种仍先查作废 | `observeBreak` 顶部对两种情况一律先判 `if advances d tip price then none`，再更新 `u`/`v` 与检查分型。 | `observeBreakFractal81` 仅在 `kind = .noGap` 时顶部先查 `advances d tip price`；在 `kind = .secondFractal` 时先更新两栈并判 `turned && counter`，未确认才查 `advances d tip price`。 | 不同。受检 K 线见证：`q81_1g` 与 `q81_2g`（均为 9 笔，`item4_witness_81_g`），主干与只恢复此项的 `V4` 得 `[(0->9,O)]`，D3 得 `[(0->3,F),(3->6,N),(6->9,O)]`；全量最短 9 笔 `UP [0,1,0,3,2,3,0,2,1,4]`（`cause3_only_diff_9pen`）。 | **被判例逼的**（`081:20, 24` 明示「5 高于 7 都是 3 段，属第二种情况」；只恢复此项的 `V4` 得分降至 24/26，正文改图仅 3/5）。 |
| 5 | 按真实原覆盖价域供上层，切点不搬到内部极值 | 不做笔改写，每段 `Segment` 的 `a :: b :: c :: more` 即原始覆盖笔，原生 `Segment.toSeg` 精确给出原覆盖高低价与 `Span.join`，切点不搬移。 | `traceD3` 的内部 `Row.seg` 存约化工作笔块，其 `Row.seg.toSeg` 在第 79 课四组 3→8 段丢失内部高点（11/9/11/22 对实际 12/10/12/24）；需外挂包络或由原始切片重建 `Segment`。 | 输出表示不同（`item5_d3_row_vs_segMinTrace_high`：`q79_upper` 第二段 D3 `Row.seg.toSeg.range.hi = 11 ≠ 12`）。交付 D `segMinTrace` 以原始切片重建主干 `Segment` 后已完全恢复与主干一致。 | **被结构性质与正文（`078:58, 60`）逼的接口要求**（切点算法不变，交付 D 已消除此表示偏差）。 |
| 6 | 段至少三笔、奇数、交替共端、顶在底上；前三笔有公共交 | `segmentTrace` 每段均由原始笔切片直接经 `segmentOfPens` 构造，`segmentTrace_rawValidAll` 恒成立。 | `traceD3` 内部 `Row.seg` 经工作笔块构造，而 `d3_rawValidAll` 证明在共端链、双向几何与合法起点下，每条输出段的覆盖原始笔切片同样全部通过主干 `segmentOfPens`。 | 合法输入域上对原始笔切片的性质相同（`segmentTrace_rawValidAll` 对 `d3_rawValidAll`）；交付 D 直接以原始笔切片构造 `Segment` 后连存储载体也相同。 | 相同性质（正文 `065:48`、`077:62`、`078:20` 与主干 `Segment` 字段约束）。 |
| 7 | 已确认段追加不回写，给定起点和足够燃料结果确定；原顶点覆盖连续，只有末段可开放 | 确定性、连续覆盖与仅末段开放均成立；但**不满足延拓稳定**（随机 208,000 链出现 338 次延拓改写；12 笔受检 K 线见证 `item7_main_rewrite_12pen` `UP [0,7,6,8,2,4,3,8,4,8,3,8,0]` 在第 11 笔已确认 `(0->7,N)`，追加第 12 笔后回写为 `(0->3,N)`）。 | 确定性、连续覆盖与仅末段开放均成立，且一般定理 `d3_stable`、`d3_stable_append` 证成延拓稳定。 | 确定性与良构相同，延拓稳定不同（12 笔主干改写受检 K 线见证）。 | **被结构性质逼的**（差异由项 17 承担）。 |
| 8 | 分界前按原段固定方向归并并向前回溯 | `stdFeatureSeq d (featureSeq d before)` 用 `pushFeature d` 按原段方向 `d` 归并并向栈底回溯。 | `breakPure81` 直接调用同一 `stdFeatureSeq d (featureSeq d before)`。 | 相同（定义逐字复用主干 `stdFeatureSeq` 与 `pushFeature`）。 | 相同（无差异）。 |
| 9 | 缺口以左末标准元素对原始首笔立即判，闭区间仅相切算无缺口 | `segmentBreak` 对左末标准元素 `l` 与原始首笔 `m := elem f before.length` 立即调用 `hasFeatureGap l m`（严格分离才为缺口，相切为无缺口）。 | `breakPure81` 以完全相同的 `l`、`m` 调用同一 `hasFeatureGap l m`。 | 相同（定义逐字复用主干 `hasFeatureGap`）。 | 相同（无差异）。 |
| 10 | 首笔按旧段方向收窄，只换止端，不取外包络，不跨 P；隔过夹笔，保留首笔起分型，重接末笔止分型 | 确认后直接推进到 `rest.drop n`，不对新段首笔 `f` 做任何包含并入或改写。 | 第一种确认后，用 `cutAt` 将确认前被首笔包含收窄的反向笔并入首笔，以 `cut.head` 替代原 `f` 并跳过被并夹笔。 | 不同。受检 K 线见证：`q79_upper`、`q79_lower_mod`、`q79_upper_nt1`、`q79_upper_nt2`（`item10_witness_79_upper`：只取消此项的 `V10` 漏切第二界 8，得 `[(0->3,N),(3->10,O)]`）。 | **被判例逼的**（第 79 课上图 `079:60, 62` 要求 34 与 56 并作 36 承接第二段；`V10` 得分降至 22/26，实画四图仅 3/4，且随机 208,000 链出现 2 次延拓改写）。 |
| 11 | 首笔收缩只冻结至有效确认，随后递归使用新工作笔列；可用纯前向处方实现 | 无首笔收缩，始终在原始笔列后缀递归。 | 伴随项 10，确认时刻冻结并入处方 `cut`，并将其 `apply` 后的新工作笔列交给下一段递归（第三步证其与纯前向扫描在命中时等价）。 | 不同（伴随项 10 存在；无项 10 则退化为恒等）。 | **被判例与结构性质逼的**（项 10 的必要承接机制，且冻结至确认前是延拓稳定的结构要求）。 |
| 12 | 第一种严格分型排除突破笔起价等于 P；等于 P 不算突破 P，等于首笔终价也不算破终价 | `observeBreak` 无缺口条件含 `(turned \|\| p.start.pivot.extreme = tip)`：反向笔起价与转折点 `tip` 并列且止价严格破终价时**算确认**；止价等于 `tip` 不撤回，等于终价不算突破。 | `observeBreakFractal81` 仅判 `p.dir ≠ d && turned`：因 `strictDown`/`strictUp` 要求两端严格不等，反向笔起价等于 `tip` 时即使止价严格破合并中心远端 `L` 也**不算确认**。 | 不同。最短见证仅 **6 笔**（`item12_tie6_valid_and_diff`，受检有理数 K 线 `UP [0,1,0,2,1,2,0]`）：切点 3 价为 2，第 5 笔为 2→0，主干得 `[(0->3,N),(3->6,O)]`，D3 得 `[(0->5,O)]`。 | **没有被逼的**（26 组判例未约束此项；恢复为主干行为即得 `SegMin`，四项检验全部通过且均以一般定理证成，并带来 `mid = []` 结构简化）。 |
| 13 | 第一种确认后可以改写确认笔，为下一段服务；当前段的确认不倒算 | 不对确认笔做包含合并或改写。 | 第一种确认后通过 `reduceB1` 将确认笔向后做包含并入（为下一段服务，不倒算当前段）。 | 不同。受检 K 线见证：`q79_lower`（11 笔，`item13_witness_79_lower`），只取消此项的 `V13` 误切为三段 `[(0->3,N),(3->8,N),(8->11,O)]`，D3 正确得两段未完成 `[(0->3,N),(3->10,O)]`；全量最短 9 笔 `UP [0,1,0,2,1,2,0,1,0,2]`（`cause2_only_diff_9pen`）。 | **被判例逼的**（`079:64` 明示「9-10 是 78 的包含关系，线段二延伸到了 10，属未完成的图」；`V13` 实画四图降至 3/4，全表 25/26）。 |
| 14 | 确认笔只在自身包含后续同向笔时收缩，保留原起点取后一终点，隔过中间笔；相等端点用闭包含，D3 封顶为单次并入 | 无确认笔并入。 | `sweep1` 仅当确认笔闭包含紧邻下一同向笔且可 `splice?` 时合并一次（删去 2 笔，不递归、不反向包含）。 | 不同（伴随项 13 存在；单次封顶源自 `079:64` 单次实例及第四步 16 笔 `RawValid` 反例）。 | **被判例与结构性质逼的**（项 13 的最小具体实现；注：`SegMin` 下因 `mid = []` 递归 `V12aSweep` 也过全部检验，但仍取单次 `sweep1` 以贴近 `079:64` 与主干最小偏离）。 |
| 15 | 第二种的观察栈必须处理包含，但一旦 F 确认，给下一段的首笔和确认笔都不改写 | 第二种观察栈按 `pushFeature` 处理包含；确认后不对余列做改写。 | 第二种观察栈按同一 `pushFeature` 处理包含；`r = .secondFractal` 时 `cut = ⟨f, 0⟩` 且 `reduceB1` 恒等返回，不改写首笔和确认笔。 | 相同（`item15_second_no_rewrite`）。 | 相同（无差异）。 |
| 16 | 两个观察栈分开、按原段及反方向归并，turned/counter 一旦为真即锁存，第二种要求二者都见过 | `observeBreak` 分设 `sameSide` 与 `second` 栈，分别按 `d` 与 `d.flip` 归并，`turned`/`counter` 布尔锁存，第二种要求 `turned && counter`。 | `observeBreakFractal81` 在双栈结构、归并方向、布尔锁存与 `turned && counter` 合取上与主干逐字相同。 | 相同（项 2、4、12 的单步判定差异已单独登记，其余栈与锁存逻辑完全相同）。 | 相同（无差异）。 |
| 17 | 枚举每一合法奇数笔候选，不只取新极值；先选最早确认的前缀，同一前缀按较小切点；不让更早但仍未决的候选一律封住后来者 | `nextSegment .main` 同样枚举 `sizes` 全部合法奇数笔候选且 `pivot = .eachTurningPoint`（不只取极值），但按**切点位置由小到大**取全输入上第一个确认切点。 | `winner81` 按**确认时刻（最短前缀）由早到晚**遍历 `ps.inits.findSome?`，同一前缀内再按 `sizes` 取较小切点。 | 前半段（全枚举、不只取极值）相同；候选优先级（切点位置 vs 确认时刻）不同。只恢复此项为按位置选候选的 `V17` 在随机 208,000 链出现 **153 次**延拓改写（受检 K 线 13 笔见证 `item17_v17_rewrite_and_cause4_13pen` `UP [2,4,2,8,6,7,4,8,3,6,1,5,4,6]`）。 | **被结构性质逼的**（不改则无法满足已确认段延拓稳定；`V17` 26 格全过却在延拓稳定上失败）。 |
| 18 | 流首段从调用者给的 start 开始，判例均为 0；不从流中自动定反向最极端起点、也不发布多个竞争起点 | `segmentTrace .main pens start` 从调用者给定 `start` 取 `pens.drop start`，不自动搜起点。 | `traceD3 pens start` 同样从调用者给定 `start` 取 `pens.drop start`。 | 相同（`item18_start_ge_len_empty`，入口切片与起点语义一致）。 | 相同（无差异）。 |
| 19 | 无确认时给最长合法奇数笔开放尾段；不吞不足成段的一笔；不输出短于门槛的余列 | `nextSegment .main` 无确认候选时走 `sizes.reverse.findSome? (segmentOfPens i none ...)`，无合法段则输出 `[]`。 | `walkB` 在 `winner81 = none` 时走 `openRow`，调用同一 `sizes.reverse.findSome?`，无合法段则输出 `[]`。 | 相同（`item19_openRow_eq_main_fallback`）。 | 相同（无差异）。 |
| 20 | 输入已是给定规则解析的笔；独立存储原覆盖、约化骨架、实际区间与原始时间，再按原坐标续接 | 输入为已解析 `List (Pen P)`，无笔改写，直接按 `i + n` 推进并由 `Segment` 存原始笔切片。 | 输入同为已解析 `List (Pen P)`，内部用 `pos`/`shift` 把约化坐标回填为原始笔下标 `endVertex`，外部输出 `Row`。 | 输入前提相同；内部坐标映射与外部存储结构不同（属项 10、13 的实现机制）。交付 D `segMinTrace` 对外回归主干 `Segment`，调用者无须感知内部映射。 | **被项 10、13 与接口边界逼的内部实现机制**（经交付 D 对外回归主干 `Segment`）。 |

---

## 三、B 项：差异项逐项恢复与四项检验

对 A 项中全部 6 个独立算法开关差异，分别以 `D3` 为底构造仅将单项恢复为主干现行行为的独立变体（`ChanExplore/Step5Variants.lean`），并补充三项对照消融：`V12b`（起价并列时回查原始 `base`）、`V12aSweep`（`V12a` 配递归确认笔并入 `sweep`）、`V14Strict`（确认笔改为严格包含）。

### 3.1 各恢复变体四项检验总表

口径说明：
* 26 组得分按第三步独审 R2 口径拆为三类：实画四图（4 项：`79 上`、`79 下`、`81-1a`、`81-2a`）、正文明确讨论改图情形（5 项：`79 下改`、`81-1d`、`81-1g`、`81-2d`、`81-2g`）、其余派生 17 项（`79 上甲/乙`、81 末笔压力测试 12 项、`078:52`、`067:28 上/下`），全由 `ChanTest/Step5Table26.lean` 以 `decide +kernel` 在未缩放有理数 K 线输入上证成。
* 全量枚举范围：价位 0 至 5、上下两种首向、严格交替共端、起点 0、长度 1 至 11 笔，共 **12,377,622** 条链（1 至 10 笔 3,523,034 条，11 笔 8,854,588 条，日志 `logs/step5-enum-full.log`）；DFS 沿树向子节点传递父节点已确认行，逐层核查全部 `d-1 → d`（由列表前缀传递性等价覆盖全部更短前缀）。
* 随机长链范围：P8 与 P16 各 104,000 条、长度 12 至 24 笔、严格交替共端、起点 0，共 **208,000** 条链（与第四步同 PRNG 种子 `20261205` / `20269999`，日志 `logs/step5-random.log`），核查末次追加 `n-1 → n` 与全部 `RawValid` / `RawValidAll`。

| 变体 | 恢复的差异项 | 26 组内核得分（实画4 / 改图5 / 派生17 / 总26） | 与 D3 不同的格 | `RawValid` / `RawValidAll`（已确认坏 / 开放坏） | 延拓稳定（定理与实测改写数） | 确定性与良构 | 是否可恢复 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `D3`（底本） | 无（基准） | 4/4, 5/5, 17/17, **26/26** | 0 格 | 一般定理 `d3_rawValidAll` | 一般定理 `d3_stable`；全量与随机 0 改写 | 成立 | 基准 |
| `V2` | 项 2：第一种破原始 `base` | 2/4, 4/5, 15/17, **21/26** | 5 格（第 79 课 5 组全得 `[(0->11,O)]`） | 随机 208,000 链 0/0 | **失败**：随机 208,000 链 **6 次**改写（P8 2 次，P16 4 次） | 燃料无关 | **否**（判例与稳定双败） |
| `V4` | 项 4：第二种先查创新极值再认分型 | 4/4, 3/5, 17/17, **24/26** | 2 格（`81-1g`、`81-2g` 得 `[(0->9,O)]`） | 随机 208,000 链 0/0 | 随机 208,000 链 0 改写 | 燃料无关 | **否**（判例失败） |
| `V10` | 项 10：取消首笔并入 | 3/4, 4/5, 15/17, **22/26** | 4 格（`79 上`、`79 下改`、`79 上甲`、`79 上乙` 得 `[(0->3,N),(3->10,O)]`） | 随机 208,000 链 0/0 | **失败**：随机 208,000 链 **2 次**改写（P8 1 次，P16 1 次） | 燃料无关 | **否**（判例与稳定双败） |
| **`V12a`（`SegMin`）** | **项 12：允许起价并列，破当前合并中心远端 `L` 即确认** | **4/4, 5/5, 17/17, 26/26** | **0 格** | **一般定理 `segMin_rawValidAll` / `segMin_rawValid`**（全量 12,377,622 链 0/0；随机 208,000 链 0/0） | **一般定理 `segMin_stable` / `segMin_stable_append`**（全量 12,377,622 链 0 改写；随机 208,000 链 0 改写） | **一般定理 `segMin_deterministic` / `segMin_wellformed`** | **是（唯一入选 `SegMin`）** |
| `V12b` | 项 12 另一口径：起价并列回查原始 `base`，不并列看合并后 `L` | 4/4, 5/5, 17/17, **26/26** | 0 格 | 全量 12,377,622 链 0/0；随机 208,000 链 0/0（**无一般定理**） | 全量 12,377,622 链 0 改写；随机 208,000 链 0 改写（**无一般定理**） | 燃料无关（失去 `mid = []` 单态性） | 备选对照（不如 `V12a`，见 3.2 节） |
| `V13` | 项 13：取消确认笔并入（同 `comboNoSweep`） | 3/4, 5/5, 17/17, **25/26** | 1 格（`79 下` 误切为三段 `[(0->3,N),(3->8,N),(8->11,O)]`） | 一般定理 `comboNoSweep_rawValidAll`（随机 208,000 链 0/0） | 随机 208,000 链 0 改写 | 燃料无关 | **否**（79 课实画下图失败） |
| `V17` | 项 17：按切点位置选候选 | 4/4, 5/5, 17/17, **26/26** | 0 格 | 全量 12,377,622 链 0/0；随机 208,000 链 0/0 | **失败**：全量 1..11 为 0 改写，随机 208,000 链 **153 次**改写（P8 68 次，P16 85 次；最短受检 K 线见证 13 笔） | 燃料无关 | **否**（延拓稳定失败） |
| `V12aSweep`（附加对照） | `V12a` + 递归确认笔并入 `sweep` | 4/4, 5/5, 17/17, **26/26** | 0 格 | **一般定理 `v12aSweep_rawValidAll`**（随机 208,000 链 0/0） | **一般定理 `v12aSweep_stable` / `v12aSweep_stable_append`**（随机 208,000 链 0 改写） | 成立 | 副产品记录（不取代单次 `sweep1`） |
| `V14Strict`（附加消融） | 项 14 改严格包含（端点相等不并确认笔） | 4/4, 5/5, 17/17, **26/26** | 0 格 | 随机 208,000 链 0/0 | 随机 208,000 链 0 改写 | 燃料无关 | 不纳入（与标准闭包含相悖，非最小改动） |

注：主干现行 `Main_C1` 在同一全量 12,377,622 条链（1 至 11 笔）上延拓改写数为 0，在随机 208,000 条链（12 至 24 笔）上延拓改写数为 **338 次**（P8 154 次，P16 184 次，最短受检 K 线见证 12 笔 `item7_main_rewrite_12pen`），说明「按切点位置优先导致的已确认段回写」在主干与 `V17` 上均至少需要 12 至 13 笔才显现。

### 3.2 项 12 的两种恢复口径对照：为何取 `V12a` 而非 `V12b` 作为 `SegMin`

主干原式 `p.dir ≠ d && advances d.flip base price && (turned || p.start = tip)` 在未做首笔包含合并时，`L` 与 `base` 相同。一旦被第 79 课逼着引入首笔包含合并（中心远端 `L` 随包含收窄），「允许起价并列」自然分化出两种写法：

1. **`V12a`（统一以当前合并中心远端 `L` 为基准）**：`p.dir ≠ d && (turned || (p.start = tip && advances d.flip curFar price))`，无论起价是否并列，统一检查是否严格突破当前已合并首元素的远端 `L`（无首笔包含收窄时 `L = base`，与主干现行逐点恒等）。
2. **`V12b`（字面混合基准）**：不并列时走 `turned`（看合并收窄后的 `L`），起价并列时却抛开已合并的 `L` 回头查早已并掉的原始 `base`。

**数值对比须照实说明**：单看「与主干现行分歧条数」，`V12b` 的分歧条数略低于 `V12a`（全量 12,377,622 链中 `V12b ≠ Main` 为 1,097,066 条即 8.8633%，`V12a ≠ Main` 为 1,431,622 条即 11.5662%；随机 208,000 链中 `V12b ≠ Main` 为 59,470 条即 28.5913%，`V12a ≠ Main` 为 62,455 条即 30.0264%）。这部分差额的唯一来源是「首笔已包含收窄（`L` 严于 `base`）后，后续起价并列的反向笔破了 `L` 却未破原 `base`」的情形（最短 8 笔受检 K 线见证 `cause1_and_v12b_diff_8pen` `UP [0,1,0,2,0,2,1,2,0]`：`V12a` 确认 `(0->3,N)`，`Main` 与 `V12b` 均未确认得 `[(0->7,O)]`）。

尽管如此，仍明确取 **`V12a`** 作为 `SegMin`，决定性理由三条：

1. **避免分裂双标**：在已经接受第 79 课首笔包含合并的前提下，旧首笔的原始远端 `base` 已被合并中心远端 `L` 取代；`V12b` 在反向笔起价比 `tip` 差一格（更弱）时认 `L`，在起价恰等于 `tip`（更强）时却反而退回更严的原始 `base`，规则自身不单调且含分裂双标。
2. **黄金结构性质 `locate_tieL` 与全量一般定理保障**：在线序三分律下，`V12a` 保证确认前不会跳过任何破 `L` 的反向笔，**`mid` 恒为空，确认笔在新段工作列零基下标恒为 `2`**，下标 `≥ 3` 永远保持原始单笔。借此 `V12a` 已以一般定理完全证成 `RawValidAll`（`segMin_rawValidAll`）与延拓稳定（`segMin_stable`）；而 `V12b` 破坏了 `mid = []` 不变式，目前无一般 `RawValidAll` 或延拓稳定定理（仅有枚举零违反读数）。
3. **无额外分裂成因**：无首笔包含合并时 `L = base`，`V12a` 的第一种观察器与主干现行逐点恒等，因此 `V12a` 与主干的全部分歧干净归于 4 项被逼成因，全量 12,377,622 链与随机 208,000 链的「其他」类均为 **0**。

---

## 四、C 项：最小改动候选 `SegMin` 的分歧统计、归因与一致域定理

### 4.1 全量枚举统计与归因（价位 0 至 5、1 至 11 笔、双首向、起点 0，共 12,377,622 条链）

交叉核验：`total = 12,377,622`（1 至 10 笔 `3,523,034`，11 笔 `8,854,588`）；`D3` 与 `ComboGateNext` 在同域分歧数恰好为 **13,884 条**（上行 6,942 加下行 6,942），与第四步独审 R11 逐链完全一致。日志：`logs/step5-enum-full.log`。

| 比较对象 | 分歧条数（1 至 11 笔） | 占比（分母 12,377,622） | 1 至 10 笔分歧条数（分母 3,523,034） | 全量最短见证（均已由 `Step5CompareA.lean` 经 K 线解析内核固化） |
| :--- | ---: | ---: | ---: | :--- |
| **`SegMin` 异于主干现行（`Main_C1`）** | **1,431,622** | **11.5662%** | 272,270（7.7283%） | 8 笔 `UP [0,1,0,2,0,2,1,2,0]`：`SM=[(0->3,N),(3->8,O)]`，`Main=[(0->7,O)]` |
| `D3` 异于主干现行（对照） | 1,954,818 | 15.7932% | （全量共比 `SegMin` 多 523,196 条，降幅 26.7644%） | 6 笔 `UP [0,1,0,2,1,2,0]`：`D3=[(0->5,O)]`，`Main=[(0->3,N),(3->6,O)]` |
| `V12b` 异于主干现行（对照） | 1,097,066 | 8.8633% | （见 3.2 节双标说明） | 见 3.2 节 |
| **`SegMin` 异于 `D3`** | **1,444,412** | **11.6695%** | 346,082（9.8234%） | **6 笔** `UP [0,1,0,2,1,2,0]`：`SM=[(0->3,N),(3->6,O)]`，`D3=[(0->5,O)]` |
| **`SegMin` 异于 `ComboGateNext`** | **1,458,296** | **11.7817%** | 346,082（9.8234%，1 至 10 笔 `D3` 与 `Next` 划分零分歧） | **6 笔** `UP [0,1,0,2,1,2,0]`：`SM=[(0->3,N),(3->6,O)]`，`Next=[(0->5,O)]` |
| `SegMin` 异于 `V12b`（对照） | 348,748 | 2.8176% | （全量 1..11） | **8 笔** `UP [0,1,0,2,0,2,1,2,0]`：`SM=[(0->3,N),(3->8,O)]`，`V12b=[(0->7,O)]` |
| `SegMin` 异于 `V12aSweep`（对照） | 61,876 | 0.4999% | 0（0.0000%） | **11 笔** `UP [0,1,0,2,1,2,0,1,0,1,0,2]`：`SM=[(0->3,N),(3->8,N),(8->11,O)]`，`V12aSw=[(0->3,N),(3->10,O)]` |

**全量 1 至 11 笔 `SegMin` 异于主干现行的成因分布（总分歧 1,431,622 条，总链数 12,377,622 条）**：

| 成因类别 | 仅此单因条数 | 占总分歧比例（分母 1,431,622） | 占全量比例（分母 12,377,622） | 全量最短见证（均经 `Step5CompareA.lean` K 线内核复核） |
| :--- | ---: | ---: | ---: | :--- |
| 成因 1：首笔包含合并与并入 | 905,866 | 63.2755% | 7.3186% | **8 笔** `UP [0,1,0,2,0,2,1,2,0]`：`SM=[(0->3,N),(3->8,O)]`，`Main=[(0->7,O)]` |
| 成因 2：确认笔并入（`sweep1`） | 523,680 | 36.5795% | 4.2309% | **9 笔** `UP [0,1,0,2,1,2,0,1,0,2]`：`SM=[(0->3,N),(3->8,O)]`，`Main=[(0->3,N),(3->6,N),(6->9,O)]` |
| 成因 3：第二种同笔顺序 | 2,076 | 0.1450% | 0.0168% | **9 笔** `UP [0,1,0,3,2,3,0,2,1,4]`：`SM=[(0->3,F),(3->6,N),(6->9,O)]`，`Main=[(0->9,O)]` |
| 成因 4：按确认时刻取候选 | 0 | 0.0000% | 0.0000% | 11 笔及以下不出现；12 至 13 笔起出现（见 4.2 节） |
| 多因同一步叠加 | 0 | 0.0000% | 0.0000% | 11 笔及以下不出现（13 笔起出现，见 4.2 节） |
| **其他** | **0** | **0.0000%** | **0.0000%** | 无 |

合计验证：`905,866 + 523,680 + 2,076 + 0 + 0 + 0 = 1,431,622`（精确闭合，「其他」严格为 0）。

### 4.2 随机长链统计与归因（P8 与 P16 各 104,000 条、12 至 24 笔、起点 0，共 208,000 条链）

交叉核验：`D3` 与 `ComboGateNext` 在同批 208,000 链上分歧数为 P8 3,225 条加 P16 2,690 条合计 **5,915 条**，与第四步独审 R11 逐链一致。日志：`logs/step5-random.log`。

| 比较对象 | P8（分母 104,000） | P16（分母 104,000） | 随机合计（分母 208,000） | 随机最短见证 |
| :--- | ---: | ---: | ---: | :--- |
| **`SegMin` 异于主干现行（`Main_C1`）** | 32,849（31.5856%） | 29,606（28.4673%） | **62,455（30.0264%）** | 见下表（12 至 13 笔） |
| `D3` 异于主干现行（对照） | 33,992（32.6846%） | 30,552（29.3769%） | 64,544（31.0308%） | 比 `SegMin` 多 2,089 条（降幅 3.2366%，分母 64,544） |
| `V12b` 异于主干现行（对照） | 30,808（29.6231%） | 28,662（27.5596%） | 59,470（28.5913%） | 见 3.2 节说明 |
| **`SegMin` 异于 `D3`** | 14,763（14.1952%） | 8,086（7.7750%） | **22,849（10.9851%）** | 12 笔 `UP [2,5,1,4,0,8,1,3,2,8,4,8,0]`：`SM=[(0->5,N),(5->12,O)]`，`D3=[(0->11,O)]` |
| **`SegMin` 异于 `ComboGateNext`** | 17,262（16.5981%） | 10,409（10.0087%） | **27,671（13.3034%）** | 12 笔 `UP [2,5,1,4,0,8,1,3,2,8,4,8,0]`：`SM=[(0->5,N),(5->12,O)]`，`Next=[(0->11,O)]` |
| `SegMin` 异于 `V12b`（对照） | 4,123（3.9644%） | 1,750（1.6827%） | 5,873（2.8236%） | 12 笔 `UP [2,7,5,7,0,5,4,8,3,8,7,8,4]`：`SM=[(0->7,N),(7->12,O)]`，`V12b=[(0->11,O)]` |
| `SegMin` 异于 `V12aSweep`（对照） | 5,287（5.0837%） | 3,592（3.4538%） | 8,879（4.2688%） | 12 笔 `UP [4,5,3,8,2,7,0,2,0,7,4,8,3]`：`SM=[(0->3,N),(3->8,N),(8->11,O)]`，`V12aSw=[(0->3,N),(3->12,O)]` |

**随机 208,000 链 `SegMin` 异于主干现行的因果分布（总分歧 62,455 条，分母 208,000）**：

按首处因果分离步（若某步约化经反事实检验未改变后续输出，则跳过该无害步继续寻找真正因果分离步）分类如下：

| 成因类别 | 仅此单因条数 | 占总分歧比例（分母 62,455） | 占全样本比例（分母 208,000） | 含多因叠加总涉及条数 | 随机最短见证 |
| :--- | ---: | ---: | ---: | ---: | :--- |
| 成因 1：首笔包含合并与并入 | 30,610 | 49.0113% | 14.7163% | 31,500 | 12 笔 `UP [2,7,5,7,0,5,4,8,3,8,7,8,4]`：`SM=[(0->7,N),(7->12,O)]`，`Main=[(0->11,O)]` |
| 成因 2：确认笔并入（`sweep1`） | 28,985 | 46.4094% | 13.9351% | 29,561 | 12 笔 `UP [5,7,1,7,0,8,2,4,0,4,3,8,5]`：`SM=[(0->5,N),(5->12,O)]`，`Main=[(0->5,N),(5->8,N),(8->11,O)]` |
| 成因 3：第二种同笔顺序 | 1,160 | 1.8573% | 0.5577% | 1,365 | 12 笔 `UP [1,3,2,6,5,6,0,3,1,8,4,6,0]`：`SM=[(0->3,F),(3->6,F),(6->11,O)]`，`Main=[(0->11,O)]` |
| 成因 4：按确认时刻取候选 | 809 | 1.2953% | 0.3889% | 925 | 13 笔 `UP [2,4,2,8,6,7,4,8,3,6,1,5,4,6]`：`SM=[(0->7,N),(7->12,O)]`，`Main=[(0->3,F),(3->10,N),(10->13,O)]` |
| 多因同一步叠加 | 891 | 1.4266% | 0.4284% | （已计入上方涉及列） | 13 笔 `DOWN [4,3,6,0,5,0,2,0,6,4,6,1,3,0]`（成因 1 与成因 2 叠加） |
| **其他** | **0** | **0.0000%** | **0.0000%** | **0** | 无 |

合计验证：`30,610 + 28,985 + 1,160 + 809 + 891 + 0 = 62,455`（精确闭合，「其他」严格为 0）。

### 4.3 一致域定理与四成因独立性

模块 `NEW4/ChanExplore/SegMinAgree.lean` 将上述四项成因的否定形式化为单步谓词 `StepAgree`、沿轨迹谓词 `AgreePath` 与非递归全局充分条件 `GlobalAgree`：

1. `NoFirstIncScan`（成因 1 不触发）：第一种无缺口扫描在撤回前，遇到的反向笔均直接严格突破原始首笔终点 `base`，既不收窄 `L` 也不触发首笔并入（`markTieL = 0`）。
2. `StepAgree.noConfirmAbsorb`（成因 2 不触发）：第一种确认后 `reduceB1` 不发生确认笔并入（`h = 0`）。
3. `NoSecondConflict`（成因 3 不触发）：第二种观察扫描沿途不存在单根笔同时满足 `turned && counter` 与 `advances d tip price`。
4. `StepAgree.noTimePos`（成因 4 不触发）：每一步 `winnerTieL` 选出的最早确认候选切点 `n`，不存在更小切点 `n₁ < n` 也在整段余列上通过主干确认。

主定理 `segMinTrace_eq_main_of_agreePath` 与 `segMinTrace_eq_main_of_globalAgree` 证明：在共端链、双向几何与合法起点下，只要满足 `AgreePath`（或 `GlobalAgree`），**`segMinTrace pens start = segmentTrace .main pens start`**（逐段逐字段的 `List (Segment P)` 精确相等）；推论 `runSegMin_eq_main_of_agreePath` 给出 `runSegMin pens start = runC1 pens start`。

**贴近充要（四成因缺一不可）**：`ChanTest/Step5CompareA.lean` 为四项条件分别给出了仅触发该单因、其余三项均不触发的受检 K 线内核分歧见证：
* 仅成因 1：`cause1_and_v12b_diff_8pen`（8 笔 `UP [0,1,0,2,0,2,1,2,0]`）；
* 仅成因 2：`cause2_only_diff_9pen`（9 笔 `UP [0,1,0,2,1,2,0,1,0,2]`）；
* 仅成因 3：`cause3_only_diff_9pen`（9 笔 `UP [0,1,0,3,2,3,0,2,1,4]`）；
* 仅成因 4：`item17_v17_rewrite_and_cause4_13pen`（13 笔 `UP [2,4,2,8,6,7,4,8,3,6,1,5,4,6]`）。

（精确差距说明：在极少数情形中，某一步虽发生了 `cut.extra > 0` 或 `h > 0` 或非赢家候选的局部扫描差异，但未改变后续最终切点，故 `AgreePath` 是强充分条件而非字面充要；而在全量 12,377,622 链与随机 208,000 链的所有 1,494,077 条分歧中，未出现任何不在四成因内的「其他」分歧。）

---

## 五、D 项：接入主干 `Segment` 类型与真实替换试验

### 5.1 `segMinTrace` 与全部保真定理

模块 `NEW4/ChanExplore/SegMinMain.lean` 定义了与主干 `segmentTrace .main` 同输入同输出类型的函数 `segMinTrace` 与 M4 出口 `segMinParseSegments`：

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
3. **原生 `toSeg` 自动保真实际高低价与 K 线跨度**（`segMinTrace_toSeg_extrema`）：对任意 `s ∈ segMinTrace pens start`，`hullOfPens slice = some (s.toSeg.range, s.toSeg.source)`，`s.toSeg.range.lo` 与 `s.toSeg.range.hi` 分别是覆盖原始笔切片所有笔低点的下界与高点的上界，且均由切片内某根原始笔实际达到。
4. **`Segment` 级完整良构与延拓稳定**（`segMinTrace_wellformed`、`segMinTrace_confirmed_stable`）：首段起于 `start`、相邻段首尾精确相接且方向交替、只有末段可开放；追加任意新笔后，已确认的完整 `List (Segment P)` 列表保持前缀不变。

内核实测（`ChanTest/Step5MainCheck.lean`）：
* `segMinTrace_lesson79_four_highs` 与 `segMinParseSegments_lesson79_four_highs`：第 79 课四组发生 3→8 内部高点收缩的受检有理数 K 线输入上，普通主干 `Segment.toSeg.range` 直接给出 `[4,12]`、`[2,10]`、`[4,12]`、`[8,24]`（准确恢复实际高点 12、10、12、24），且每条 `penSpan` 精确为 `[3, 7]`（5 根原始笔）。
* `segMinTrace_26_eq_runSegMin`：26 组受检有理数判例逐格相等。
* `segMinTrace_ps16_check`：在第四步 16 笔审计反例 `ps16` 上，`segMinTrace` 输出 `[(0->3,N),(3->8,F),(8->13,N),(13->16,O)]`，全部为合法主干 `Segment`。

### 5.2 若替换主干 `segmentTrace`：`Chan/Defs` 中受影响声明清单

固定提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 的 `formal_math/statement-lock.json` 对 `Chan.Defs.Base.Segment` 及其相关声明加锁。将 `SegMin` 落入 `Chan/Defs/Base/Segment.lean` 时分两种改动粒度：

1. **最小侵入粒度（仅替换 `segmentTrace` 在 `cfg = .main` 下的实现，保留 `observeBreak`/`segmentBreak`/`nextSegment` 原定义供对照）**：
   * 定义体变化的既有受锁声明：仅 **`Chan.Defs.Base.segmentTrace`**（及自动生成的辅助方程与匹配声明；另新增辅助定义 `SegMinCut`、`splicePen?`、`markFirstAbsorb`、`cutFirstAbsorb`、`sweepConfirmOnce`、`editConfirmOnce`、`segMinSizes`、`shiftPos`、`atTimeSegMin` 与 `segmentTrace.walkSegMin`）。
   * 源码定义体与类型签名**完全不变**的既有声明：`Segment` 结构体及其全部构造器、投影、消去器、`Segment.penSpan`、`Segment.toSeg`、`standardizeSegment`、`segmentOfPens`、`alternateRanges`、`parseSegments`、`segmentBase`、`SegRuleConfig`、`FeatureElem`、`featureSeq`、`hasFeatureGap`、`pushFeature`、`stdFeatureSeq`、`SegTermKind`、`advances`、`recentFeatureTurn`、`isExtremeVertex`、`observeBreak`、`segmentBreak`、`nextSegment`。其中 `parseSegments` 与 `segmentBase` 仅在 `cfg = .main` 下的求值结果随 `segmentTrace` 改变，无需改动 `Chan/Defs/Base/Instance.lean` 或任何上层模块。
2. **完整一致粒度（连同单步入口 `observeBreak`、`nextSegment`、`segmentTrace` 一起切至 `SegMin` 语义，本次替换试验采用此更强粒度）**：
   * 定义体变化的既有受锁声明：**`Chan.Defs.Base.observeBreak`**（含 `_f`、`_sunfold`、`_unsafe_rec`、`match_1`、`match_3`、`match_5`）、**`Chan.Defs.Base.nextSegment`**（含 `match_1`、`match_3`）、**`Chan.Defs.Base.segmentTrace`**（含 `walkSegMin` 与新增辅助定义）；`segmentBreak` 因直接转发 `observeBreak` 其自身源码定义体无须修改。
   * 其余全部类型、字段、构造器、投影、`segmentOfPens`、`toSeg`、`penSpan`、`standardizeSegment`、`alternateRanges`、`parseSegments`、`segmentBase` 源码与类型签名均零改动。

### 5.3 独立副本真实替换试验结果

在独立副本 `/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step5/build/replace-trial/`（逐字节复制自固定提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9`，仅软链只读 `packages`，不动 `NEW4/Chan/Defs`）中，应用完整一致粒度补丁（完整 diff 存于 `drafts/replace-trial.patch`），在沙盒内对主干全部五个默认构建目标执行完整冷编 `lake build --wfail --no-ansi`（日志 `logs/replace-trial.log`）。

**实测结果**：**3,654 项构建作业全部零错误零警告通过**。各模块失败定理统计如下：

| 主干模块 | 文件数 | 编译状态 | 失败定理数 | 失败定理清单及说明 |
| :--- | ---: | :--- | ---: | :--- |
| `Chan/Defs`（含 `Base/Segment` 与 `Base/Instance`） | 27 | 通过（`--wfail`） | 0 | 无。试验中实测捕到一个重要类型细节：`Chan/Defs/Base/Instance.lean:57` 要求 `parseSegments` 与 `segmentTrace` 保持对 `{P : Type u}` 的宇宙多态；在 `Segment.lean` 的 `@[expose] public section` 中，新增辅助定义须公开且 `atTimeSegMin`/`cutFirstAbsorb` 须用 `match` 而非混用 `Nat : Type 0` 与 `Pen P : Type u` 的 `Option` `do` 语法，否则会将 `P` 钉死在 `Type 0` 导致 `Instance.lean:57` 报宇宙不匹配。修正后通过。 |
| `Chan/Proofs` | 5 | 通过（`--wfail`） | **0** | 无（5 份证明文件均工作在 `AltSeq`/`Center`/`Level`/`Limits` 抽象层之上，不依赖 `Base.Segment` 内部实现）。 |
| `Chan/Audit` | 5 | 通过（`--wfail`） | **0** | 无（`Chan/Audit/Literal/PenAndSegment.lean` 为独立零导入字面模块，`Separation/CenterChoice.lean` 仅依赖 `Center` 与 `Zigzag`）。 |
| `ChanTest` | 5 | 通过（`--wfail`） | **0** | 无（5 份主干测试文件均测试中枢、级别与信号层）。 |
| `ChanDyn` | 5 | 通过（`--wfail`） | **0** | 无（仅依赖 `Chan.Defs.Order.Bar`）。 |
| `ChanExplore`（主干版） | 5 | 通过（`--wfail`） | **0** | 无（主干 `Search`/`Examples`/`Bench` 为独立搜索基准）。 |
| `Chan/Hypotheses`、`Chan/Proxy`、`Chan/Smoke`、`ChanChallenge` | 6 | 通过（`--wfail`） | **0** | 无。 |

补充说明：上述 0 失败针对固定提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 的主干代码库。预研目录 `NEW4/ChanExplore` 与 `NEW4/ChanTest` 中专门刻画旧主干行为的预研定理（如 `RawMain.T1`、`Reconcile7179.rule71_iff_segmentBreak_main_noGap` 等）天然以旧 `observeBreak`/`segmentBreak` 为对象，不属于主干既有模块。真实落入主干 PR 时须按门禁流程同步更新 `formal_math/statement-lock.json` 中变更声明的锁条目。

---

## 六、新增定理完整陈述原文

以下按模块逐字照抄第五步全部新增源码手写公开定理（共 106 条，含从第四步独审纳入的 `ChanExplore/D3Stable.lean` 3 条）的 Lean 陈述原文；连同 Lean 编译器自动生成的 460 条公开辅助与方程定理（合计公开 566 条）及 426 条私有定理，全部 992 条定理声明均纳入 `AXIOMS.log` 全量公理核查（越界 0 条）。

### `ChanExplore/D3Stable.lean`（公开定理 3 条）

```lean
-- ChanExplore/D3Stable.lean:399
theorem walkD3_stable (pos : Nat → Nat) {xs ys : List (Pen P)} (f g : Nat)
    (hp : xs <+: ys) (hf : f ≤ g)
    (chY : ys.IsChain links) (hgY : ∀ d, geometry d ys) :
    confirmedRows (walkD3 pos xs f) <+: confirmedRows (walkD3 pos ys g)

-- ChanExplore/D3Stable.lean:437
theorem d3_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceD3 (pens.take k) start) <+: confirmedRows (traceD3 pens start)

-- ChanExplore/D3Stable.lean:445
theorem d3_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceD3 pens start) <+: confirmedRows (traceD3 (pens ++ extra) start)

```

### `ChanExplore/Step5Variants.lean`（公开定理 0 条）

（本模块仅含定义，无公开定理。）

### `ChanExplore/SegMin.lean`（公开定理 24 条）

```lean
-- ChanExplore/SegMin.lean:45
theorem traceSegMin_eq_v12a (pens : List (Pen P)) (start : Nat) :
    traceSegMin pens start = traceV12a pens start

-- ChanExplore/SegMin.lean:70
theorem tieIdx_spec (d : Dir) (tip L : P) (i : Nat) (xs : List (Pen P)) :
    (tieIdx d tip L i xs).map (fun _ => SegTermKind.noGap) = scanTieL d tip L xs

-- ChanExplore/SegMin.lean:78
theorem tieIdx_append (d : Dir) (tip L : P) (i k : Nat) (xs ys : List (Pen P))
    (h : tieIdx d tip L i xs = some k) :
    tieIdx d tip L i (xs ++ ys) = some k

-- ChanExplore/SegMin.lean:95
theorem tieIdx_lower (d : Dir) (tip L : P) (i k : Nat) (xs : List (Pen P))
    (h : tieIdx d tip L i xs = some k) : i ≤ k

-- ChanExplore/SegMin.lean:111
theorem tieIdx_last (d : Dir) (tip L : P) (i : Nat) (ys : List (Pen P)) (p : Pen P) (k : Nat)
    (hnone : tieIdx d tip L i ys = none)
    (hsome : tieIdx d tip L i (ys ++ [p]) = some k) :
    k = i + ys.length

-- ChanExplore/SegMin.lean:208
theorem observeTieL_noGap_eq_scanTieL (d : Dir) (f : Pen P) (xs : List (Pen P)) (i j : Nat)
    (hc : (f :: xs).IsChain links) (hg : geometry d (f :: xs)) (hr : f.dir ≠ d) :
    observeTieL d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      scanTieL d f.start.pivot.extreme f.stop.pivot.extreme xs

-- ChanExplore/SegMin.lean:223
theorem observeTieL_kind (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (ft st : Bool) (xs : List (Pen P)) (r : SegTermKind)
    (h : observeTieL d kind tip base i u v ft st xs = some r) : r = kind

-- ChanExplore/SegMin.lean:262
theorem markTieL_take_eq (d : Dir) (L : P) (i last k : Nat) (xs : List (Pen P)) :
    markTieL d L i last ((xs.take k).take k) = markTieL d L i last (xs.take k)

-- ChanExplore/SegMin.lean:266
theorem cutAtTieL_take_eq (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : Cut P)
    (h : cutAtTieL d f (xs.take k) k = some c) :
    cutAtTieL d f xs k = some c

-- ChanExplore/SegMin.lean:303
theorem cutAtTieL_bounds (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : Cut P)
    (h : cutAtTieL d f xs k = some c) :
    c.extra ≤ k ∧ c.extra ≤ xs.length ∧ c.head.start = f.start ∧ c.head.dir = f.dir

-- ChanExplore/SegMin.lean:388
theorem locate_tieL (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat)
    (hch : (f :: xs).IsChain links) (hf : f.dir ≠ d)
    (ht : tieIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k) :
    ∃ (preL : List (Pen P)) (b' s' t' : Pen P) (tail : List (Pen P)) (c : Cut P),
      f :: xs = preL ++ b' :: s' :: t' :: tail ∧
      k = preL.length + 2 ∧
      preL.length % 2 = 0 ∧
      cutAtTieL d f xs k = some c ∧
      c.extra = preL.length ∧
      c.head.start = f.start ∧
      c.head.stop.pivot = b'.stop.pivot ∧
      c.apply xs = c.head :: s' :: t' :: tail ∧
      b'.dir ≠ d ∧ s'.dir = d ∧ t'.dir ≠ d ∧
      advances d.flip b'.stop.pivot.extreme t'.stop.pivot.extreme = true ∧
      advances d f.start.pivot.extreme s'.stop.pivot.extreme = false ∧
      advances d f.start.pivot.extreme t'.stop.pivot.extreme = false

-- ChanExplore/SegMin.lean:455
theorem cutAtTieL_apply_good (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) (c : Cut P)
    (hch : (f :: xs).IsChain links) (hg : ∀ d', geometry d' (f :: xs)) (hf : f.dir ≠ d)
    (ht : tieIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs = some k)
    (hc : cutAtTieL d f xs k = some c) :
    (c.apply xs).IsChain links ∧ (∀ d', geometry d' (c.apply xs))

-- ChanExplore/SegMin.lean:564
theorem winnerTieL_none_of_short (i carry : Nat) (ps : List (Pen P))
    (hlen : ps.length ≤ 5) :
    winnerTieL i carry ps = none

-- ChanExplore/SegMin.lean:1038
theorem walkSegMin_fuel_indep (pos : Nat → Nat) (ps : List (Pen P)) (f1 f2 : Nat)
    (h1 : ps.length ≤ f1) (h2 : ps.length ≤ f2) :
    walkSegMin pos ps f1 = walkSegMin pos ps f2

-- ChanExplore/SegMin.lean:1072
theorem segMin_deterministic (pens : List (Pen P)) (start fuel : Nat)
    (hf : (pens.drop start).length ≤ fuel) :
    walkSegMin (start + ·) (pens.drop start) fuel = traceSegMin pens start

-- ChanExplore/SegMin.lean:1265
theorem segMin_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    let rs

-- ChanExplore/SegMin.lean:1768
theorem segMin_rawValidAll (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValidAll pens (runSegMin pens start)

-- ChanExplore/SegMin.lean:1782
theorem segMin_rawValid (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValid pens (runSegMin pens start)

-- ChanExplore/SegMin.lean:1788
theorem v12aSweep_rawValidAll (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValidAll pens (runV12aSweep pens start)

-- ChanExplore/SegMin.lean:1958
theorem segMin_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) :
    confirmedRows (traceSegMin (pens.take k) start) <+: confirmedRows (traceSegMin pens start)

-- ChanExplore/SegMin.lean:1974
theorem segMin_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d', geometry d' (pens ++ extra)) :
    confirmedRows (traceSegMin pens start) <+: confirmedRows (traceSegMin (pens ++ extra) start)

-- ChanExplore/SegMin.lean:1981
theorem segMin_stable_endpoints (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d', geometry d' (pens ++ extra)) :
    projRows (confirmedRows (traceSegMin pens start)) <+:
      projRows (confirmedRows (traceSegMin (pens ++ extra) start))

-- ChanExplore/SegMin.lean:1988
theorem v12aSweep_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) :
    confirmedRows (traceV12aSweep (pens.take k) start) <+: confirmedRows (traceV12aSweep pens start)

-- ChanExplore/SegMin.lean:2003
theorem v12aSweep_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d', geometry d' (pens ++ extra)) :
    confirmedRows (traceV12aSweep pens start) <+: confirmedRows (traceV12aSweep (pens ++ extra) start)

```

### `ChanExplore/SegMinMain.lean`（公开定理 7 条）

```lean
-- ChanExplore/SegMinMain.lean:57
theorem rawSegmentOfRow_of_valid (pens : List (Pen P)) (r : Row P)
    (hv : RawSegValid pens (rowProj r)) :
    ∃ s : Segment P,
      rawSegmentOfRow pens r = some s ∧
      s.firstPen = r.seg.firstPen ∧
      s.firstPen + 3 + s.more.length = r.endVertex ∧
      s.endedBy = r.seg.endedBy ∧
      s.a :: s.b :: s.c :: s.more = rawSlice pens r.seg.firstPen r.endVertex ∧
      s.penSpan.first = r.seg.firstPen ∧
      s.penSpan.last + 1 = r.endVertex

-- ChanExplore/SegMinMain.lean:105
theorem segMinTrace_proj_eq (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    projSegs (segMinTrace pens start) = runSegMin pens start

-- ChanExplore/SegMinMain.lean:112
theorem segMinTrace_length_eq (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    (segMinTrace pens start).length = (traceSegMin pens start).length

-- ChanExplore/SegMinMain.lean:122
theorem segMinTrace_segment_fields (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    ∀ s ∈ segMinTrace pens start,
      let slice

-- ChanExplore/SegMinMain.lean:153
theorem segMinTrace_toSeg_extrema (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    ∀ s ∈ segMinTrace pens start,
      let slice

-- ChanExplore/SegMinMain.lean:172
theorem segMinTrace_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length) :
    let ss

-- ChanExplore/SegMinMain.lean:334
theorem segMinTrace_confirmed_stable (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d', geometry d' (pens ++ extra))
    (hs : start ≤ pens.length) :
    ((segMinTrace pens start).filter fun s => s.endedBy.isSome) <+:
      ((segMinTrace (pens ++ extra) start).filter fun s => s.endedBy.isSome)

```

### `ChanExplore/SegMinAgree.lean`（公开定理 10 条）

```lean
-- ChanExplore/SegMinAgree.lean:45
theorem noFirstIncScan_prefix (d : Dir) (tip base : P) (xs ys : List (Pen P))
    (h : NoFirstIncScan d tip base (xs ++ ys)) :
    NoFirstIncScan d tip base xs

-- ChanExplore/SegMinAgree.lean:60
theorem scanTieL_eq_scanMain_of_noFirstInc (d : Dir) (tip base : P) (xs : List (Pen P))
    (h : NoFirstIncScan d tip base xs) :
    scanTieL d tip base xs = scanMain d tip base xs

-- ChanExplore/SegMinAgree.lean:115
theorem noSecondConflict_prefix (d : Dir) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (ft st : Bool) (xs ys : List (Pen P))
    (h : NoSecondConflict d tip base i u v ft st (xs ++ ys)) :
    NoSecondConflict d tip base i u v ft st xs

-- ChanExplore/SegMinAgree.lean:146
theorem observeTieL_second_eq_observeBreak (d : Dir) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (ft st : Bool) (xs : List (Pen P))
    (h : NoSecondConflict d tip base i u v ft st xs) :
    observeTieL d .secondFractal tip base i u v ft st xs =
      observeBreak d .secondFractal tip base i u v ft st xs

-- ChanExplore/SegMinAgree.lean:198
theorem candNoBreakDiff_prefix (d : Dir) (before after1 after2 : List (Pen P))
    (h : CandNoBreakDiff d before (after1 ++ after2)) :
    CandNoBreakDiff d before after1

-- ChanExplore/SegMinAgree.lean:228
theorem breakTieL_eq_segmentBreak_main (d : Dir) (before after : List (Pen P))
    (hch : after.IsChain links) (hg : geometry d after)
    (hnd : CandNoBreakDiff d before after) :
    breakTieL d before after = segmentBreak .main d before after

-- ChanExplore/SegMinAgree.lean:770
theorem agreePath_of_global (pens : List (Pen P)) (h : GlobalAgree pens) :
    ∀ j fuel, j ≤ pens.length → AgreePath (pens.drop j) fuel

-- ChanExplore/SegMinAgree.lean:894
theorem segMinTrace_eq_main_of_agreePath (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hap : AgreePath (pens.drop start) (pens.drop start).length) :
    segMinTrace pens start = segmentTrace .main pens start

-- ChanExplore/SegMinAgree.lean:902
theorem segMinTrace_eq_main_of_globalAgree (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hga : GlobalAgree pens) :
    segMinTrace pens start = segmentTrace .main pens start

-- ChanExplore/SegMinAgree.lean:909
theorem runSegMin_eq_main_of_agreePath (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hap : AgreePath (pens.drop start) (pens.drop start).length) :
    runSegMin pens start = runC1 pens start

```

### `ChanTest/Step5Table26.lean`（公开定理 42 条）

```lean
-- ChanTest/Step5Table26.lean:25
theorem d3_26_eq_c7 :
    runD3 q79_upper 0 = runC7 q79_upper 0 ∧
    runD3 q79_lower 0 = runC7 q79_lower 0 ∧
    runD3 q79_lower_mod 0 = runC7 q79_lower_mod 0 ∧
    runD3 q79_upper_nt1 0 = runC7 q79_upper_nt1 0 ∧
    runD3 q79_upper_nt2 0 = runC7 q79_upper_nt2 0 ∧
    runD3 q81_1a 0 = runC7 q81_1a 0 ∧ runD3 q81_1b 0 = runC7 q81_1b 0 ∧ runD3 q81_1c 0 = runC7 q81_1c 0 ∧
    runD3 q81_1d 0 = runC7 q81_1d 0 ∧ runD3 q81_1e 0 = runC7 q81_1e 0 ∧ runD3 q81_1f 0 = runC7 q81_1f 0 ∧
    runD3 q81_1g 0 = runC7 q81_1g 0 ∧ runD3 q81_1h 0 = runC7 q81_1h 0 ∧ runD3 q81_1i 0 = runC7 q81_1i 0 ∧
    runD3 q81_2a 0 = runC7 q81_2a 0 ∧ runD3 q81_2b 0 = runC7 q81_2b 0 ∧ runD3 q81_2c 0 = runC7 q81_2c 0 ∧
    runD3 q81_2d 0 = runC7 q81_2d 0 ∧ runD3 q81_2e 0 = runC7 q81_2e 0 ∧ runD3 q81_2f 0 = runC7 q81_2f 0 ∧
    runD3 q81_2g 0 = runC7 q81_2g 0 ∧ runD3 q81_2h 0 = runC7 q81_2h 0 ∧ runD3 q81_2i 0 = runC7 q81_2i 0 ∧
    runD3 q78_52 0 = runC7 q78_52 0 ∧ runD3 q67_28_up 0 = runC7 q67_28_up 0 ∧
    runD3 q67_28_down 0 = runC7 q67_28_down 0

-- ChanTest/Step5Table26.lean:41
theorem segMin_79_upper     : runSegMin q79_upper     0 = runD3 q79_upper     0

-- ChanTest/Step5Table26.lean:42
theorem segMin_79_lower     : runSegMin q79_lower     0 = runD3 q79_lower     0

-- ChanTest/Step5Table26.lean:43
theorem segMin_79_lower_mod : runSegMin q79_lower_mod 0 = runD3 q79_lower_mod 0

-- ChanTest/Step5Table26.lean:44
theorem segMin_79_upper_nt1 : runSegMin q79_upper_nt1 0 = runD3 q79_upper_nt1 0

-- ChanTest/Step5Table26.lean:45
theorem segMin_79_upper_nt2 : runSegMin q79_upper_nt2 0 = runD3 q79_upper_nt2 0

-- ChanTest/Step5Table26.lean:46
theorem segMin_81_1a : runSegMin q81_1a 0 = runD3 q81_1a 0

-- ChanTest/Step5Table26.lean:47
theorem segMin_81_1b : runSegMin q81_1b 0 = runD3 q81_1b 0

-- ChanTest/Step5Table26.lean:48
theorem segMin_81_1c : runSegMin q81_1c 0 = runD3 q81_1c 0

-- ChanTest/Step5Table26.lean:49
theorem segMin_81_1d : runSegMin q81_1d 0 = runD3 q81_1d 0

-- ChanTest/Step5Table26.lean:50
theorem segMin_81_1e : runSegMin q81_1e 0 = runD3 q81_1e 0

-- ChanTest/Step5Table26.lean:51
theorem segMin_81_1f : runSegMin q81_1f 0 = runD3 q81_1f 0

-- ChanTest/Step5Table26.lean:52
theorem segMin_81_1g : runSegMin q81_1g 0 = runD3 q81_1g 0

-- ChanTest/Step5Table26.lean:53
theorem segMin_81_1h : runSegMin q81_1h 0 = runD3 q81_1h 0

-- ChanTest/Step5Table26.lean:54
theorem segMin_81_1i : runSegMin q81_1i 0 = runD3 q81_1i 0

-- ChanTest/Step5Table26.lean:55
theorem segMin_81_2a : runSegMin q81_2a 0 = runD3 q81_2a 0

-- ChanTest/Step5Table26.lean:56
theorem segMin_81_2b : runSegMin q81_2b 0 = runD3 q81_2b 0

-- ChanTest/Step5Table26.lean:57
theorem segMin_81_2c : runSegMin q81_2c 0 = runD3 q81_2c 0

-- ChanTest/Step5Table26.lean:58
theorem segMin_81_2d : runSegMin q81_2d 0 = runD3 q81_2d 0

-- ChanTest/Step5Table26.lean:59
theorem segMin_81_2e : runSegMin q81_2e 0 = runD3 q81_2e 0

-- ChanTest/Step5Table26.lean:60
theorem segMin_81_2f : runSegMin q81_2f 0 = runD3 q81_2f 0

-- ChanTest/Step5Table26.lean:61
theorem segMin_81_2g : runSegMin q81_2g 0 = runD3 q81_2g 0

-- ChanTest/Step5Table26.lean:62
theorem segMin_81_2h : runSegMin q81_2h 0 = runD3 q81_2h 0

-- ChanTest/Step5Table26.lean:63
theorem segMin_81_2i : runSegMin q81_2i 0 = runD3 q81_2i 0

-- ChanTest/Step5Table26.lean:64
theorem segMin_78_52      : runSegMin q78_52      0 = runD3 q78_52      0

-- ChanTest/Step5Table26.lean:65
theorem segMin_67_28_up   : runSegMin q67_28_up   0 = runD3 q67_28_up   0

-- ChanTest/Step5Table26.lean:66
theorem segMin_67_28_down : runSegMin q67_28_down 0 = runD3 q67_28_down 0

-- ChanTest/Step5Table26.lean:68
theorem score_r2_segMin :
    scoreR2_drawn4 (runSegMin · 0) = 4 ∧
    scoreR2_textMod5 (runSegMin · 0) = 5 ∧
    scoreR2_rest17 (runSegMin · 0) = 17 ∧
    scoreAll26GradeAB (runSegMin · 0) = 26

-- ChanTest/Step5Table26.lean:75
theorem v12b_26_eq_d3 :
    runV12b q79_upper 0 = runD3 q79_upper 0 ∧
    runV12b q79_lower 0 = runD3 q79_lower 0 ∧
    runV12b q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV12b q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV12b q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV12b q81_1a 0 = runD3 q81_1a 0 ∧ runV12b q81_1b 0 = runD3 q81_1b 0 ∧ runV12b q81_1c 0 = runD3 q81_1c 0 ∧
    runV12b q81_1d 0 = runD3 q81_1d 0 ∧ runV12b q81_1e 0 = runD3 q81_1e 0 ∧ runV12b q81_1f 0 = runD3 q81_1f 0 ∧
    runV12b q81_1g 0 = runD3 q81_1g 0 ∧ runV12b q81_1h 0 = runD3 q81_1h 0 ∧ runV12b q81_1i 0 = runD3 q81_1i 0 ∧
    runV12b q81_2a 0 = runD3 q81_2a 0 ∧ runV12b q81_2b 0 = runD3 q81_2b 0 ∧ runV12b q81_2c 0 = runD3 q81_2c 0 ∧
    runV12b q81_2d 0 = runD3 q81_2d 0 ∧ runV12b q81_2e 0 = runD3 q81_2e 0 ∧ runV12b q81_2f 0 = runD3 q81_2f 0 ∧
    runV12b q81_2g 0 = runD3 q81_2g 0 ∧ runV12b q81_2h 0 = runD3 q81_2h 0 ∧ runV12b q81_2i 0 = runD3 q81_2i 0 ∧
    runV12b q78_52 0 = runD3 q78_52 0 ∧ runV12b q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV12b q67_28_down 0 = runD3 q67_28_down 0

-- ChanTest/Step5Table26.lean:90
theorem score_r2_v12b :
    scoreR2_drawn4 (runV12b · 0) = 4 ∧
    scoreR2_textMod5 (runV12b · 0) = 5 ∧
    scoreR2_rest17 (runV12b · 0) = 17 ∧
    scoreAll26GradeAB (runV12b · 0) = 26

-- ChanTest/Step5Table26.lean:97
theorem v17_26_eq_d3 :
    runV17 q79_upper 0 = runD3 q79_upper 0 ∧
    runV17 q79_lower 0 = runD3 q79_lower 0 ∧
    runV17 q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV17 q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV17 q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV17 q81_1a 0 = runD3 q81_1a 0 ∧ runV17 q81_1b 0 = runD3 q81_1b 0 ∧ runV17 q81_1c 0 = runD3 q81_1c 0 ∧
    runV17 q81_1d 0 = runD3 q81_1d 0 ∧ runV17 q81_1e 0 = runD3 q81_1e 0 ∧ runV17 q81_1f 0 = runD3 q81_1f 0 ∧
    runV17 q81_1g 0 = runD3 q81_1g 0 ∧ runV17 q81_1h 0 = runD3 q81_1h 0 ∧ runV17 q81_1i 0 = runD3 q81_1i 0 ∧
    runV17 q81_2a 0 = runD3 q81_2a 0 ∧ runV17 q81_2b 0 = runD3 q81_2b 0 ∧ runV17 q81_2c 0 = runD3 q81_2c 0 ∧
    runV17 q81_2d 0 = runD3 q81_2d 0 ∧ runV17 q81_2e 0 = runD3 q81_2e 0 ∧ runV17 q81_2f 0 = runD3 q81_2f 0 ∧
    runV17 q81_2g 0 = runD3 q81_2g 0 ∧ runV17 q81_2h 0 = runD3 q81_2h 0 ∧ runV17 q81_2i 0 = runD3 q81_2i 0 ∧
    runV17 q78_52 0 = runD3 q78_52 0 ∧ runV17 q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV17 q67_28_down 0 = runD3 q67_28_down 0

-- ChanTest/Step5Table26.lean:112
theorem score_r2_v17 :
    scoreR2_drawn4 (runV17 · 0) = 4 ∧
    scoreR2_textMod5 (runV17 · 0) = 5 ∧
    scoreR2_rest17 (runV17 · 0) = 17 ∧
    scoreAll26GradeAB (runV17 · 0) = 26

-- ChanTest/Step5Table26.lean:119
theorem v2_diffs_and_eq :
    runV2 q79_upper 0 = [(0, 11, none)] ∧
    runV2 q79_lower 0 = [(0, 11, none)] ∧
    runV2 q79_lower_mod 0 = [(0, 11, none)] ∧
    runV2 q79_upper_nt1 0 = [(0, 11, none)] ∧
    runV2 q79_upper_nt2 0 = [(0, 11, none)] ∧
    runV2 q81_1a 0 = runD3 q81_1a 0 ∧ runV2 q81_1b 0 = runD3 q81_1b 0 ∧ runV2 q81_1c 0 = runD3 q81_1c 0 ∧
    runV2 q81_1d 0 = runD3 q81_1d 0 ∧ runV2 q81_1e 0 = runD3 q81_1e 0 ∧ runV2 q81_1f 0 = runD3 q81_1f 0 ∧
    runV2 q81_1g 0 = runD3 q81_1g 0 ∧ runV2 q81_1h 0 = runD3 q81_1h 0 ∧ runV2 q81_1i 0 = runD3 q81_1i 0 ∧
    runV2 q81_2a 0 = runD3 q81_2a 0 ∧ runV2 q81_2b 0 = runD3 q81_2b 0 ∧ runV2 q81_2c 0 = runD3 q81_2c 0 ∧
    runV2 q81_2d 0 = runD3 q81_2d 0 ∧ runV2 q81_2e 0 = runD3 q81_2e 0 ∧ runV2 q81_2f 0 = runD3 q81_2f 0 ∧
    runV2 q81_2g 0 = runD3 q81_2g 0 ∧ runV2 q81_2h 0 = runD3 q81_2h 0 ∧ runV2 q81_2i 0 = runD3 q81_2i 0 ∧
    runV2 q78_52 0 = runD3 q78_52 0 ∧ runV2 q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV2 q67_28_down 0 = runD3 q67_28_down 0

-- ChanTest/Step5Table26.lean:134
theorem score_r2_v2 :
    scoreR2_drawn4 (runV2 · 0) = 2 ∧
    scoreR2_textMod5 (runV2 · 0) = 4 ∧
    scoreR2_rest17 (runV2 · 0) = 15 ∧
    scoreAll26GradeAB (runV2 · 0) = 21

-- ChanTest/Step5Table26.lean:141
theorem v4_diffs_and_eq :
    runV4 q81_1g 0 = [(0, 9, none)] ∧
    runV4 q81_2g 0 = [(0, 9, none)] ∧
    runV4 q79_upper 0 = runD3 q79_upper 0 ∧
    runV4 q79_lower 0 = runD3 q79_lower 0 ∧
    runV4 q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV4 q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV4 q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV4 q81_1a 0 = runD3 q81_1a 0 ∧ runV4 q81_1b 0 = runD3 q81_1b 0 ∧ runV4 q81_1c 0 = runD3 q81_1c 0 ∧
    runV4 q81_1d 0 = runD3 q81_1d 0 ∧ runV4 q81_1e 0 = runD3 q81_1e 0 ∧ runV4 q81_1f 0 = runD3 q81_1f 0 ∧
    runV4 q81_1h 0 = runD3 q81_1h 0 ∧ runV4 q81_1i 0 = runD3 q81_1i 0 ∧
    runV4 q81_2a 0 = runD3 q81_2a 0 ∧ runV4 q81_2b 0 = runD3 q81_2b 0 ∧ runV4 q81_2c 0 = runD3 q81_2c 0 ∧
    runV4 q81_2d 0 = runD3 q81_2d 0 ∧ runV4 q81_2e 0 = runD3 q81_2e 0 ∧ runV4 q81_2f 0 = runD3 q81_2f 0 ∧
    runV4 q81_2h 0 = runD3 q81_2h 0 ∧ runV4 q81_2i 0 = runD3 q81_2i 0 ∧
    runV4 q78_52 0 = runD3 q78_52 0 ∧ runV4 q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV4 q67_28_down 0 = runD3 q67_28_down 0

-- ChanTest/Step5Table26.lean:158
theorem score_r2_v4 :
    scoreR2_drawn4 (runV4 · 0) = 4 ∧
    scoreR2_textMod5 (runV4 · 0) = 3 ∧
    scoreR2_rest17 (runV4 · 0) = 17 ∧
    scoreAll26GradeAB (runV4 · 0) = 24

-- ChanTest/Step5Table26.lean:165
theorem v10_diffs_and_eq :
    runV10 q79_upper 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runV10 q79_lower_mod 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runV10 q79_upper_nt1 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runV10 q79_upper_nt2 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runV10 q79_lower 0 = runD3 q79_lower 0 ∧
    runV10 q81_1a 0 = runD3 q81_1a 0 ∧ runV10 q81_1b 0 = runD3 q81_1b 0 ∧ runV10 q81_1c 0 = runD3 q81_1c 0 ∧
    runV10 q81_1d 0 = runD3 q81_1d 0 ∧ runV10 q81_1e 0 = runD3 q81_1e 0 ∧ runV10 q81_1f 0 = runD3 q81_1f 0 ∧
    runV10 q81_1g 0 = runD3 q81_1g 0 ∧ runV10 q81_1h 0 = runD3 q81_1h 0 ∧ runV10 q81_1i 0 = runD3 q81_1i 0 ∧
    runV10 q81_2a 0 = runD3 q81_2a 0 ∧ runV10 q81_2b 0 = runD3 q81_2b 0 ∧ runV10 q81_2c 0 = runD3 q81_2c 0 ∧
    runV10 q81_2d 0 = runD3 q81_2d 0 ∧ runV10 q81_2e 0 = runD3 q81_2e 0 ∧ runV10 q81_2f 0 = runD3 q81_2f 0 ∧
    runV10 q81_2g 0 = runD3 q81_2g 0 ∧ runV10 q81_2h 0 = runD3 q81_2h 0 ∧ runV10 q81_2i 0 = runD3 q81_2i 0 ∧
    runV10 q78_52 0 = runD3 q78_52 0 ∧ runV10 q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV10 q67_28_down 0 = runD3 q67_28_down 0

-- ChanTest/Step5Table26.lean:180
theorem score_r2_v10 :
    scoreR2_drawn4 (runV10 · 0) = 3 ∧
    scoreR2_textMod5 (runV10 · 0) = 4 ∧
    scoreR2_rest17 (runV10 · 0) = 15 ∧
    scoreAll26GradeAB (runV10 · 0) = 22

-- ChanTest/Step5Table26.lean:187
theorem v13_diffs_and_eq :
    runV13 q79_lower 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runV13 q79_upper 0 = runD3 q79_upper 0 ∧
    runV13 q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV13 q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV13 q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV13 q81_1a 0 = runD3 q81_1a 0 ∧ runV13 q81_1b 0 = runD3 q81_1b 0 ∧ runV13 q81_1c 0 = runD3 q81_1c 0 ∧
    runV13 q81_1d 0 = runD3 q81_1d 0 ∧ runV13 q81_1e 0 = runD3 q81_1e 0 ∧ runV13 q81_1f 0 = runD3 q81_1f 0 ∧
    runV13 q81_1g 0 = runD3 q81_1g 0 ∧ runV13 q81_1h 0 = runD3 q81_1h 0 ∧ runV13 q81_1i 0 = runD3 q81_1i 0 ∧
    runV13 q81_2a 0 = runD3 q81_2a 0 ∧ runV13 q81_2b 0 = runD3 q81_2b 0 ∧ runV13 q81_2c 0 = runD3 q81_2c 0 ∧
    runV13 q81_2d 0 = runD3 q81_2d 0 ∧ runV13 q81_2e 0 = runD3 q81_2e 0 ∧ runV13 q81_2f 0 = runD3 q81_2f 0 ∧
    runV13 q81_2g 0 = runD3 q81_2g 0 ∧ runV13 q81_2h 0 = runD3 q81_2h 0 ∧ runV13 q81_2i 0 = runD3 q81_2i 0 ∧
    runV13 q78_52 0 = runD3 q78_52 0 ∧ runV13 q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV13 q67_28_down 0 = runD3 q67_28_down 0

-- ChanTest/Step5Table26.lean:202
theorem score_r2_v13 :
    scoreR2_drawn4 (runV13 · 0) = 3 ∧
    scoreR2_textMod5 (runV13 · 0) = 5 ∧
    scoreR2_rest17 (runV13 · 0) = 17 ∧
    scoreAll26GradeAB (runV13 · 0) = 25

-- ChanTest/Step5Table26.lean:209
theorem v12aSweep_26_eq_d3 :
    runV12aSweep q79_upper 0 = runD3 q79_upper 0 ∧
    runV12aSweep q79_lower 0 = runD3 q79_lower 0 ∧
    runV12aSweep q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV12aSweep q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV12aSweep q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV12aSweep q81_1a 0 = runD3 q81_1a 0 ∧ runV12aSweep q81_1b 0 = runD3 q81_1b 0 ∧ runV12aSweep q81_1c 0 = runD3 q81_1c 0 ∧
    runV12aSweep q81_1d 0 = runD3 q81_1d 0 ∧ runV12aSweep q81_1e 0 = runD3 q81_1e 0 ∧ runV12aSweep q81_1f 0 = runD3 q81_1f 0 ∧
    runV12aSweep q81_1g 0 = runD3 q81_1g 0 ∧ runV12aSweep q81_1h 0 = runD3 q81_1h 0 ∧ runV12aSweep q81_1i 0 = runD3 q81_1i 0 ∧
    runV12aSweep q81_2a 0 = runD3 q81_2a 0 ∧ runV12aSweep q81_2b 0 = runD3 q81_2b 0 ∧ runV12aSweep q81_2c 0 = runD3 q81_2c 0 ∧
    runV12aSweep q81_2d 0 = runD3 q81_2d 0 ∧ runV12aSweep q81_2e 0 = runD3 q81_2e 0 ∧ runV12aSweep q81_2f 0 = runD3 q81_2f 0 ∧
    runV12aSweep q81_2g 0 = runD3 q81_2g 0 ∧ runV12aSweep q81_2h 0 = runD3 q81_2h 0 ∧ runV12aSweep q81_2i 0 = runD3 q81_2i 0 ∧
    runV12aSweep q78_52 0 = runD3 q78_52 0 ∧ runV12aSweep q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV12aSweep q67_28_down 0 = runD3 q67_28_down 0

-- ChanTest/Step5Table26.lean:224
theorem v14Strict_26_eq_d3 :
    runV14Strict q79_upper 0 = runD3 q79_upper 0 ∧
    runV14Strict q79_lower 0 = runD3 q79_lower 0 ∧
    runV14Strict q79_lower_mod 0 = runD3 q79_lower_mod 0 ∧
    runV14Strict q79_upper_nt1 0 = runD3 q79_upper_nt1 0 ∧
    runV14Strict q79_upper_nt2 0 = runD3 q79_upper_nt2 0 ∧
    runV14Strict q81_1a 0 = runD3 q81_1a 0 ∧ runV14Strict q81_1b 0 = runD3 q81_1b 0 ∧ runV14Strict q81_1c 0 = runD3 q81_1c 0 ∧
    runV14Strict q81_1d 0 = runD3 q81_1d 0 ∧ runV14Strict q81_1e 0 = runD3 q81_1e 0 ∧ runV14Strict q81_1f 0 = runD3 q81_1f 0 ∧
    runV14Strict q81_1g 0 = runD3 q81_1g 0 ∧ runV14Strict q81_1h 0 = runD3 q81_1h 0 ∧ runV14Strict q81_1i 0 = runD3 q81_1i 0 ∧
    runV14Strict q81_2a 0 = runD3 q81_2a 0 ∧ runV14Strict q81_2b 0 = runD3 q81_2b 0 ∧ runV14Strict q81_2c 0 = runD3 q81_2c 0 ∧
    runV14Strict q81_2d 0 = runD3 q81_2d 0 ∧ runV14Strict q81_2e 0 = runD3 q81_2e 0 ∧ runV14Strict q81_2f 0 = runD3 q81_2f 0 ∧
    runV14Strict q81_2g 0 = runD3 q81_2g 0 ∧ runV14Strict q81_2h 0 = runD3 q81_2h 0 ∧ runV14Strict q81_2i 0 = runD3 q81_2i 0 ∧
    runV14Strict q78_52 0 = runD3 q78_52 0 ∧ runV14Strict q67_28_up 0 = runD3 q67_28_up 0 ∧
    runV14Strict q67_28_down 0 = runD3 q67_28_down 0

```

### `ChanTest/Step5MainCheck.lean`（公开定理 4 条）

```lean
-- ChanTest/Step5MainCheck.lean:39
theorem segMinTrace_lesson79_four_highs :
    ((segMinTrace q79_upper 0)[1]?.map segCheckOf = some ⟨3, 2, 3, 7, some .noGap, 4, 12⟩) ∧
    ((segMinTrace q79_lower_mod 0)[1]?.map segCheckOf = some ⟨3, 2, 3, 7, some .noGap, 2, 10⟩) ∧
    ((segMinTrace q79_upper_nt1 0)[1]?.map segCheckOf = some ⟨3, 2, 3, 7, some .noGap, 4, 12⟩) ∧
    ((segMinTrace q79_upper_nt2 0)[1]?.map segCheckOf = some ⟨3, 2, 3, 7, some .noGap, 8, 24⟩)

-- ChanTest/Step5MainCheck.lean:47
theorem segMinParseSegments_lesson79_four_highs :
    ((segMinParseSegments q79_upper 0).items[1]?.map (fun s => (s.dir, s.range.lo, s.range.hi)) = some (.up, 4, 12)) ∧
    ((segMinParseSegments q79_lower_mod 0).items[1]?.map (fun s => (s.dir, s.range.lo, s.range.hi)) = some (.up, 2, 10)) ∧
    ((segMinParseSegments q79_upper_nt1 0).items[1]?.map (fun s => (s.dir, s.range.lo, s.range.hi)) = some (.up, 4, 12)) ∧
    ((segMinParseSegments q79_upper_nt2 0).items[1]?.map (fun s => (s.dir, s.range.lo, s.range.hi)) = some (.up, 8, 24))

-- ChanTest/Step5MainCheck.lean:55
theorem segMinTrace_26_eq_runSegMin :
    projSegs (segMinTrace q79_upper 0) = runSegMin q79_upper 0 ∧
    projSegs (segMinTrace q79_lower 0) = runSegMin q79_lower 0 ∧
    projSegs (segMinTrace q79_lower_mod 0) = runSegMin q79_lower_mod 0 ∧
    projSegs (segMinTrace q79_upper_nt1 0) = runSegMin q79_upper_nt1 0 ∧
    projSegs (segMinTrace q79_upper_nt2 0) = runSegMin q79_upper_nt2 0 ∧
    projSegs (segMinTrace q81_1a 0) = runSegMin q81_1a 0 ∧
    projSegs (segMinTrace q81_1b 0) = runSegMin q81_1b 0 ∧
    projSegs (segMinTrace q81_1c 0) = runSegMin q81_1c 0 ∧
    projSegs (segMinTrace q81_1d 0) = runSegMin q81_1d 0 ∧
    projSegs (segMinTrace q81_1e 0) = runSegMin q81_1e 0 ∧
    projSegs (segMinTrace q81_1f 0) = runSegMin q81_1f 0 ∧
    projSegs (segMinTrace q81_1g 0) = runSegMin q81_1g 0 ∧
    projSegs (segMinTrace q81_1h 0) = runSegMin q81_1h 0 ∧
    projSegs (segMinTrace q81_1i 0) = runSegMin q81_1i 0 ∧
    projSegs (segMinTrace q81_2a 0) = runSegMin q81_2a 0 ∧
    projSegs (segMinTrace q81_2b 0) = runSegMin q81_2b 0 ∧
    projSegs (segMinTrace q81_2c 0) = runSegMin q81_2c 0 ∧
    projSegs (segMinTrace q81_2d 0) = runSegMin q81_2d 0 ∧
    projSegs (segMinTrace q81_2e 0) = runSegMin q81_2e 0 ∧
    projSegs (segMinTrace q81_2f 0) = runSegMin q81_2f 0 ∧
    projSegs (segMinTrace q81_2g 0) = runSegMin q81_2g 0 ∧
    projSegs (segMinTrace q81_2h 0) = runSegMin q81_2h 0 ∧
    projSegs (segMinTrace q81_2i 0) = runSegMin q81_2i 0 ∧
    projSegs (segMinTrace q78_52 0) = runSegMin q78_52 0 ∧
    projSegs (segMinTrace q67_28_up 0) = runSegMin q67_28_up 0 ∧
    projSegs (segMinTrace q67_28_down 0) = runSegMin q67_28_down 0

-- ChanTest/Step5MainCheck.lean:85
theorem segMinTrace_ps16_check :
    projSegs (segMinTrace ps16 0) = runSegMin ps16 0 ∧
    runSegMin ps16 0 = [(0, 3, some .noGap), (3, 8, some .secondFractal), (8, 13, some .noGap), (13, 16, none)]

```

### `ChanTest/Step5CompareA.lean`（公开定理 16 条）

```lean
-- ChanTest/Step5CompareA.lean:35
theorem item1_8_9_entry_gate_none (d : Dir) (before after : List (Pen P)) :
    ((stdFeatureSeq d (featureSeq d before)).getLast? = none →
      breakPure81 d before after = none ∧ breakTieL d before after = none ∧
      segmentBreak .main d before after = none) ∧
    (after.length < 3 →
      breakPure81 d before after = none ∧ breakTieL d before after = none ∧
      segmentBreak .main d before after = none)

-- ChanTest/Step5CompareA.lean:58
theorem item15_second_no_rewrite (f : Pen P) (k : Nat) (xs : List (Pen P)) :
    reduceB1 ⟨f, 0⟩ (some .secondFractal) k xs = (f :: xs, 0)

-- ChanTest/Step5CompareA.lean:64
theorem item18_start_ge_len_empty (pens : List (Pen P)) (start : Nat) (h : pens.length ≤ start) :
    segmentTrace .main pens start = [] ∧ traceD3 pens start = [] ∧ traceSegMin pens start = []

-- ChanTest/Step5CompareA.lean:74
theorem item19_openRow_eq_main_fallback (ps : List (Pen P)) :
    (openRow 0 0 ps).map (fun r => r.seg) =
      (sizes ps.length).reverse.findSome? (fun n => segmentOfPens 0 none (ps.take n))

-- ChanTest/Step5CompareA.lean:97
theorem item12_tie6_valid_and_diff :
    pTie6.length = 6 ∧
    penSummaryRat pTie6 = expectedSummaryRat .up (toRatList vTie6) ∧
    pTie6.IsChain links ∧
    runC1 pTie6 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runSegMin pTie6 0 = [(0, 3, some .noGap), (3, 6, none)] ∧
    runD3 pTie6 0 = [(0, 5, none)] ∧
    runGateNext pTie6 0 = [(0, 5, none)]

-- ChanTest/Step5CompareA.lean:109
theorem item2_witness_79_upper :
    runC1 q79_upper 0 = [(0, 11, none)] ∧
    runV2 q79_upper 0 = [(0, 11, none)] ∧
    runD3 q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runSegMin q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]

-- ChanTest/Step5CompareA.lean:117
theorem item4_witness_81_g :
    runC1 q81_1g 0 = [(0, 9, none)] ∧
    runV4 q81_1g 0 = [(0, 9, none)] ∧
    runD3 q81_1g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    runSegMin q81_1g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    runC1 q81_2g 0 = [(0, 9, none)] ∧
    runV4 q81_2g 0 = [(0, 9, none)] ∧
    runD3 q81_2g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    runSegMin q81_2g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)]

-- ChanTest/Step5CompareA.lean:130
theorem item5_d3_row_vs_segMinTrace_high :
    ((traceD3 q79_upper 0)[1]?.map (fun r => r.seg.toSeg.range.hi) = some 11) ∧
    ((segMinTrace q79_upper 0)[1]?.map (fun s => s.toSeg.range.hi) = some 12)

-- ChanTest/Step5CompareA.lean:136
theorem item10_witness_79_upper :
    runV10 q79_upper 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runD3 q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runSegMin q79_upper 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)]

-- ChanTest/Step5CompareA.lean:143
theorem item13_witness_79_lower :
    runV13 q79_lower 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runD3 q79_lower 0 = [(0, 3, some .noGap), (3, 10, none)] ∧
    runSegMin q79_lower 0 = [(0, 3, some .noGap), (3, 10, none)]

-- ChanTest/Step5CompareA.lean:154
theorem item7_main_rewrite_12pen :
    pMainRw12.length = 12 ∧
    penSummaryRat pMainRw12 = expectedSummaryRat .up (toRatList vMainRw12) ∧
    pMainRw12.IsChain links ∧
    runC1 (pMainRw12.take 11) 0 = [(0, 7, some .noGap), (7, 10, none)] ∧
    runC1 pMainRw12 0 = [(0, 3, some .noGap), (3, 12, none)]

-- ChanTest/Step5CompareA.lean:170
theorem item17_v17_rewrite_and_cause4_13pen :
    pV17Rw13.length = 13 ∧
    penSummaryRat pV17Rw13 = expectedSummaryRat .up (toRatList vV17Rw13) ∧
    pV17Rw13.IsChain links ∧
    runV17 (pV17Rw13.take 12) 0 = [(0, 7, some .noGap), (7, 12, none)] ∧
    runV17 pV17Rw13 0 = [(0, 3, some .secondFractal), (3, 10, some .noGap), (10, 13, none)] ∧
    runSegMin pV17Rw13 0 = [(0, 7, some .noGap), (7, 12, none)] ∧
    runC1 pV17Rw13 0 = [(0, 3, some .secondFractal), (3, 10, some .noGap), (10, 13, none)]

-- ChanTest/Step5CompareA.lean:189
theorem cause1_and_v12b_diff_8pen :
    pCause1_8.length = 8 ∧
    penSummaryRat pCause1_8 = expectedSummaryRat .up (toRatList vCause1_8) ∧
    pCause1_8.IsChain links ∧
    runSegMin pCause1_8 0 = [(0, 3, some .noGap), (3, 8, none)] ∧
    runC1 pCause1_8 0 = [(0, 7, none)] ∧
    runV12b pCause1_8 0 = [(0, 7, none)]

-- ChanTest/Step5CompareA.lean:205
theorem cause2_only_diff_9pen :
    pCause2_9.length = 9 ∧
    penSummaryRat pCause2_9 = expectedSummaryRat .up (toRatList vCause2_9) ∧
    pCause2_9.IsChain links ∧
    runSegMin pCause2_9 0 = [(0, 3, some .noGap), (3, 8, none)] ∧
    runC1 pCause2_9 0 = [(0, 3, some .noGap), (3, 6, some .noGap), (6, 9, none)]

-- ChanTest/Step5CompareA.lean:220
theorem cause3_only_diff_9pen :
    pCause3_9.length = 9 ∧
    penSummaryRat pCause3_9 = expectedSummaryRat .up (toRatList vCause3_9) ∧
    pCause3_9.IsChain links ∧
    runSegMin pCause3_9 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] ∧
    runC1 pCause3_9 0 = [(0, 9, none)]

-- ChanTest/Step5CompareA.lean:234
theorem segMin_vs_v12aSweep_11pen :
    pSmVsSw11.length = 11 ∧
    penSummaryRat pSmVsSw11 = expectedSummaryRat .up (toRatList vSmVsSw11) ∧
    pSmVsSw11.IsChain links ∧
    runSegMin pSmVsSw11 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] ∧
    runV12aSweep pSmVsSw11 0 = [(0, 3, some .noGap), (3, 10, none)]

```

---

## 七、未完成项与未证出项如实交代

按诚实与精确原则，将本步未给一般定理、仅给枚举读数或范围限定的各项如实登记如下：

1. **备选对照 `V12b` 未证一般 `RawValidAll` 与延拓稳定定理**：`V12b`（起价并列回查原始 `base`、不并列看合并后 `L`）在全量 1 至 11 笔 12,377,622 条链与随机 208,000 条链上均测得 0 违反、0 改写，但因它破坏了 `mid = []` 结构性质，无法套用 `SegMin` 的单态不变式证明；本步未为其另写独立一般定理，仅作如实对比记录。
2. **已被 26 组判例或延拓稳定淘汰的恢复变体（`V2`、`V4`、`V10`、`V13`、`V17`）与附加消融 `V14Strict`**：
   * `V2`（21/26，随机 6 次改写）、`V4`（24/26）、`V10`（22/26，随机 2 次改写）、`V13`（25/26，已有第四步一般定理 `comboNoSweep_rawValidAll`）与 `V14Strict` 已在随机 208,000 条长链上完整检验了 `RawValid`/`RawValidAll` 与延拓稳定，未重复在 12,377,622 条短链全量上跑这五项（全量 12,377,622 条链完整覆盖了 `Main_C1`、`SegMin`、`D3`、`ComboGateNext`、`V12b`、`V12aSweep`、`V17` 七个核心对象）。
   * `V17` 已在全量 12,377,622 条链与随机 208,000 条链上测得 `RawValidAll` 违反数为 0/0，未为其另证一般 `RawValidAll` 定理（因 `V17` 已由 153 次延拓改写及 13 笔受检 K 线内核反例被延拓稳定否决）。
3. **主干 `Main_C1` 与 `V17` 延拓改写的全局最短笔数下界**：在价位 0 至 5、1 至 11 笔全量 12,377,622 条链上两者改写数均为 0，在随机 12 至 24 笔样本中分别找到 12 笔（`Main_C1`）与 13 笔（`V17`）受检 K 线内核反例。本步未对 12 笔任意价位或价位 0 至 5 全量做穷举，故 12 笔与 13 笔是已核实的受检 K 线反例长度，不声称为任意价位上的理论绝对下界（其中在价位 0 至 5 上，全量枚举已证 `Main_C1` 与 `V17` 的最小改写长度必 `≥ 12`）。
4. **一致域定理的充要差距**：`ChanExplore/SegMinAgree.lean` 的 `AgreePath` 与 `GlobalAgree` 是强充分条件，已通过四项独立单因最短见证说明四条条件缺一不可；但当某步发生的约化或非赢家候选扫描差异恰好不影响最终切点时，两边仍可偶发相等，故不将 `AgreePath` 夸大为字面充要。
5. **未改动主干仓库与锁文件**：本步替换试验仅在独立副本 `build/replace-trial/` 中完成，按任务约束未向主仓 `Newchanlun/NewChanlun` 提交 PR、发评论或改动 `NEW4/Chan/Defs/`；正式落地时需另走主仓 PR 与 `statement-lock.json` 更新流程。

---

## 八、产物清单、摘要、日志位置与镜像同步

### 8.1 卫生与 `Chan/Defs` 完整性核验

* **严格全编**：`./run.sh lake build --wfail --no-ansi` 通过，共 **3,794** 项作业零错零警告（日志 `logs/build-wfail.log`）。
* **全量公理核查**：`./run.sh lake env lean ../drafts/CheckStep5Axioms.lean` 扫描全部 8 个新增模块（含所有 `_private.*` 与自动生成定理），共 **992 条定理**（公开 566 条、私有 426 条），全部仅依赖 `[propext, Classical.choice, Quot.sound]` 之子集，越界计数 **bad = 0**（完整日志 `AXIOMS.log`）。
* **禁词卫生检索**：扫描 `NEW4/` 全部 129 份项目 `.lean` 源文件（排除 `.lake`），检索 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern` 完整标识符，代码区命中 **0**，含注释原文命中 **0**（日志 `logs/hygiene.log`）。
* **`Chan/Defs` 零改动核验**：`NEW4/Chan/Defs/` 全部 27 份文件与固定提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 逐字节一致，`diff Defs.before.sha256 Defs.after.sha256` 零差异。

### 8.2 新增源码与脚本清单及 `sha256`（同步记录于 `Sources.sha256`）

```text
4c79919bb095c22e30ad97a2b820a40158e812745bdb56c175eb18cee810d936  NEW4/ChanExplore/D3Stable.lean
d41a243abc9e041ec8b30f2d18e6e303bd9b0e2795130aa00bdb70ee807bdb07  NEW4/ChanExplore/SegMin.lean
d9daa7b390b35c6ddae328ea1557928b5cdd6c56ba991e07cdeb0240eedfb37f  NEW4/ChanExplore/SegMinAgree.lean
84b9989dfcd2ee3896504cf45bcf68ccdc1a949ab1586be0078f6123ed4c829f  NEW4/ChanExplore/SegMinMain.lean
e0f9deddab3e88f50e361136bd0e43e24e93ea438daab4d3109216a9cf524a80  NEW4/ChanExplore/Step5Variants.lean
464c1310cc5f47bf6a67f091eb1729a044f741d8cedbc4b13728a04ec3d8a192  NEW4/ChanTest/Step5CompareA.lean
250b012ea8d539e2afe04b65558a71793eee8ea21ff4d7893d59648f36ecab96  NEW4/ChanTest/Step5MainCheck.lean
365f0f744a78676836048229fbb3150b8f0cc6bf0c1ea9061f30bd8b79002e99  NEW4/ChanTest/Step5Table26.lean
fec92a1f2f76f9e3d5d64b1dc750b13a35ac6997d5f7de7f9f52c4a22e1508ef  drafts/CheckStep5Axioms.lean
8c1d483495bff4d5de43c3f66ff360b6485aa7659085e0f4a125156406b09620  drafts/DeepTestV12.lean
a3d5364b10b090551d1c8d83a2264cfde818c004c65791a73354184ec404c18c  drafts/FindV17Min.lean
e5e0b5757c05a7f0f061b82a5950a3eaa77deb07ec42166defad18ee9123d061  drafts/ProbeStep5.lean
44367bc30aa8504adfae1e40e123810a38cf491dca39889dc7752b5fe761e2c6  drafts/QuickProbe.lean
9453779d33ebb9678b8cccdfc19c0d82ef3a347255a679275e614d2f25f22d16  drafts/Step5EnumFull.lean
c31282732c26fee8f7db492565df97c06d5027f2b14607fee3a84e135285edf5  drafts/Step5Random.lean
93dddbd3704cd3eac24da7e76b230be07e78aaf2d3164d2cf8e9eaac5fccd0e8  drafts/extract_theorems.py
5f075d96f0672bab377bee5d5e6234c271c2e345d0c5867725c3c0eba232023a  drafts/replace-trial.patch
5f075d96f0672bab377bee5d5e6234c271c2e345d0c5867725c3c0eba232023a  drafts/replace-trial.patch.txt
```

### 8.3 `Chan/Defs` 27 份文件摘要（`Defs.before.sha256` = `Defs.after.sha256`）

```text
20e3de201c82a2d6ababc503836e90eaa08638fa5616b16fde2a972627c50fd4  Chan/Defs/Alt/Basic.lean
69cdfb6f249fa87be148db4895bc6a2a71d2375de14aad9fca3d7ea2b2bbd995  Chan/Defs/Alt/CutChain.lean
8b0a915afd6c2a44e2efcb0e0dcfa04a3bced05f1de804aa89d7a4526d0e239a  Chan/Defs/Alt/Zigzag.lean
deaa35a2a10a6c4ac035cccd046733d0178cb89a9e79d09a67166ac977dcb63f  Chan/Defs/Base/Fractal.lean
07a27486d420a33c5423f425f0291b413bdef5ebffe95ee158563c63d0f20044  Chan/Defs/Base/Instance.lean
12fe4ffbea151cc6fb4022855435ec71303d8eacc2e17e13f9c7dccf9aa4f944  Chan/Defs/Base/Kline.lean
6552387625591fef7c77d2c7c78e3c9d8f8a0f202cfbc3ff6514066eb911afe0  Chan/Defs/Base/Pen.lean
0c1a9492e54f85a6360d393f404e2bfa08d43a69a98ed11a125d2daa0576a557  Chan/Defs/Base/Segment.lean
10116b24a3df8d3a4b58ebda94ce9af61aa1252110b8f64d1dae71629aca2b5f  Chan/Defs/Center/Center.lean
ad68720f7de2e9664f364f5a5c8b9a88fd10504a96123876b48b92c99f82da56  Chan/Defs/Dynamics/Divergence.lean
2ff7f6376ce3bd0a6ac35c539c8f888af2e3e581db925415f59e43fef6e1b602  Chan/Defs/Dynamics/ForceSpec.lean
60a1da7359f1df4e42ef586ae5598268c1574e178238871b569077c3e863a1b7  Chan/Defs/Dynamics/Potential.lean
a430338fb62b6ec9c5a6e1633b21b02584e62aa1094290f7f1d1f31617b044e2  Chan/Defs/Dynamics/StructImpulse.lean
f238e5dfca1c35b20f54130da26f98c5467f3f175322cedd06aad0b207be629e  Chan/Defs/Level/Canonical.lean
5a32c37ad895cefd5fd20c2dd1c7a2d868a13864affcad780993e98cd790c48f  Chan/Defs/Level/CarryNine.lean
24d3cdafce3f3d0f557c1a334154416f6b3d187a2a86bd9d5f99b884e4bbae3d  Chan/Defs/Level/NoCap.lean
c94459f49a6f9d74e560453efee648dc29deb9467406e7d6f363f7f3686ea878  Chan/Defs/Level/Rule.lean
0620492a5972dedff931e0a40d776067c8024c15f4b9a3451259a00f1942e2f5  Chan/Defs/Level/SameLevel.lean
1d92dc779c3bccd5e65facbf33f0932a74ed596b6d440e44545605a79225fca6  Chan/Defs/Level/Tower.lean
db7fecbd28e3de7c10b9654b217649675181e519462f0eadae39512667ba84b9  Chan/Defs/Level/TrendType.lean
bb36af8e9081276a1ea95143fa97363af82b598da5d70b8698df5f8401c6c82d  Chan/Defs/Limits/Liveness.lean
605b984901329a2c3ed7d9ca26c81023fbb9b9476dca287c98f282dee52efe7b  Chan/Defs/Order/Bar.lean
c449700a0d70b6f4f714bc90dd20d425850aa75203d61cbe2ddafe2ce2cc67f4  Chan/Defs/Order/IntervalAlg.lean
b75a2a9576973d2d731aa1006cfe4d58443ceecd859851ef38c2d26cf56c06be  Chan/Defs/Path/History.lean
2afe5605fc0557048f957a4f46d05d5806128b1699958ac6c0896e931aa73527  Chan/Defs/Path/Symmetry.lean
498eb3ea65f986f5ee3fc2a702c7150d60f84c18a1d16388e480bc10eb011457  Chan/Defs/Signal/Phase.lean
bf22ee74b3bce7b3b66ad99f8b7ca44cef726e3e9e2d76d34805da3d62b83fcc  Chan/Defs/Signal/Points.lean
```

### 8.4 日志与辅助产物位置

* 全量构建日志：`logs/build-base.log`（基础冷编 3,780 项）、`logs/build-wfail.log`（终版严格全编 3,794 项）
* 替换试验日志与补丁：`logs/replace-trial.log`（主干五模块 3,654 项 `--wfail` 通过）、`drafts/replace-trial.patch`（及供预研镜像白名单同步的逐字节同内容副本 `drafts/replace-trial.patch.txt`）
* 枚举与统计日志：`logs/step5-enum-full.log`（1 至 11 笔全量 12,377,622 链）、`logs/step5-random.log`（P8 与 P16 随机 208,000 链）、`logs/probe-step5.log`（26 组初期读数）、`logs/quick-probe.log`、`logs/deep-test-v12.log`
* 公理与卫生日志：`AXIOMS.log`（8 模块 992 条定理全覆盖，bad=0）、`logs/hygiene.log`（129 份 `.lean` 零禁词）、`Defs.before.sha256`、`Defs.after.sha256`、`Sources.sha256`

### 8.5 镜像同步

镜像分支：`wip/fm-pre-research-mirror`，提交标签：`2474-step5`。
同步命令：`/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "2474-step5"`。
注：镜像同步后完整提交 SHA 记于本次最终回复（因同步脚本提交当前 `REPORT.md`，无法将自身提交哈希写入同一提交之内，按前步审计惯例在交付回复与同步日志中回报完整 SHA）。
