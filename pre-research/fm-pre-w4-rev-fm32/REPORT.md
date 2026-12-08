# FM-32（#2670，M12 笔）追加陈述复核与合稿报告

3 条追加：可冻结 1 条，须改 2 条，须删 0 条；合稿共 38 条陈述、17 条见证

- 仓库：`Newchanlun/NewChanlun`，票号：`#2670`（FM-32，M12 笔）。
- 任务书：分支 `pack/w4-stmts` 提交 `c5674d3eb5565279df3b7ae4ee6811e5b3b7721b`，路径 `pack/w4-stmts/briefs/REV-FM-32.md`，SHA-256 `66ea07eeda962e94310a952e125137a91192ca60fc4fe74d3702ba7b755d9124`，核对一致。
- 基线：主干提交 `93e86d558563463f1765b880ae1eb91b454ee6b6`，Lean 4.36.0（OrbStack Linux `aarch64`，通过 `scripts/fm_env.sh` 解析，只读挂载金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`，未编译 Mathlib，未触碰共享主检出 `/Users/silencehan/Projects/NewChanlun`）。
- 输入核验（`scripts/fetch_inputs.py`）：
  - `Fm32Stmts.revised.lean`（提交 `98405b01b2573d0cc2fc731f9c48944db45128ed`）：SHA-256 `4083687d05abbc09e3f511ebb257b37b56b5edcd175ac61cf5ed218be0b38f42`，与任务书一致；与起草稿 `Fm32Stmts.lean`（提交 `8ad2a9594647c0644f09829004ed243b8058a4c8`，SHA-256 `188ab3f9afe31142ee614f9403f7a44bfa6fe9e55dd63935c01ecbe64253375f`）做 `diff -u` 确认仅在末尾追加 2 条陈述，起草稿部分零改动。
  - `Fm32Witnesses.revised.lean`（提交 `98405b01b2573d0cc2fc731f9c48944db45128ed`）：SHA-256 `5e472f3c4658e38bfd425e1eb3dd9a22037de399c6df80a75e0b25e538ad881d`，与任务书一致；与起草稿 `Fm32Witnesses.lean`（提交 `8ad2a9594647c0644f09829004ed243b8058a4c8`，SHA-256 `8946a2752a8210c38f0f33dbd5413e91ef3a4f3d6b2bf63e0fb53dbc2f3f9e11`）做 `diff -u` 确认仅在末尾追加 1 条见证与 2 个私有子列引理，起草稿部分零改动。
  - 反例先行报告 `pack/w4-stmts/cex-local/fm32/REPORT.md`：SHA-256 `0f117f04588cfba7e5829e70173c6cefa79e7a76a65a24d4f43f0eca21c6707d`。
  - 起草报告 `pre-research/fm-pre-w4-draft-fm32/REPORT.md`（提交 `a026de91a3369ab39625d72e1ad69f44e097b88a`）：SHA-256 `65a1319935088cd4ec24ee216a150b734df2633c892a876afe66a28ba1545fb4`。

## 一、环境与磁盘记录（`df -h`）

### Mac 宿主 `df -h`

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    58Gi    22%    459k  609M    0%   /
/dev/disk3s5         926Gi   823Gi    58Gi    94%     16M  609M    0%   /System/Volumes/Data
/dev/disk7s1         931Gi   906Gi    25Gi    98%     13M  272M    5%   /Volumes/AgentStorage
OrbStack:/OrbStack   113Gi    58Gi    55Gi    52%       0     0     -   /Users/silencehan/OrbStack
```

### OrbStack Linux `df -h`

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       113G   58G   56G  52% /
mac             932G  907G   25G  98% /Volumes
```

## 二、第一件：3 条追加的独立非作者反例先行

### 2.1 独立移植与对拍可信度

自写独立 Python 移植 `scripts/pen_model.py`（完整按主干 `Kline.lean`、`Fractal.lean`、`Pen.lean` 逐条实现 `klineNormalize`、`scanLocalFractals`、`ValidPenPair`、`penPivots`、`parsePens`、`ValidPenDecomp` 及 FM-32 读数），经 `scripts/xcheck.py` 与 Lean 4.36.0 `#eval` 对拍：

- 用例规模：100 组随机原始区间列（长 5 至 22，含包含关系）乘 2 种初始包含策略，加 100 组随机字段合并列（长 5 至 20，`source`、`lowAt`、`highAt` 随机），每组跑 10 条规则（6 条常用规则加 `⟨0,0,false⟩`、`⟨0,0,true⟩`、`⟨7,5,false⟩`、`⟨7,9,true⟩`）乘 2 种破平策略。
- 对拍结果：共 **6000 个签名**、**1586 支笔**，`penPivots`、`parsePens` 与 `ValidPenDecomp` 全部逐字节一致，**0 差异**（`logs/xcheck_py.out`、`logs/xcheck_lean.out`）。

### 2.2 三条追加逐条表

| 序 | 声明名 | 类型 | 核验结论 | 阻断项 | 探针（6 战术） | 处置 |
|---|---|---|---|---|---|---|
| 1 | `fm32_merged_settled_pen_erased_after_delay` | 一般陈述 | **须改** | **有反例**（对任意 `P`、`r`、`tie` 及任意 `k ≤ max 3 r.minMergedSpan`，原陈述在 Lean 内核中已证为假） | 原版 6/6 失败；替换版 6/6 失败 | 以替换签名入合稿 |
| 2 | `fm32_raw_settled_pen_erased_after_delay` | 一般陈述 | **须改** | **有反例**（对任意 `P`、`policy`、`r`、`tie` 及任意 `k ≤ max 3 r.minMergedSpan`，原陈述在 Lean 内核中已证为假） | 原版 6/6 失败；替换版 6/6 失败 | 以替换签名入合稿 |
| 3 | `fm32_witness_erasure_not_forced_by_validPenDecomp` | 内核见证 | **可冻结** | 无（内核通过，`#print axioms` 为 `[propext, Quot.sound]`，无 `sorryAx`） | 不适用（已完整证明） | 原样入合稿（文档串数量笔误记入观察，按纪律不改原文档串） |

### 2.3 阻断分析：两条强形式陈述的反例与内核否证

**阻断原因（封闭清单第 1 项：有反例）**：

原修订件中两条强形式陈述对全称量化的 `k : Nat` 直接写死前缀截断 `h.take (i + k + 1)`：

- 对任意无包含历史 `h` 与下标 `i`，若 `fm32MergedSettledPenEndingAt r tie (h.take (i + k + 1)) i` 为 `some q`，则 `q` 属于 `(parsePens r (h.take (i + k + 1)) tie).dropLast`，其终点中心为 `i`。
- 因 `q` 在 `dropLast` 中，同一前缀 `h.take (i + k + 1)` 内必存在接续在 `q` 之后的下一笔，设其终点分型为 `b`。
- 由 `ValidPenPair` 与 `penPivots` 的链合法性，必有 `b.center ≥ i + max 3 r.minMergedSpan`，且 `b` 为 `h.take (i + k + 1)` 内的局部分型，故其右翼必在前缀内：`b.center + 1 < (h.take (i + k + 1)).length ≤ i + k + 1`。
- 由此直接导出 `k ≥ max 3 r.minMergedSpan + 1`。对原始列，归并项的 `source.last` 严格递增且不超过 `pref.length - 1`，同理由 `b.right.source.last ≥ a.middle.source.last + (b.center + 1 - a.center) ≥ i + max 3 r.minMergedSpan + 1` 亦导出 `k ≥ max 3 r.minMergedSpan + 1`。
- 因此对 **所有** 满足 `k ≤ max 3 r.minMergedSpan` 的 `k`（尤其对任意规则都至少包含 `k ∈ {0, 1, 2, 3}`，对老笔包含 `k ∈ {0, 1, 2, 3, 4}`，对 `minMergedSpan = M` 包含 `k ∈ {0, ..., M}`），两条原陈述的结论均**恒为假**。特别在 `k = 0` 时，连 `fm32MergedHasPivotAt ... (h.take (i + 1)) i = true` 与 `fm32RawHasPivotAtEnd ... (h.take (i + 1)) i = true` 都不可能成立，因为下标 `i` 处尚无右翼。

**Lean 内核形式化否证（零 `sorry`）**：

独立编写 `scripts/refute_orig.lean`（日志 `logs/refute_orig.log`），在主干基线上直接用 Lean 4.36.0 内核证出四条否证定理，公理仅为 `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`：

- `ScratchRefuteOrig.refute_orig_merged_le_span`：任意 `[LinearOrder P]`、`r`、`tie`、`k ≤ max 3 r.minMergedSpan` 下，原合并版存在结论为 `False`。
- `ScratchRefuteOrig.refute_orig_merged_universal`：任意 `[LinearOrder P]`、`r`、`tie` 下，原合并版 `∀ k, ...` 为 `False`。
- `ScratchRefuteOrig.refute_orig_raw_le_span`：任意 `[LinearOrder P]`、`policy`、`r`、`tie`、`k ≤ max 3 r.minMergedSpan` 下，原原始版存在结论为 `False`。
- `ScratchRefuteOrig.refute_orig_raw_universal`：任意 `[LinearOrder P]`、`policy`、`r`、`tie` 下，原原始版 `∀ k, ...` 为 `False`。

同文件另以内核证出 `replacement_merged_implies_unbounded` 与 `replacement_raw_implies_unbounded`（公理 `[propext, Quot.sound]`），确认引入存在延迟 `d ≥ k` 后的替换签名仍严格蕴含 `¬ DelayedCausal`（从而保持蕴含起草稿第 16 至 28 条的强形式定位）。

**小模型实算对照（`scripts/exp_rev_fm32.py`，日志 `logs/exp_rev_fm32.log`）**：

- 0..3 点价无包含全穷举（长度 1 至 9，共 39364 条序列，3598 次 `dropLast` 命中）：`⟨0,0,false⟩` 与 `⟨0,0,true⟩` 最小命中 `k = 4`；老笔、新笔、六单位及开不相交开关在长 9 以内尚无 2 笔，全部符合 `k ≥ max 3 r.minMergedSpan + 1`。
- 波浪族 `W = [2,1,2,3,4,3]` 在精确 `k ∈ {0..30}` 上：`⟨0,0,*⟩` 恒缺 `[0,1,2,3]`；六条常用规则在 `preferEarlier` 下缺 `[0..9]`，在 `preferLater` 下另因相位翻转缺 `[16,17,18,25,26,27]`。反例先行工位只测了足够大的截断点 `c ≥ c₀`，误把 `¬ DelayedCausal` 对 `k` 的反单调性当成了精确截断 `h.take (i + k + 1)` 存在陈述的单调性。

### 2.4 两条阻断陈述的完整替换签名

将原陈述中写死的 `h.take (i + k + 1)` 改为存在 `d : Nat` 满足 `k ≤ d` 与 `i + d < h.length` 并在 `h.take (i + d + 1)` 上读取，语义为「对任意延迟门槛 `k`，存在至少 `k` 步后的前瞻截断 `i + d`，该处去末笔已存在且 `i` 为保留端点，而延拓后的整列上 `i` 不再是保留端点且笔表为空」：

```lean
theorem fm32_merged_settled_pen_erased_after_delay (h6 : fm32HasSixOrdered P) (r : PenRule)
    (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (MergedBar P)) (i d : Nat),
      IsInclusionFree h ∧ k ≤ d ∧ i + d < h.length ∧
      (fm32MergedSettledPenEndingAt r tie (h.take (i + d + 1)) i).isSome ∧
      fm32MergedHasPivotAt r tie (h.take (i + d + 1)) i = true ∧
      fm32MergedHasPivotAt r tie h i = false ∧
      parsePens r h tie = [] := by
  sorry

theorem fm32_raw_settled_pen_erased_after_delay (h6 : fm32HasSixOrdered P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (Bar P)) (i d : Nat),
      k ≤ d ∧ i + d < h.length ∧
      (fm32RawSettledPenEndingAtEnd policy r tie (h.take (i + d + 1)) i).isSome ∧
      fm32RawHasPivotAtEnd policy r tie (h.take (i + d + 1)) i = true ∧
      fm32RawHasPivotAtEnd policy r tie h i = false ∧
      parsePens r (klineNormalize policy h) tie = [] := by
  sorry
```

### 2.5 第 1 点核心核验：大跨度规则与任意 `PenRule` 下的成立性

针对任务书第 1 点最要紧的问题（`minMergedSpan`、`minRawSpan` 取很大值且 `P` 只有六档价位时，是否存在某个规则使陈述为假）：

- **结构性证明（无例外规则）**：在 `fm32HasSixOrdered P` 提供的六个严格递增价位 `{0, 1, 2, 3, 4, 5}` 上，取周期波浪 `W = [2, 1, 2, 3, 4, 3]`，构造 `pref = W^N ++ [2]`、`full = pref ++ [5, 0, 1]`。
  - `W^N ++ [2]` 全部价位落在 `[1, 4]` 内，所有底极值 1（分型区间 `[1, 2]`）、所有顶极值 4（分型区间 `[3, 4]`），满足 `[1, 2].strictUp [3, 4]`，且中间所有 K 线均在 `[1, 4]` 内。因此对任意 `r = ⟨M, R, disj⟩`，令 `S = max 3 (max M (R + 1))`，只要 `N` 足够大，任意相距至少 `S` 的异极性分型均可成笔，前缀中可产生任意多笔。由于 `saturatePivots` 从不减少端点数，且相邻端点间距至少为 3，故在两种破平策略下取首笔终点 `i`，其距前缀末尾的步数 `d = pref.length - 1 - i` 均可随 `N` 超过任意给定 `k`。
  - 追加抹除尾 `[5, 0, 1]` 后全列仍无包含，引入新顶 `T*`（价 5，在 `6N+1`）与末底 `B*`（价 0，在 `6N+2`）。所有前缀顶（价 4）到 `B*` 均被 `T*` 的价 5 破坏包络条件；`T*` 与 `B*` 相距仅 1 不足 3；故无任何顶分型能连向 `B*`（无论 `requireDisjointFractal` 真假与跨度多大）。`rewindPivots` 在 `B*` 处将整栈一路退空至栈底并替换为 `[B*]`，随后的 `saturatePivots` 一步到达不动点 `[B*]`，最终 `parsePens = []` 且 `i` 不再为保留端点。
  - 原始列上该点价序列全程无包含，`klineNormalize policy` 在两种初始包含策略下均一一保持原始下标与合并下标。
  - **结论**：修正为存在 `d ≥ k` 的替换签名后，**不存在**使陈述为假的 `PenRule`，即便 `minMergedSpan`、`minRawSpan` 任意大依然在六价上成立。
- **穷举与大跨度实测（`logs/exp_rev_fm32.log`）**：
  - 6 条常用规则乘 2 种破平乘 `k = 0..30`（合并列与 2 种初始策略原始列同步校验）：**372 组全通过，0 失败**。
  - 规则网格 `minMergedSpan ∈ {0,1,2,3,4,5,7,10,15,25,50,100}` 乘 `minRawSpan ∈ {0,1,2,3,4,6,9,15,25,50,100}` 乘 `disj ∈ {false, true}` 共 **264 条规则**乘 2 种破平（`k = 10`）：**528 组全通过，0 失败**。
  - 超大跨度规则（8 条规则覆盖 `(200,0)`、`(0,200)`、`(200,200)`、`(300,250)`、`(250,300)` 及不相交开关）乘 2 种破平乘 `k ∈ {0,1,5,15,30,100}`：**96 组全通过，0 失败**。

### 2.6 第 2 点：前提 `fm32HasSixOrdered P` 充分性与价档边界

实测 `scripts/exp_rev_fm32.py`（13 条规则覆盖常用、退化与 `(80,60,true)`，乘 2 种破平乘 `k ∈ {0,1,5,15,30}`，共 130 组）：

- **6 价（`fm32HasSixOrdered P`）**：130/130 通过（统一波浪 `[2,1,2,3,4,3]` 接 `[5,0,1]`），**确为充分条件**。
- **5 价**：130/130 通过（统一波浪 `[2,1,2,3]` 接 `[4,0,1]`，底区间 `[1,2]` 严格低于顶区间 `[2,3]`）。
- **4 价**：130/130 通过（按开关分两族：`disj = false` 用 `[2,1]` 接 `[3,0,1]`；`disj = true` 用 `[2,1,2,3]` 接 `[0,3]`，因 `[0,3]` 与 `[2,3]` 不满足 `strictUp` 阻断全部前缀顶）。
- **3 价（`{0,1,2}`）**：在 `disj = true` 下**不够**。全穷举长度 6 至 14 的 49056 条无包含点价列，在 `disjointFractalPenRule oldPenRule` 下虽有 25996 条成笔，但两种破平下抹除次数均为 **0**。原因是 `Fin 3` 上参与不相交笔的底区间必为 `[0,1]`（极值 0）、顶区间必为 `[1,2]`（极值 2），不存在更优极值可触发 `rewindPivots`。

因此紧门槛为 4 价（统一构造为 5 价），陈述采用 `fm32HasSixOrdered P` 与起草稿其余 15 条保持一致，充分且不阻断。

### 2.7 第 3 点：见证 `fm32_witness_erasure_not_forced_by_validPenDecomp` 复核

- **内核与公理**：在基线 `93e86d558563463f1765b880ae1eb91b454ee6b6` 上通过 `lake build ChanTest.PenBasicsWitnesses`；`#print axioms` 输出 `[propext, Quot.sound]`，无 `sorryAx`（`logs/axioms_revised16.log`）。
- **独立全子列枚举（`logs/exp_rev_fm32.log`）**：在 `erasureFull28` 的 11 个局部分型上穷举全部 `2^11 = 2048` 个子列：
  - `oldPenRule`、`newPenRule`、`sixBarPenRule`（`disj = false`）下合法 `ValidPenDecomp` 恰为 3 条：`[4, 13, 25]`、`[1, 10, 19, 25]`、`[26]`；
  - 开启不相交开关（`disj = true`）下合法 `ValidPenDecomp` 恰为 5 条：`[7, 16]`、`[1, 10, 19]`、`[4, 13, 22]`、`[25]`、`[26]`；
  - 全部 6 条规则与 2 种破平下，前缀 `erasurePref25` 的 `penPivots` 均为 `[1, 10, 19]`（**2 笔**，`1 -> 10` 与 `10 -> 19`），而整列 `erasureFull28` 上 `penPivots` 均为 `[26]`、`parsePens = []`。
- **结论**：定理本身真且说明了 3.2 节现象（声明式 `ValidPenDecomp` 仍允许保留前缀全部已报出的笔并续接至顶 `5`，而 `parsePens` 在两种破平下都清空为 `[]`），属于可冻结见证；但文档串把前缀笔数误写成「三笔」（见观察 1）。

### 2.8 第 4 点：平凡战术探针

脚本 `scripts/run_probes.py`（日志 `logs/probes.log`）依次单独对原版 2 条陈述与替换版 2 条陈述各试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`：

- 原版 `fm32_merged_settled_pen_erased_after_delay`：6/6 失败。
- 原版 `fm32_raw_settled_pen_erased_after_delay`：6/6 失败。
- 替换版 `fm32_merged_settled_pen_erased_after_delay`：6/6 失败。
- 替换版 `fm32_raw_settled_pen_erased_after_delay`：6/6 失败。

累计 24 次探针全部失败，无空洞可由平凡战术关闭的陈述。

## 三、第二件：合稿清单与校验

### 3.1 `Fm32Stmts.lean`（共 38 条 `theorem ... := by sorry`）

- 组成：起草稿原 36 条陈述与 22 个辅助定义一字未改（`diff -u` 确认零改动），末尾采用本文第 2.4 节 2 条替换签名（`fm32_merged_settled_pen_erased_after_delay`、`fm32_raw_settled_pen_erased_after_delay`），合计 **38 条**一般陈述。
- 类型检查：`lake build Chan.Proofs.PenBasics` 通过（486ms，38 条 `declaration uses sorry` 警告，0 错误，0 其余警告，`logs/lean_merged_build.log`）。
- 禁用构造审计（`scripts/audit_merged.py`，`logs/audit_merged.log`）：无 `native_decide`、`axiom`、`unsafe`、`implemented_by`、`set_option`、`#eval`。
- SHA-256：`c5ef7463eb2e9011fac7d918cf58ee863c15b581d79bf922afa7e97ee0cffd70`。

### 3.2 `Fm32Witnesses.lean`（共 17 条公开见证）

- 组成：修订件既有 16 条见证（含 6 个私有子列引理）与全部文档串一字未改（`diff -u` 确认零改动），末尾追加可选第 17 条见证 `fm32_witness_fractalEdge_not_sufficient_with_top` 及辅助定义 `standAboveWithTopRaw6 := [1, 0, 1, 0, 2, 0]`。
  - 新见证核验：`[1, 0, 1, 0, 2, 0]` 无包含、扫出 4 个局部分型，`fs[0]` 为 `first = 0, center = 1, extreme = 0, fractalEdge = 1` 的底分型，`fs[3]` 为 `first = 3, center = 4, extreme = 2` 的顶分型（满足 `a.first + 3 ≤ b.first` 与 `fractalEdge a < b.extreme`），但在全部 6 条常用规则、2 种破平、合并列及 2 种初始策略原始列上 `parsePens` 均为空。
- 类型检查：`lake build ChanTest.PenBasicsWitnesses` 通过（2.2s，0 错误，0 警告，`logs/lean_merged_build.log`）。
- 公理核验（`logs/axioms_merged17.log`）：全部 **17 条**公开见证仅依赖 `[propext]` 或 `[propext, Quot.sound]`，**零 `sorryAx`**，零 `Lean.ofReduceBool`，零自定义公理。
- 禁用构造审计（`logs/audit_merged.log`）：无 `native_decide`、`axiom`、`unsafe`、`implemented_by`、`set_option`、`#eval`，无 `sorry`。
- SHA-256：`d16a523bebf79527093fc5eb53a0c159cefa849c896c312ef2f59f87074da8c0`。

## 四、观察

1. **`fm32_witness_erasure_not_forced_by_validPenDecomp` 的笔数笔误与陈述补强建议（供文字预审参考）**：前缀 `erasurePref25` 在老笔（以及全部 6 条常用规则、两种破平）下输出的保留端点是 `[1, 10, 19]`，即 3 个端点、**2 笔**（`1 -> 10` 与 `10 -> 19`），而非 3 笔；`keep = [1, 10, 19, 25]` 保留的是前缀全部 **2 笔**再续 1 笔到顶 `5`（总计 3 笔）。反例先行报告 3.2 节与该见证文档串均把 3 个端点误写成「三笔」。按任务书「其余见证与文档串一个字不改（文档串另有文字预审处理）」的要求，本次未改原文档串，建议文字预审时将「保留前缀三笔并续接到顶 `5`」改为「保留前缀两笔并续接到顶 `5`」。此外，定理正文只断言了前缀 `.dropLast ≠ []`，未显式断言 `(penPivots oldPenRule (mkMergedPoints erasurePref25) .preferEarlier).map LocalFractal.center = [1, 10, 19]`，现行形式仍真但偏松；并且开启不相交开关时合法延续是 `[1, 10, 19]`（不接顶 `5`，因顶 `5` 分型区间 `[0, 5]` 含低点 `0`）。
2. **精确延迟 `k` 与至少延迟 `k` 的区分**：对「前缀已有、延拓撤销」类陈述，已去末笔天然要求后缀至少再完整走出下一笔加右翼（至少 `max 3 r.minMergedSpan + 1` 根），因此强形式陈述必须以 `∃ d, k ≤ d ∧ ... h.take (i + d + 1)` 表达「延迟至少 `k` 后仍可被撤销」，而不能写死精确截断 `h.take (i + k + 1)`。该教训适用于后续同类高阶对象（线段、中枢）的强形式延迟无界陈述。
3. **价档充分条件紧界**：四价即可支撑任意 `PenRule` 下的任意延迟抹除（按 `requireDisjointFractal` 分两族构造），五价可用单一波浪统一支撑，三价在开启不相交开关时结构性不可行。合稿沿用 `fm32HasSixOrdered P` 保持全文件前提一致。
4. **可选第 17 条见证已落盘**：反例先行报告第六节第 4 项提到的 `[1, 0, 1, 0, 2, 0]` 已写成内核见证 `fm32_witness_fractalEdge_not_sufficient_with_top`，以单条 `decide +kernel` 通过且公理干净，填补了原两条不充分见证「尚无反向顶分型」的弱点。

## 五、交付物清单

- 合并交付文件：
  - `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm32/Fm32Stmts.lean`（SHA-256 `c5ef7463eb2e9011fac7d918cf58ee863c15b581d79bf922afa7e97ee0cffd70`）
  - `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm32/Fm32Witnesses.lean`（SHA-256 `d16a523bebf79527093fc5eb53a0c159cefa849c896c312ef2f59f87074da8c0`）
  - `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm32/REPORT.md`
- 脚本（`scripts/`）：`fetch_inputs.py`、`pen_model.py`、`xcheck.py`、`exp_rev_fm32.py`、`refute_orig.lean`、`run_probes.py`、`build_merged.py`、`audit_merged.py`。
- 日志（`logs/`）：`xcheck_py.out`、`xcheck_lean.out`、`exp_rev_fm32.log`、`refute_orig.log`、`probes.log`、`axioms_revised16.log`、`lean_merged_build.log`、`axioms_merged17.log`、`audit_merged.log`。
