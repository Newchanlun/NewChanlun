# FM-41（#2718，M17 背驰与区间套）修订与追加陈述的非作者复核与合稿报告

- 票号：Newchanlun/NewChanlun#2718（FM-41，M17 `Chan/Defs/Dynamics/Divergence`）
- 角色：非作者独立复核与合稿工位（Gemini 家族独立进程，复核 Claude 产出的修订件与追加陈述，以及主控对见证文件的两处修改）
- 任务书：分支 `pack/w4-stmts` 提交 `c9ab2075857d962ae9e1a0c6264b48ce2a27cb98`，路径 `pack/w4-stmts/briefs/REV-FM-41.md`，SHA-256 `169f9d35149fa7cdbcdb7103df00ee7f89213058fa0dcc441d2f62372e9aa4c1`（已核对一致）
- 输入与摘要核对（均经 `gh api` 只读取出）：
  - 修订陈述：`878c233afba00a468168c55fc67f87cc0a0ea14a:pack/w4-stmts/draft/Fm41Stmts.revised.lean`，SHA-256 `d11b1a610b2a20d4f8dadb11e51cdeaa07a4c8bb7f20f9b74dec044d6f284e02`（一致）
  - 修订见证：`878c233afba00a468168c55fc67f87cc0a0ea14a:pack/w4-stmts/draft/Fm41Witnesses.revised.lean`，SHA-256 `3e3061b792c5b805da2915426acb1810d02f975ce708fd3501a582695b117ad3`（一致）
  - 反例先行报告：`878c233afba00a468168c55fc67f87cc0a0ea14a:pack/w4-stmts/cex-local/fm41/REPORT.md`，SHA-256 `f21481d6a0e1752ce2875a352930e2002406f67c8b640abd613c5e57d273cde1`
  - 起草稿：`15ff392c3dac3036f92b37d83570fd2a0bc6c8f8:pack/w4-stmts/draft/Fm41Stmts.lean`（SHA-256 `7f9d2a52af847da418409e0723329f726f69641e2651698fc4ff3ea1c3c34c18`）与 `Fm41Witnesses.lean`（SHA-256 `8fb9ce4070604396b4c25f4d772cea4f8cb1b5fce748e0886c5d4357333329f7`）
  - 起草报告：`5d51a49594db113d0f5224314a0fdf11f1269789:pre-research/fm-pre-w4-draft-fm41/REPORT.md`（SHA-256 `1069dafa5c940e8589c6206472dc5b1dc1c3bec741b90984b9cfe997e46f87f2`）
- 基线：批 5 分支 `proof/fm-w4-batch5` 提交 `2c89ae26c469cf584fff8c918f937bbfa5173b59`（OrbStack Linux 无 blob 稀疏检出至 `/var/tmp/fm-pre-w4-rev-fm41/repo`，依赖只读挂载金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`，未写金源，未重编 Mathlib，未触碰共享主检出 `/Users/silencehan/Projects/NewChanlun`）
- 工具链：Lean `4.36.0`（aarch64-unknown-linux-gnu，照 `scripts/fm_env.sh` 定位）

## 〇、总体结论

修订与追加：可冻结 4 条，须改 0 条，须删 0 条；三条删除经独立核验均恰当，见证两处改动均如实且内核重跑零 `sorryAx`；0 阻断。合稿以修订件为准，共 24 条陈述、11 条见证，均已通过基线严格类型检查与禁用构造检查。

## 一、磁盘空间记录（`df -h`）

### Mac 宿主侧

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    25Gi    38%    459k  267M    0%   /
/dev/disk3s5         926Gi   856Gi    25Gi    98%     16M  267M    0%   /System/Volumes/Data
/dev/disk7s1         931Gi   912Gi    19Gi    98%     14M  204M    0%   /Volumes/AgentStorage
OrbStack:/OrbStack   113Gi    88Gi    24Gi    79%       0     0     -   /Users/silencehan/OrbStack
```

### OrbStack Linux 侧

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       113G   89G   25G  79% /
mac             927G  901G   26G  98% /mnt/mac
```

## 二、第一件：非作者逐条核验表

### 2.1 两条替换、两条追加与三条删除总表

平凡战术探针（`scripts/ProbesRev.lean`，日志 `logs/probes_rev.log`，`-DmaxErrors=100000`）：对 2 条替换与 2 条追加依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，全部 24 个探针均失败（0 条一步证完）。此外，本工位在 `scripts/VerifyProofs.lean`（日志 `logs/verify_proofs.log`）中对 4 条修订与追加陈述以及 3 条删除依据全部写出了无 `sorryAx` 的完整内核证明。

| 类别 | 陈述名 | 判定 | 六项平凡探针 | 穷举或独立内核证明结果 | 说明 |
|---|---|---|---|---|---|
| 替换 1 | `divOnline_delayedCausal` | 可冻结 | 6/6 全失败 | Python 有限历史 6,015 组 0 失败；`VerifyProofs.lean` 的 `check_delayedCausal_any` 与 `check_divOnline_delayedCausal` 两步证完，无 `sorryAx` | 符合 `Chan.Defs.Path.DelayedCausal` 延迟 0 定义，文档串「按类型成立」属实，属自由 `DivAnalysis` 下对票面第 1 项在 `DivOnline` 上的合理读法。 |
| 替换 2 | `divOnline_two_way_extension` | 可冻结 | 6/6 全失败 | Python 单枢盘整 53,744 次（3,936 命中）与两枢趋势 94,336 次（58,284 命中）均 0 失败；`VerifyProofs.lean` 的 `check_divOnline_two_way_extension` 独立完整证完（覆及趋势与盘整两支），无 `sorryAx` | 前提 `DivOnline = true` 恰好且可满足；结论绑定同一帧与末枢 `z`，非空 `tail₁` 全落闭核且 `DivTouchedCore = true`，任意长 `tail₂` 全严越核沿且各前缀 `DivConfirmed = false`。文档串如实写明与 M17 卡片的差距。 |
| 追加 1 | `trendDiv_later_first_lt_last` | 可冻结 | 6/6 全失败 | Python 两枢趋势 94,336 次（含 53,868 次单点退化 `opened = 8`）中 58,284 命中 0 失败；`VerifyProofs.lean` 的 `check_trendDiv_later_first_lt_last` 独立完整证完，无 `sorryAx` | 前提 `TrendDiv = true` 恰好且可满足（去掉后在单点跨度上即刻有反例）；由 `trendWindow?` 的 `progresses` 推进门得出 `first < last`。 |
| 追加 2 | `divergentExit_internalReversal_gates_disjoint` | 可冻结 | 6/6 全失败 | Python 58,284 命中配 `endZ ∈ [0, 11]` 共 699,408 对 0 失败；`VerifyProofs.lean` 的 `check_divergentExit_internalReversal_gates_disjoint` 独立完整证完，无 `sorryAx` | 不靠 `confirmedCase?` 的 `if-else` 分派次序，证出情形一位置门 `endZ ≤ w.first` 与情形二位置门 `w.last ≤ endZ` 逻辑矛盾；文档串如实写明情形三重叠在 #2556 登记未决。 |
| 删除 1 | `divJudge_causal` | 删除恰当 | 不适用 | `VerifyProofs.lean` 的 `check_del_divJudge_causal` 仅一项调基线 `Chan.Proofs.SecondPointCandidatesCausality.divJudge_prefix_causal` 证完，无 `sorryAx` | 基线已完全覆盖，仅参数顺序不同；按票面规定直接引用不另证。 |
| 删除 2 | `divOnline_prefixObservable` | 删除恰当 | 不适用 | `VerifyProofs.lean` 的 `check_del_prefixObservable_any` 对任意类型 `P` 与任意谓词 `Q : List P → Prop` 零公理证完 | 与 `DivOnline` 毫无关系，系任意前缀函数上的逻辑恒等式。 |
| 删除 3 | `divOnline_exists_prefixObservable` | 删除恰当 | 不适用 | `VerifyProofs.lean` 的 `check_del_exists_prefixObservable_any` 对任意类型 `P` 与任意谓词 `Q : List P → Prop` 零公理证完 | 同上，与 `DivOnline` 无关。 |

### 2.2 穷举的界与实例数

穷举脚本：`scripts/exhaust_fm41_rev.py`（日志 `logs/exhaust_fm41_rev.log`），逐行按 `Chan/Defs/Dynamics/Divergence.lean` 用 Python `fractions.Fraction` 精确实现，显式包含自由 `DivAnalysis` 特性（枚举不同合法段切分、不同合法 `opened` 边界、单点退化 `opened = h.length - 1`，且确认 `DivTouchedCore` 与 `DivConfirmed` 仅依赖 `analyse depth h` 而与 `analyse depth (h ++ tail)` 的自由返回值无关）。

| 子项 | 核验对象 | 穷举界 | 检查实例数 | 前提命中数 | 失败数 |
|---|---|---|---|---|---|
| `consol_two_way` | `divOnline_two_way_extension`（盘整支） | 7 点价格列取值 `{0, 1, 2, 3}`；合法单枢帧（4 段与 5 段切分）；合法 `opened ∈ {last_end, last_end + 1}`；入枢窗与再离窗；两方向、两读法（端点差、正变差）、两档；`tail₂` 长度 `m ∈ [0, 4]` 及全部前缀 `0..m+1` | 53,744 | 3,936 | 0 |
| `trend_two_way_and_added` | `divOnline_two_way_extension`（趋势支）、`trendDiv_later_first_lt_last`、`divergentExit_internalReversal_gates_disjoint` | 9 点两枢严格分离趋势序列（上下两向，第一枢与第二枢所有合法 4 点成枢块组合，末点 6 取值）；`opened ∈ {7, 8}`（含 53,868 个单点退化 `opened = 8`）；两方向、两读法、两档；`endZ ∈ [0, 11]`（共 699,408 门对）；`tail₂` 长度 `m ∈ [0, 4]` 及全部前缀 | 94,336 | 58,284 | 0 |
| `delayed_causal_0` | `divOnline_delayedCausal` | 长度 1 至 6、取值 `{0, 1, 2}` 的全部历史列表与有效时刻 `i < L` | 6,015 | 6,015 | 0 |

注：在 `trend_two_way_and_added` 中，全部 53,868 个单点退化 `opened = 8` 情形均使 `w.first = w.last = 8`（无 `TrendDiv` 前提时立即破坏 `first < last` 与门互斥），但全部被 `progresses` 门滤除而使 `TrendDiv = false`，直观验证了前提 `TrendDiv = true` 的必要性。

### 2.3 第 1 至 4 点详细判断

#### 第 1 点：两条替换

1. **`divOnline_two_way_extension`（新版价格层）**
   - 前提与结论逐项核验：唯一前提 `hon : DivOnline rule analyse depth since h side spec mode = true` 恰好且可满足（趋势满足实例见 `wit_divConfirmed_not_prefix_determined`，盘整满足实例由穷举给出 3,936 组）。结论同时存在同一帧 `f` 与其末枢 `z`：无论在线背驰来自 `TrendDiv` 还是 `ConsolDiv`，定义门都保证 `h` 非空、末价 `now = h.getLast` 落在 `samples h spec.window.later` 中且满足 `ahead side now (edge side z.core) = true`。由此：
     - 取 `tail₁ = [edge side z.core]`，必非空、由 `z.core.ordered` 必有 `tail₁.all (touches z) = true`，又因 `edge side z.core` 在离开侧严格弱于 `now` 且 `now` 不超越后段极值 `cap`，故 `!ahead side (edge side z.core) cap = true`，从而 `DivTouchedCore = true`（进而由基线 `divTouchedCore_imp_crossedCore` 立得 `DivConfirmed = true`）。
     - 对任意 `m : Nat`，取 `tail₂ = List.replicate m now`，长度为 `m`、每项严格越过核沿 `ahead side p (edge side z.core) = true`，因此任意前缀 `tail₂.take n` 中均无样本满足 `!ahead side p (edge side z.core)`，故 `DivConfirmed = false`。
     - 上述两支逻辑已在 `scripts/VerifyProofs.lean` 中完整证完并通过内核检验，公理仅含 `[propext, Classical.choice, Quot.sound]`，彻底消除反例可能。
   - 与 M17 卡片「两可延拓定理」的差距及文档串核实：M17 卡片描述的是「含两个已确认同级中枢且现价在后一个之上的历史（不要求力度减弱），既能延拓回中枢，也能延拓出下一个中枢」。新版陈述有两层收窄：一是结论第二支从「延拓出下一个中枢」收窄为价格层的任意长严越核沿且各前缀不获确认（因为自由 `DivAnalysis` 对任意 `h ++ tail` 可返回 `none`，无法约束延拓帧结构）；二是前提设为 `DivOnline = true`（同时覆盖单枢盘整与两枢趋势，且要求创新极值与力度减弱）。文档串已明确写明「自由 `DivAnalysis` 下可陈述的价格层版本」「在线背驰成立时」「『延拓出下一个中枢』须固定分析器，此处不陈述」，没有夸大或遮掩，判定可冻结。

2. **`divOnline_delayedCausal`**
   - 核对 `Chan.Defs.Path.DelayedCausal`（`Chan/Defs/Path/History.lean:57-58`）：`def DelayedCausal (f : History A → Nat → B) (k : Nat) : Prop := ∀ h i, i + k < h.length → f (h.take (i+k+1)) i = f h i`。
   - 当 `k = 0` 且 `f H i := DivOnline ... (H.take (i + 1)) ...` 时，式子化为 `(h.take (i + 1)).take (i + 1) = h.take (i + 1)`，由 `List.take_take` 对任意 `g : List A → B` 按类型成立（`VerifyProofs.lean` 已证）。
   - 合理性判断：在自由 `DivAnalysis` 下，`DivOnline` 本身只接受有限列表 `h : List ℚ`，无法对任意分析器提出跨前缀动力学因果命题；用仓内 `Chan.Defs.Path.DelayedCausal _ 0` 正式口径固定「前缀按 `H.take (i + 1)` 读」，配合基线 `divSegment_last_eq_now` 说明「读到当下」以及同节前三条（`evalForce_causal`、`forceWeaker_causal`、`passes_causal`）承载非空洞前缀因果性，是票面第 1 项的合理读法。文档串照实声明「本条按类型成立，不含动力学内容」，判定可冻结。

#### 第 2 点：三条删除

1. `divJudge_causal`：`DivJudgeCausal` 定义（`Divergence.lean:258-262`）与基线 `Chan.Proofs.SecondPointCandidatesCausality.divJudge_prefix_causal`（`SecondPointCandidatesCausality.lean:52-56`）完全同题，仅差参数顺序；已在 `VerifyProofs.lean` 以一项证完。按票面规定删除恰当。
2. `divOnline_prefixObservable` 与 `divOnline_exists_prefixObservable`：`PrefixObservable` 定义（`Chan/Defs/Limits/Liveness.lean:29-30`）下，任何形如 `fun x => Q (prefixOf x n)` 或 `fun x => ∃ n, Q (prefixOf x n)` 的谓词对任意 `Q : List P → Prop` 均零公理成立（已在 `VerifyProofs.lean` 证完），与 `DivOnline` 内容无关。删除恰当，无需保留或改写。

#### 第 3 点：两条追加

1. `trendDiv_later_first_lt_last` 与 `divergentExit_internalReversal_gates_disjoint`：
   - 均已通过小模型穷举（0 反例）与 Lean 独立完整证明（无 `sorryAx`）；前提 `TrendDiv = true` 恰好且可满足；六项平凡战术探针全部失败（非空洞）。
   - 核对 `DivGeometry.confirmedCase?`（`Divergence.lean:395-406`）：情形一门要求 `endZ ≤ w.first` 且 `TrendDiv = true`，情形二门要求 `w.last ≤ endZ`；两条追加在不依赖 `if-else` 分派次序的前提下直接证出两者位置门逻辑互斥。情形三（`reverseThird`）与前两者的重叠在 `confirmedCase?` 文档串（`:376-377`）及 #2556 中登记为未决。因此这两条追加准确表达了票面第 6 项「条件本身两两矛盾」中成立且不平凡的那一半，判定可冻结。

#### 第 4 点：见证改动与同历史边界见证

1. **核实被删去部分确为两条不同历史上的比较**：对比 `Fm41Witnesses.draft.lean` 与 `Fm41Witnesses.revised.lean` 的 diff，原 `wit_firstPoint_and_confirmedCase_boundaries` 第 2 部分把 `isFirstSell sellTrendExtStage ... 8 = true`（求值于 `sellTrendExtH = sellTrendH ++ [12]`）与 `confirmedCase? ... sellTrendH [17] ... = none`（求值于另一条历史 `sellTrendH ++ [17]`）并列；在 `sellTrendH ++ [12]` 上实际 `confirmedCase? = some .divergentExit`（即 `wit_sellTrend_divergentExit_and_firstSell`）。删去该部分完全正当。
2. **核实改后两处文档串**：
   - `wit_firstPoint_and_confirmedCase_boundaries` 改后仅保留无独立离开段排除一卖的 4 个合取项，文档串逐字吻合并标明「（手给输入）」，如实。
   - `wit_extremeRef_1101_c4_true_c3_false` 补写了 `extRef1101W` 为手给抽象窗及趋势窗上锚覆盖落在两比较段之间、由基线 `c2_imp_c3_of_cover_within`（已核实位于 `Chan/Proofs/DivergenceLimitsExtremeRef.lean:338`）推出 `C2 → C3` 从而 `1101` 不可达，完全如实。
3. **内核重跑与公理核查**：`Fm41Witnesses.revised.lean`（及最终合稿 `Fm41Witnesses.lean`）全部 11 条见证在严格选项下零错误零警告重跑通过，`#print axioms`（日志 `logs/witnesses_revised_axioms.log`）显示 11 条全部仅依赖 `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`。
4. **同历史边界见证（已通过 `decide +kernel`，不放进本次合稿，供主控另定）**：
   - 构造思路：复用卖侧上涨前缀 `sellTrendH` 与同一端点差配方 `sellTrendSpec`，取延拓尾段 `sellTrendBreakTail = [12, 17]`（先回拉核上沿 12，随即刷新离开段高点 16 至 17），在完整历史 `sellTrendBreakH = sellTrendH ++ [12, 17]` 上构造 10 段完整覆盖的合法帧 `sellTrendBreakFrame`（`marks = [0, 8]`、`origin = 8`、`completed = [sellTrendBreakFinished]`）并注册到 `sellTrendBreakAnalysis`。
   - 结果：在**完全同一条完整历史** `sellTrendH ++ [12, 17]`、**同一延拓帧**与**同一力度配方**上，`isFirstSell = true` 且前导前缀 `TrendDiv = true`，但因尾段含 `17 > 16` 破坏 `DivConfirmed` 导致 `confirmedCase? = none`（不是情形一）。
   - 该构造已在 `scripts/run_same_history_witness.sh`（日志 `logs/same_history_witness.log`）中接在 `ChanTest.DivergenceWitnesses` 命名空间下经 `decide +kernel` 严格通过，`#print axioms` 仅含 `[propext, Classical.choice, Quot.sound]`，零 `sorryAx`。完整可过文本如下：

```lean
def sellTrendBreakTail : List ℚ := [12, 17]
def sellTrendBreakH : List ℚ := sellTrendH ++ sellTrendBreakTail
def sellTrendBreakSteps : List (Seg ℚ) := legs sellTrendBreakH
def sellTrendBreakC1 : Center ℚ := (Center.window? sellTrendBreakSteps 0 3).get (by decide +kernel)
def sellTrendBreakC2 : Center ℚ := (Center.window? sellTrendBreakSteps 4 7).get (by decide +kernel)

def sellTrendBreakFinished : Finished sellTrendBreakSteps where
  first := 0
  stop := 8
  bounded := by decide +kernel
  centers := [sellTrendBreakC1, sellTrendBreakC2]
  inside := by decide +kernel
  ordered := by decide +kernel
  accounted := by decide +kernel

def sellTrendBreakStage : Decomposition ℚ where
  depth := 1
  rule := fm41AnyBlockRule
  steps := sellTrendBreakSteps
  marks := [0, 8]
  ledger :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg sellTrendBreakSteps[i.val]
      legal := by decide +kernel
      completed := [sellTrendBreakFinished]
      aligned := rfl
      centers := [sellTrendBreakC1, sellTrendBreakC2]
      chronological := sellTrendBreakFinished.ordered
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by
        intro b hb
        have he := List.mem_singleton.mp hb
        subst b
        decide +kernel
      origin := 8
      originBounded := by decide +kernel }
  closingDir? := fun i => sellTrendBreakSteps[i]?.map Seg.dir
  closingAtBase := fun h => by cases h

def sellTrendBreakFrame : DivFrame fm41AnyBlockRule 1 sellTrendBreakH where
  stage := sellTrendBreakStage
  atRule := rfl
  atDepth := rfl
  observed := fun i => by
    match i with
    | ⟨0, _⟩ => decide +revert
    | ⟨1, _⟩ => decide +revert
    | ⟨2, _⟩ => decide +revert
    | ⟨3, _⟩ => decide +revert
    | ⟨4, _⟩ => decide +revert
    | ⟨5, _⟩ => decide +revert
    | ⟨6, _⟩ => decide +revert
    | ⟨7, _⟩ => decide +revert
    | ⟨8, _⟩ => decide +revert
    | ⟨9, _⟩ => decide +revert
  chronological := by decide +kernel
  opened := none
  boundary := by intro j hj; simp at hj

def sellTrendBreakAnalysis : DivAnalysis fm41AnyBlockRule :=
  pairFrameAnalysis 1 sellTrendH sellTrendPreFrameAny sellTrendBreakH sellTrendBreakFrame

/-- 同历史边界见证（手给输入）：在同一完整历史 `sellTrendH ++ [12, 17]`、同一延拓帧与同一端点差配方 `sellTrendSpec` 上，
切点 8 的 `isFirstSell` 为 `true`（前缀 `sellTrendH` 的 `TrendDiv` 亦为 `true`），
但因尾段刷新高点 17 破坏 `DivConfirmed`，`confirmedCase?` 为 `none`（不是情形一）。 -/
theorem wit_sameHistory_firstSell_not_divergentExit :
    (sellTrendBreakAnalysis 1 (sellTrendH ++ sellTrendBreakTail)).map (fun f =>
      isFirstSell f.stage
        (divJudge ⟨pricePotential, .endpointDiff, .interiorOnly⟩ .strict (sellTrendH ++ sellTrendBreakTail)) 8) =
      some true ∧
    TrendDiv fm41AnyBlockRule sellTrendBreakAnalysis 1 0 sellTrendH .up sellTrendSpec .strict = true ∧
    DivConfirmed fm41AnyBlockRule sellTrendBreakAnalysis 1 0 sellTrendH sellTrendBreakTail .up sellTrendSpec .strict =
      false ∧
    confirmedCase? fm41AnyBlockRule sellTrendBreakAnalysis 1 0 sellTrendH sellTrendBreakTail .up sellTrendSpec .strict =
      none := by
  decide +kernel
```

### 2.4 阻断清单与替换签名

按封闭阻断清单（有反例、前提不可满足、与票面对应项意思不符、类型检查不过）逐条核验完毕，**无任何阻断项**，无需提供额外替换签名。

## 三、第二件：合稿清单

### 3.1 `Fm41Stmts.lean`（命名空间 `Chan.Proofs.DivergenceBasics`，共 24 条陈述）

经逐行 `diff` 核对，合稿相对起草稿 `Fm41Stmts.draft.lean` 仅执行了任务书规定的改动（新增 `public import Chan.Defs.Path.History` 与对应文件头更新，删 3 条、改 2 条、加 2 条），其余 20 条陈述与文档串一字未改。全文件含 24 条 `theorem ... := by sorry`，基线严格类型检查通过（仅 24 条 `sorry` 警告，无其他错误或未使用变量警告），零禁用构造。

| 序号 | 定理名 | 来源状态 |
|---|---|---|
| 1 | `evalForce_causal` | 沿用起草稿（未改） |
| 2 | `forceWeaker_causal` | 沿用起草稿（未改） |
| 3 | `passes_causal` | 沿用起草稿（未改） |
| 4 | `divJudge_indepOfIndex` | 沿用起草稿（未改） |
| 5 | `divJudge_mirrorEquiv` | 沿用起草稿（未改） |
| 6 | `divOnline_delayedCausal` | 替换原 `divOnline_prefix_determined`（已核可冻结） |
| 7 | `trendWindow_consolWindows_disjoint` | 沿用起草稿（未改） |
| 8 | `trendDiv_consolDiv_disjoint` | 沿用起草稿（未改） |
| 9 | `trendEndClassify_disjoint` | 沿用起草稿（未改） |
| 10 | `trendDiv_later_first_lt_last` | 新增（已核可冻结） |
| 11 | `divergentExit_internalReversal_gates_disjoint` | 新增（已核可冻结） |
| 12 | `trendSide_eq_classifyTrend` | 沿用起草稿（未改） |
| 13 | `trendSide_sameScope_eq_classifyTrend` | 沿用起草稿（未改） |
| 14 | `no_firstPoint_without_independent_exit` | 沿用起草稿（未改） |
| 15 | `confirmedCase_divergentExit_has_independent_exit` | 沿用起草稿（未改） |
| 16 | `oldTrend?_implies_post_turn_classification` | 沿用起草稿（未改） |
| 17 | `smallDivTriggersBigTurn_implies_sublevel_third` | 沿用起草稿（未改） |
| 18 | `nestedDivChain_singleton_iff` | 沿用起草稿（未改） |
| 19 | `strictNestedDivChain_singleton_iff` | 沿用起草稿（未改） |
| 20 | `nestedDivChain_pairwise_nested` | 沿用起草稿（未改） |
| 21 | `strictNestedDivChain_pairwise_strict` | 沿用起草稿（未改） |
| 22 | `divOnline_two_way_extension` | 替换为价格层新版（已核可冻结） |
| 23 | `divConfirmed_return_by_projection` | 沿用起草稿（未改） |
| 24 | `divTouchedCore_return_by_projection` | 沿用起草稿（未改） |

### 3.2 `Fm41Witnesses.lean`（命名空间 `ChanTest.DivergenceWitnesses`，共 11 条见证）

经逐行 `diff` 核对，合稿相对起草稿 `Fm41Witnesses.draft.lean` 仅做了任务书所述的两处改动（`wit_firstPoint_and_confirmedCase_boundaries` 删第 2 部分并改窄文档串，`wit_extremeRef_1101_c4_true_c3_false` 补写抽象窗与趋势窗不可达说明），其余 9 条见证及所有辅助定义与文件头一字未改。基线严格类型检查零错误零警告，全部 11 条 `#print axioms` 仅含 `[propext, Classical.choice, Quot.sound]`，无 `sorry` 与任何禁用构造。

| 序号 | 见证名 | 来源状态 | 公理检查 |
|---|---|---|---|
| 1 | `wit_divConfirmed_not_prefix_determined` | 沿用起草稿（未改） | 仅标准三公理，无 `sorryAx` |
| 2 | `wit_sellTrend_divergentExit_and_firstSell` | 沿用起草稿（未改） | 仅标准三公理，无 `sorryAx` |
| 3 | `wit_fixture_multibar_nondegenerate_and_nested` | 沿用起草稿（未改） | 仅标准三公理，无 `sorryAx` |
| 4 | `wit_trendEndClassify_nonexhaustive` | 沿用起草稿（未改） | 仅标准三公理，无 `sorryAx` |
| 5 | `wit_firstPoint_and_confirmedCase_boundaries` | 删原第 2 部分并改窄文档串 | 仅标准三公理，无 `sorryAx` |
| 6 | `wit_trendSide_classifyTrend_alignment_and_counterexamples` | 沿用起草稿（未改） | 仅标准三公理，无 `sorryAx` |
| 7 | `wit_smallToBig_separation_and_premise` | 沿用起草稿（未改） | 仅标准三公理，无 `sorryAx` |
| 8 | `wit_extreme_force_four_combinations` | 沿用起草稿（未改） | 仅标准三公理，无 `sorryAx` |
| 9 | `wit_double_divergence_and_third_center_case` | 沿用起草稿（未改） | 仅标准三公理，无 `sorryAx` |
| 10 | `wit_extremeRef_1101_c4_true_c3_false` | 补写手给抽象窗及趋势窗不可达说明 | 仅标准三公理，无 `sorryAx` |
| 11 | `wit_prefix_and_mirror_premises_satisfiable` | 沿用起草稿（未改） | 仅标准三公理，无 `sorryAx` |

## 四、观察

1. **见证文件第 11 条的残留旧名引用（留待文字预审处理）**：`Fm41Witnesses.lean` 第 974 至 976 行 `wit_prefix_and_mirror_premises_satisfiable` 的文档串仍点名了已被删去的 `divJudge_causal` 与已被替换的 `divOnline_prefix_determined`，同时定理体里仍保留 `pathA`、`pathB` 与 `prefixOf pathA 9 = prefixOf pathB 9` 的合取项。该合取项本身为真且无害，按任务书要求本任务不改见证文件文档串，记此供文字预审或主控一并清理。
2. **两可延拓与 M17 卡片的前提差异**：除文档串已标明的结论第二支差距（「延拓出下一个中枢」须固定分析器）外，M17 卡片原前提不要求力度减弱（仅要求含两确认同级中枢且现价在其上），而本陈述前提为 `DivOnline = true`（覆盖单枢盘整与两枢趋势，要求创新极值与力度减弱）。文档串已照实写「在线背驰成立时」，不构成阻断；后续若要补无力度前提版本，需待规范分析器到位后另立。
3. **同历史一卖非情形一见证已就绪**：第 2.3 节给出的 `wit_sameHistory_firstSell_not_divergentExit` 在同一历史 `sellTrendH ++ [12, 17]`、同一延拓帧与同一配方上同时演示了 `isFirstSell = true`、`TrendDiv = true` 与 `confirmedCase? = none`，比原草稿误用两条历史的版本更贴近语义；按任务书未并入本次合稿，留待主控定夺是否采纳。
4. **其余手给输入标注留待文字预审**：`wit_firstPoint_and_confirmedCase_boundaries` 改后已标明「（手给输入）」，而 `sellTrendH`、`multiBarH`、`nonExhPreH`、`backH1`、`indepHTT` 及对应分析器仍未在文档串逐一标「手给」，留待文字预审统一校改。

## 五、交付文件 SHA-256、脚本与日志

### 交付文件 SHA-256

- `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm41/Fm41Stmts.lean`：
  `d11b1a610b2a20d4f8dadb11e51cdeaa07a4c8bb7f20f9b74dec044d6f284e02`
- `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm41/Fm41Witnesses.lean`：
  `3e3061b792c5b805da2915426acb1810d02f975ce708fd3501a582695b117ad3`

### 脚本与日志清单

- 脚本目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm41/scripts/`：
  `fetch_inputs.sh`、`setup_orb_repo.sh`、`build_deps.sh`、`exhaust_fm41_rev.py`、`VerifyProofs.lean`、`ProbesRev.lean`、`run_lean_checks.sh`、`run_verify_and_probes.sh`、`run_same_history_witness.sh`、`check_deliverables.sh`（及临时生成校验源 `CheckWitnessAxioms.lean`、`CheckSameHistoryWitness.lean`）
- 日志目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm41/logs/`：
  `build_deps.log`、`exhaust_fm41_rev.log`、`stmts_revised_typecheck.log`、`witnesses_revised_axioms.log`、`verify_proofs.log`、`probes_rev.log`、`same_history_witness.log`、`check_deliverables.log`、`final_stmts_typecheck.log`、`final_witnesses_typecheck.log`
