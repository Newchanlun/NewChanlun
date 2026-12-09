# FM-34（#2709）修订与追加陈述复核与合稿报告

修订与追加：可冻结 1 条，须改 0 条，须删 4 条；合稿共 18 条陈述、12 条见证。

复核工位：Mac 独立进程（Gemini 家族），对应票号 [#2709](https://github.com/Newchanlun/NewChanlun/issues/2709)（FM-34，M14 `Chan/Defs/Base/Instance.lean` 基底实例四种）。

## 0. 输入核对、基线与环境

| 对象 | 来源 | 预期 SHA-256 | 实测 SHA-256 | 核对 |
|---|---|---|---|---|
| 任务书 `REV-FM-34.md` | `317631621d06a6d996a88cf713c80f93bc542692:pack/w4-stmts/briefs/REV-FM-34.md` | `77dd7604bf865e14805db9b5d7380d842739fd84b0a6b537adac435d7a77e7cb` | `77dd7604bf865e14805db9b5d7380d842739fd84b0a6b537adac435d7a77e7cb` | 一致 |
| 修订件 `Fm34Stmts.revised.lean` | `ef17bcbe894310b87b03dd0c3724e291d8938f9a:pack/w4-stmts/draft/Fm34Stmts.revised.lean` | `29aa99d565cabe20ccffa657cfd495197d509a55eb4e85573b1bf2029770d9e9` | `29aa99d565cabe20ccffa657cfd495197d509a55eb4e85573b1bf2029770d9e9` | 一致 |
| 起草见证 `Fm34Witnesses.lean` | `e400f91cabebafbc9be948b8d3ab3648a1becdf5:pack/w4-stmts/draft/Fm34Witnesses.lean` | `27af09e04ac5ba48106ef32a4b612c66c64961387918a1e5a9cfd9bdf8d339a4` | `27af09e04ac5ba48106ef32a4b612c66c64961387918a1e5a9cfd9bdf8d339a4` | 一致 |
| 起草陈述 `Fm34Stmts.lean` | `e400f91cabebafbc9be948b8d3ab3648a1becdf5:pack/w4-stmts/draft/Fm34Stmts.lean` | 未指定（起草报告记 `662757a3…`） | `662757a38163ac820e17d69e8eda73adf009e53b8f30d9f1f885554dcfb0569c` | 一致 |
| 反例先行报告 `cex-REPORT.md` | `ef17bcbe894310b87b03dd0c3724e291d8938f9a:pack/w4-stmts/cex-local/fm34/REPORT.md` | 未指定（票面记 `eae48e1e…`） | `eae48e1e522cd44e4c24d5e0af8c338ddb205ba713c43d5cdb92764b9a0c42be` | 一致 |
| 起草报告 `draft-REPORT.md` | `c6681b2dd902a72b4924b4575e012939df541eb9:pre-research/fm-pre-w4-draft-fm34/REPORT.md` | 未指定 | `7d08e06bec7bb95edbcd67939b0e04ff92fac0636f285ac198aa2ce26082876a` | 已取 |

- 主干基线：`8852fec33e6a2750b45f803e6a93bb354efb75fe`。
- 工作目录：OrbStack Linux（`ubuntu`，arm64）下 `/var/tmp/fm-pre-w4-rev-fm34/repo`（`git clone --filter=blob:none --no-checkout`，稀疏检出 `formal_math` 与 `scripts`）。共享主检出 `/Users/silencehan/Projects/NewChanlun` 全程未写入、未 `fetch`、未建工作树。
- 依赖与工具链：按 `scripts/fm_env.sh` 定位钉选工具链 Lean `4.36.0`（`aarch64-unknown-linux-gnu`）、Lake `5.0.0`；将金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂载到 `formal_math/.lake/packages`（`findmnt` 确认 `ro`）。仅以 `lake --offline build` 编译本任务所需的 8 个 `Chan.*` 模块，未写金源、未编译 Mathlib、未跑 `cargo`/`rustc`。

### 磁盘空间快照（`df -h`）

Mac 宿主机：

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    50Gi    24%    459k  521M    0%   /
/dev/disk3s5         926Gi   832Gi    50Gi    95%     16M  521M    3%   /System/Volumes/Data
/dev/disk7s1         931Gi   912Gi    19Gi    98%     14M  203M    6%   /Volumes/AgentStorage
OrbStack:/OrbStack   112Gi    65Gi    47Gi    59%       0     0     -   /Users/silencehan/OrbStack
```

OrbStack Linux：

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       113G   66G   48G  59% /
tmpfs            13G  300K   13G   1% /tmp
```

## 1. 第一件：非作者复核逐条表与分项判断

### 1.1 修订与追加涉及的陈述与定义逐条表

| 类别 | 对象 | 核验方式与实测结果 | 结论 | 说明 |
|---|---|---|---|---|
| 删去陈述 1 | `baseInterface_localCanonical_carry_eq` | 对照主干 `Chan/Proofs/CanonicalTowerExistence.lean:263` 的 `localCanonical_carry_param_eq`；`IndepVerify.lean` 单项 `localCanonical_carry_param_eq p` 过检 | 确认须删 | 仅将 `base := (b.build x).seq` 代入主干 `AltSeq` 定理，属票面第 3 项明示不在本票范围的改写 |
| 删去陈述 2 | `baseInterface_localCanonical_nocap_eq` | 对照主干 `Chan/Proofs/CanonicalTowerExistence.lean:269` 的 `localCanonical_nocap_eq`；`IndepVerify.lean` 单项 `localCanonical_nocap_eq` 过检 | 确认须删 | 仅将 `b := (b.build x).seq` 代入主干 `AltSeq` 定理，同上 |
| 删去陈述 3 | `baseInterface_three_pow_rows_le` | 对照主干 `Chan/Proofs/LivenessBasics.lean:553` 的 `three_pow_rows_le`；`IndepVerify.lean` 单项 `three_pow_rows_le t hvalid hmin hne` 过检 | 确认须删 | 仅将 `base := (b.build x).seq` 代入主干 `AltSeq` 定理，同上 |
| 删去陈述 4 | `baseInterface_dir_eq_iff_parity` | 对照主干 `Chan/Proofs/AltBasics.lean:182` 的 `altSeq_dir_eq_iff_parity`；`IndepVerify.lean` 单项 `altSeq_dir_eq_iff_parity _ ha hc` 过检 | 确认须删 | 仅将 `s := (b.build x).seq` 代入主干 `AltSeq` 定理，同上 |
| 追加陈述 1 | `proxy_fine_macd_ne_coarse_macd` | 读 `macdSeq`、`MacdParams.firstValue`、`coarseClose`；精确有理 5,670 组 0 失败；`k=0,1` 边界反例 Lean 过检；`derive_appended` Lean 过检；六平凡战术均失败 | 可冻结 | 0 反例；前提 `2 ≤ k` 与 `fast < slow` 可满足且恰好；符合票面第 5 项首值播种口径 |
| 文档串改指主干（4 条） | `segmentBase_localCanonical_carry_eq`、`fractalDirectBase_localCanonical_carry_eq`、`klineOverlapBase_localCanonical_carry_eq`、`tickBase_localCanonical_carry_eq` | `diff -u` 确认签名一字未改；`IndepVerify.lean` 中每条均不依赖已删四条，直接 `localCanonical_carry_param_eq p` 过检 | 保留（可冻结） | 删去四条桥接后四实例套用完全独立，票面第 3 项无缺项 |
| 辅助定义文档串修订（2 个） | `HasStrictPriceDir`、`HasJoinedEndpoints` | `diff -u` 确认定义体未改；新文档串与 `Chan/Defs/Alt/Basic.lean:37-43` 的 `Seg` 文档串一致 | 保留 | 去掉了对所有基底泛称「真实端价」的失实表述 |
| 移出辅助定义（1 个） | `baseLevelOfTower` | 全文 `grep` 确认在修订件与见证文件中均零引用；第 4 项级别名读数仍由 `Fm34Witnesses.lean:63-67` 的 `levelOfTower` 承担 | 确认移出 | 移出不影响任何陈述、见证或票面第 4 项落点 |

### 1.2 实算界、实例数与探针汇总

| 检查项 | 域与界 | 实例数 | 失败数 | 脚本与日志 |
|---|---|---:|---:|---|
| 追加条主口径实算（`firstValue`） | 精确有理数，`k = 2..10`、`1 ≤ fast < slow ≤ 15`、`sig = 1..6`，比较 `fineZero` 与 `fineLeadPulse k` 在 `m = 0`（细时刻 `k - 1`）的 `macdSeq` 读数 | 5,670 | 0 | `scripts/verify_macd_small_model.py`、`logs/verify_macd_small_model.log` |
| 边界 `k = 0` 充要性核验 | Lean 内核证明 `k0_counterexample`：取 `q = MacdParams.firstValue fast slow sig hOrder`，对所有 `price` 与 `m` 两端恒为 `⟨0, 0, 0⟩` | 全称证明 | 0 | `scripts/k0_and_derivation_check.lean`、`logs/k0_and_derivation_check.log` |
| 边界 `k = 1` 充要性核验 | Lean 内核证明 `k1_counterexample`：取 `q = MacdParams.firstValue fast slow sig hOrder`，因 `coarseClose 1 price = price` 两端恒等 | 全称证明 | 0 | `scripts/run_lean_checks.sh`（`IndepVerify.lean`）、`logs/indep_verify.log` |
| 追加条可推导性核验 | Lean 内核证明 `derive_appended`：由 `coarseClose_fineZero_eq_fineLeadPulse` 与 `proxy_macdSeq_dif_separates_on_same_coarseClose` 推出 `proxy_fine_macd_ne_coarse_macd` | 全称证明 | 0 | `scripts/k0_and_derivation_check.lean`、`logs/k0_and_derivation_check.log` |
| 播种敏感性复算（`atZero`） | 精确有理数，`k = 2..5`、`1 ≤ fast < slow ≤ 10`、`sig = 1..5`，初值分别取 `0`、`1`、`5`（各 900 组），同一对路径 `(fineZero, fineLeadPulse k)` 在时刻 `k - 1` | 每初值 900（共 2,700） | 每初值 `MacdPoint` 不分离 226 组（`dif` 不分离 230 组） | `scripts/verify_macd_small_model.py`、`logs/verify_macd_small_model.log` |
| 播种敏感性复算（`priorState`） | 同上网格，初值分别取 `0`、`1`、`5`（各 900 组） | 每初值 900（共 2,700） | 每初值 `MacdPoint` 不分离 1 组（`dif` 不分离 5 组） | `scripts/verify_macd_small_model.py`、`logs/verify_macd_small_model.log` |
| 补充探测：第 2 粗 K 线内脉冲 | 精确有理数，`k = 2..7`、`1 ≤ fast < slow ≤ 14`、`sig = 1..5`，脉冲置于 `k ≤ t < 2k - 1` 并在 `m = 1`（时刻 `2k - 1`）观察，三种播种各 2,730 组 | 8,190 | 三种播种均仅 `(2, 2, 5, 1)` 1 组在 `m = 1` 不分离 | `scripts/verify_macd_small_model.py`、`logs/verify_macd_small_model.log` |
| 平凡战术探针（追加 1 条） | 对 `proxy_fine_macd_ne_coarse_macd` 依次单独运行 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop` | 6 | 6（均未证完，符合预期） | `scripts/run_lean_checks.sh`、`logs/trivial_probes.log` |

### 1.3 任务书第 1 至 4 点逐点判断

1. **删去的 4 条。** 核实成立，应当删除。逐条读取主干基线 `8852fec33e` 上的原定理签名后确认：`baseInterface_localCanonical_carry_eq` 对应 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_eq`（`CanonicalTowerExistence.lean:263`），`baseInterface_localCanonical_nocap_eq` 对应 `localCanonical_nocap_eq`（L269），`baseInterface_three_pow_rows_le` 对应 `Chan.Proofs.LivenessBasics.three_pow_rows_le`（`LivenessBasics.lean:553`），`baseInterface_dir_eq_iff_parity` 对应 `Chan.Proofs.AltBasics.altSeq_dir_eq_iff_parity`（`AltBasics.lean:182`）。四者都只是把主干对任意 `AltSeq` 的定理代入 `(b.build x).seq`，在 Lean 中各自一项 `exact` 即证完，正是票面第 3 项明写不在本票的「改写成对任意基底的版本」。删去后，第 3 项的四条实例套用陈述（`segmentBase_localCanonical_carry_eq` 等）不依赖这四条，在 `IndepVerify.lean` 中每条均可直接由 `localCanonical_carry_param_eq p` 独立证完，票面第 3 项没有缺项。
2. **追加的 `proxy_fine_macd_ne_coarse_macd`。** 核实可冻结，无阻断。
   - 正确性与前提充要性：在 5,670 组精确有理算例中 0 失败，且在 Lean 中已核验可由 `coarseClose_fineZero_eq_fineLeadPulse` 与 `proxy_macdSeq_dif_separates_on_same_coarseClose` 直接推出。前提 `hk : 2 ≤ k` 与 `hOrder : fast < slow` 均易满足且恰好：`hOrder` 为 `MacdParams.firstValue` 构造前提；`k = 0` 与 `k = 1` 均已用 Lean 证出反例（取 `q = MacdParams.firstValue fast slow sig hOrder` 即可使两端对所有 `price`、`m` 相等），因此 `2 ≤ k` 不可再弱化。六个平凡战术探针（`rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`）全部失败。
   - 与票面第 5 项的对应：确为「把 1 分钟 MACD 参数调大等于大周期图」在主干 `Chan.Proxy.macdSeq` 首值播种口径、逐点相等读法下的否证。粗周期参数 `q : MacdParams` 不限周期与播种方式，涵盖所有粗周期配置。
   - `atZero` 播种复算结论：完全复现反例先行报告 E7 的数字。在 `k = 2..5`、`1 ≤ fast < slow ≤ 10`、`sig = 1..5` 共 900 组参数中，`atZero` 播种（与初值 `v` 无关）在 `(fineZero, fineLeadPulse k)` 时刻 `k - 1` 上确有 226 组整点 `MacdPoint` 不分离：其中 `k = 2` 全部 225 组是因为 `atZero` 忽略 `price 0` 而 `fineLeadPulse 2` 仅在 `t = 0` 非零；另 1 组为 `(k = 3, fast = 2, slow = 5, sig = 1)`，因忽略 `t = 0` 后仅剩 `t = 1` 单点脉冲，在 `t = 2` 处 `α_fast(1 - α_fast) = α_slow(1 - α_slow) = 2/9` 使 `dif` 抵消，且 `sig = 1`（`α_sig = 1`）使 `dea` 不保留前步记忆（若只比 `dif` 为 230 组）。`priorState` 播种下确有 1 组整点不分离，即 `(k = 2, fast = 2, slow = 5, sig = 1)`（原因相同，只比 `dif` 为 5 组）。
   - 首值播种限制的处置判断：陈述签名本身已经通过 `MacdParams.firstValue fast slow sig hOrder` 明确写死首值播种，不需要改动签名；文档串第 220 行也已写明「任意首值播种的细周期参数 `(fast, slow, sig)`」，足以说明口径。仅建议在后续文字预审时，把第 222 行末句也加上「在首值播种口径下、逐点相等形式」的限定，使首尾措辞及与 `Fm84M14.refutePointwiseSignEquiv` 的口径完全一致。
3. **文档串修改与 `baseLevelOfTower` 的移出。** `diff -u` 确认修订件相对起草稿除删去 4 条、追加 1 条、移出 `baseLevelOfTower` 外，只改了文件标题、2 个辅助定义文档串、第 3 项节标题与 4 条实例套用的文档串，其余 17 条陈述的签名完全未变。全文扫描确认 `baseLevelOfTower` 未被任何陈述或见证引用。移出后，票面第 4 项「级别名按哪个函数读」仍有着落，即 `Fm34Witnesses.lean:63-67` 的 `levelOfTower`，两条第 4 项见证（L228-230、L287-289）均通过该函数读取 `BaseLevel tag` 的深度。
4. **第 2 项（`BaseInterface` 接口律）。** 直读主干 `formal_math/Chan/Defs/Base/Instance.lean:46-48` 确认：`BaseInterface` 仅含 `Input : Type u` 与 `build : Input → BaseOutput tag P` 两个字段，没有任何 `Prop` 接口律字段；`BaseOutput` 也仅包裹 `seq : AltSeq P`（只带 `AltSeq.alternating`）。全仓扫描确认 `BaseInterface` 除 `Instance.lean` 的定义与四个实例外零引用。因此「四种基底都满足基底接口」在现行受锁声明下只在类型层由定义直接成立，供主控登记。

### 1.4 阻断与替换签名

按封闭阻断清单（有反例、前提不可满足、与票面对应项意思不符、类型检查不过）逐项核对，修订件 `Fm34Stmts.revised.lean` 的 18 条陈述与见证文件 `Fm34Witnesses.lean` 的 12 条见证均无阻断，无需替换签名。

## 2. 第二件：合稿清单与机器验证

两份合稿交付文件位于 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm34/`：

1. `Fm34Stmts.lean`（命名空间 `Chan.Proofs.BaseInstanceBasics`）：直接采用修订件 `Fm34Stmts.revised.lean`，共 18 条 `theorem … := by sorry` 与 6 个辅助定义（`IsZigzagAlt`、`HasStrictPriceDir`、`HasJoinedEndpoints`、`coarseClose`、`fineZero`、`fineLeadPulse`）。
   - `lake env lean` 类型检查通过，无错误，恰好产出 18 条 `declaration uses 'sorry'` 警告（`logs/typecheck_stmts.log`）。
   - 禁用构造扫描（`native_decide`、`axiom`、`unsafe`、`implemented_by`、`set_option`、`#eval`）：0 命中（`logs/check_forbidden.log`）。
2. `Fm34Witnesses.lean`（命名空间 `ChanTest.BaseInstanceWitnesses`）：照起草稿原样合稿，一字未改，共 12 条完整证明的见证定理。
   - `lake env lean` 类型检查通过，0 错误、0 警告（`logs/typecheck_witnesses.log`）。
   - 全部 12 条见证执行 `#print axioms`（`logs/witnesses_axioms.log`）：`baseLevel_atMost_witness` 不依赖任何公理；其余 8 条几何与塔见证仅依赖 `[propext, Quot.sound]`；3 条 MACD 见证依赖 `[propext, Classical.choice, Quot.sound]`；全部无 `sorryAx`、无自定义公理。
   - 禁用构造扫描：0 命中（`logs/check_forbidden.log`）。

### 合稿 18 条陈述清单（`Fm34Stmts.lean`）

| 序号 | 定理名 | 对应票面项 | 状态 |
|---:|---|---|---|
| 1 | `baseInterface_output_alternating` | 第 1 项 | 保留（原草稿） |
| 2 | `priceDir_chain_of_strictPriceDir` | 第 1 项 | 保留（原草稿） |
| 3 | `directPivots_kind_alternating` | 第 1 项 | 保留（原草稿） |
| 4 | `priceRuns_strictPriceDir` | 第 1 项 | 保留（原草稿） |
| 5 | `segmentBase_strictPriceDir_and_joined` | 第 1 项 | 保留（原草稿） |
| 6 | `fractalDirectBase_strictPriceDir_zigzag_joined` | 第 1 项 | 保留（原草稿） |
| 7 | `klineOverlapBase_strictPriceDir_zigzag_joined` | 第 1 项 | 保留（原草稿） |
| 8 | `tickBase_strictPriceDir_zigzag_joined_spans` | 第 1 项 | 保留（原草稿） |
| 9 | `fourBases_empty_input_nil` | 第 2 项 | 保留（原草稿） |
| 10 | `baseLevel_atMost_preorder` | 第 2 项（语义近第 4 项） | 保留（原草稿） |
| 11 | `segmentBase_localCanonical_carry_eq` | 第 3 项 | 保留（修订件改文档串） |
| 12 | `fractalDirectBase_localCanonical_carry_eq` | 第 3 项 | 保留（修订件改文档串） |
| 13 | `klineOverlapBase_localCanonical_carry_eq` | 第 3 项 | 保留（修订件改文档串） |
| 14 | `tickBase_localCanonical_carry_eq` | 第 3 项 | 保留（修订件改文档串） |
| 15 | `coarseClose_fineZero_eq_fineLeadPulse` | 第 5 项 | 保留（原草稿） |
| 16 | `proxy_macdSeq_dif_separates_on_same_coarseClose` | 第 5 项 | 保留（原草稿） |
| 17 | `proxy_macdSeq_hist_separates_on_same_coarseClose` | 第 5 项 | 保留（原草稿） |
| 18 | `proxy_fine_macd_ne_coarse_macd` | 第 5 项 | 追加（本轮独立核验通过） |

### 合稿 12 条见证清单（`Fm34Witnesses.lean`）

`segmentBase_not_zigzag_all_configs`、`raw_priceRuns_without_normalize_not_zigzag`、`klineOverlapBase_adjacent_spans_overlap`、`fourBases_empty_on_flat_inputs`、`fourBases_nonempty_alternating_witnesses`、`same_bars_nonempty_segment_vs_fractal_kline_levels`、`same_ticks_three_bases_three_levels`、`baseLevel_atMost_witness`、`fourBases_core_instantiation_witnesses`、`proxy_macdSeq_leadPulse_separates_k2_k5`、`proxy_macdSeq_sig1_hist_zero_boundary`、`proxy_macdSeq_single_impulse_cancels_dif_at_2_5`（全部原样保留）。

## 3. 观察

1. **文档串残留与文字预审清单（非阻断，本任务按要求未改文档串）：**
   - `Fm34Witnesses.lean:302` 的文档串仍写有「满足 `baseInterface_three_pow_rows_le` 全部前提」，但该桥接定理已在修订件中删除；后续文字预审或入库时应改指主干 `Chan.Proofs.LivenessBasics.three_pow_rows_le`。
   - `Fm34Stmts.lean:15-16` 的模块头文档串仍保留「以 `BaseInterface` 为前提的核心定理桥接」「跨基底级别名读数定义」，而相关四条桥接与 `baseLevelOfTower` 均已移出。
   - `Fm34Stmts.lean:72`（`priceDir_chain_of_strictPriceDir`）与 L82（`priceRuns_strictPriceDir`）的文档串仍留有「真实端价」字样；尤其 `priceRuns` 通过 `alternateRanges` 填充包络两端，并非真实首尾价，与修订件已改好的 `HasStrictPriceDir` 文档串不完全统一。
   - `Fm34Stmts.lean:222` 追加条文档串末句可在文字预审时收紧为「在主干代理实现的首值播种口径下，逐点相等形式的『把细周期 MACD 参数调大等于大周期图』不成立」，以与第 220 行及主干 `Fm84M14.refutePointwiseSignEquiv` 口径对齐。
2. **删去四条桥接后遗留的未用导入与节名：** `Fm34Stmts.lean` 第 6、8 行的 `public import Chan.Proofs.AltBasics`、`public import Chan.Proofs.LivenessBasics` 及第 24 行对应 `open` 在删去 `baseInterface_dir_eq_iff_parity` 和 `baseInterface_three_pow_rows_le` 后不再被任何声明使用（已通过 `Fm34Stmts_minImports.lean` 实测确认去掉后仍正常过检，`logs/min_imports_check.log`）；第 148 行 `section Item3CoreBridgeAndInstances` 仍含 `CoreBridge`。均不影响类型检查与冻结，入库证明阶段可一并清理。
3. **非首值播种下一般命题的真假辨析：** 反例先行指出 `atZero` 与 `priorState` 下 `(fineZero, fineLeadPulse k)` 在时刻 `k - 1` 存在不分离参数组（226 / 900 与 1 / 900），这是该对路径在 `t = 0` 触发播种差异的结果。数学上，若将脉冲放在第 2 根粗 K 线内部（`k ≤ t < 2k - 1`，避开 `t = 0`）并观察 `m = 1` 或 `m = 2`（在 `(2, 2, 5, 1)` 处 `m = 1` 虽发生一次 `2/9` 抵消，但 `m = 2` 因快慢衰减因子不同不再抵消），则任意播种细周期参数 `p : MacdParams` 的版本同样成立。因此首值播种限制只是为了直接复用前两条陈述的 `(fineZero, fineLeadPulse k)` 路径，而非非首值播种存在反例。
4. **`levelOfTower` 的宇宙层级差异：** 被移出的 `baseLevelOfTower` 对 `P : Type u` 宇宙多态，而 `Fm34Witnesses.lean:63` 的 `levelOfTower` 特化为 `P : Type` 与 `BlockRule.{0}`。第 4 项仅要求具体见证（使用 `Int : Type`），特化版已完全够用。

## 4. 交付文件 SHA-256 与产出清单

| 文件 | 路径 | SHA-256 |
|---|---|---|
| `Fm34Stmts.lean` | `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm34/Fm34Stmts.lean` | `29aa99d565cabe20ccffa657cfd495197d509a55eb4e85573b1bf2029770d9e9` |
| `Fm34Witnesses.lean` | `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm34/Fm34Witnesses.lean` | `27af09e04ac5ba48106ef32a4b612c66c64961387918a1e5a9cfd9bdf8d339a4` |

配套脚本与日志：

- `inputs/`：`REV-FM-34.md`、`issue-2709.json`、`Fm34Stmts.revised.lean`、`Fm34Stmts.draft.lean`、`Fm34Witnesses.draft.lean`、`cex-REPORT.md`、`draft-REPORT.md`
- `scripts/`：`fetch_inputs.sh`、`setup_workspace.sh`、`build_deps.sh`、`run_lean_checks.sh`、`verify_macd_small_model.py`、`check_forbidden.py`、`k0_and_derivation_check.lean`
- `logs/`：`draft_vs_revised.diff`、`build_deps.log`、`check_forbidden.log`、`typecheck_stmts.log`、`typecheck_witnesses.log`、`witnesses_axioms.log`、`trivial_probes.log`、`indep_verify.log`、`min_imports_check.log`、`verify_macd_small_model.log`、`k0_and_derivation_check.log`
