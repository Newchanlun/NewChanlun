# FM-22（#2667）M7 默认九段进位规则陈述起草报告

- 目标票：`Newchanlun/NewChanlun#2667`（FM-22，M7 `Chan/Defs/Level/CarryNine` 默认九段进位规则）
- 主干基线：`93e86d558563463f1765b880ae1eb91b454ee6b6`
- 任务书：`pack/w4-stmts/briefs/DRAFT-FM-22.md`（提交 `568cfe455f9fe200c828469bcff4989b3d5a9b6d`，SHA-256 `7ec78f82678eebc11c8e7f9237f7e93316ded9ce6afc0d1e1c907319e52d3614`）
- 性质声明：本报告附带的 `Fm22Stmts.lean` 是待反例先行检验、冻结与后续证明的目标陈述，不是已证事实；`Fm22Witnesses.lean` 是经内核 `decide +kernel` 验证的具体见证与分离反例。

## 1. 两份交付文件的 SHA-256 与检查摘要

| 文件 | 命名空间 | 定理数 | 辅助定义数 | `sorry` 数 | SHA-256 | `lake env lean` |
|---|---|---:|---:|---:|---|---|
| `Fm22Stmts.lean` | `Chan.Proofs.CarryNineBasics` | 12 | 3 | 12 | `e4bd960c50a37c774b2a58c53f17d6b97398edf95117ca96cd0bc83e7f524394` | 退出码 0（仅 `sorry` 警告） |
| `Fm22Witnesses.lean` | `ChanTest.CarryNineWitnesses` | 8 | 9 | 0 | `092caeb91f69ffcfeab6effcab121ef537a3cb560c0b56ce9604c0595935f63e` | 退出码 0（零警告） |

- 禁用构造检查（`audit_deliverables.py`）：两份文件均无 `native_decide`、`axiom`、`unsafe`、`implemented_by`、局部 `set_option`、`#eval`、`extern`、`partial`，且无课行号引用与缠论原文摘句。
- 命名冲突检查：两份文件的 32 个公开声明与主干基线 `Chan/`、`ChanTest/` 零全名冲突、零短名重叠。
- 见证公理检查（`check_axioms.log`）：`Fm22Witnesses.lean` 的 8 条见证定理全部只依赖标准公理 `[propext]` 或 `[propext, Quot.sound]`，无 `sorryAx` 与 `Lean.ofReduceBool`。
- 前提非空检查（`check_premises.lean` / `check_premises.log`）：`Fm22Stmts.lean` 中 5 组带前提的陈述均有经 `lake env lean` 通过的满足全部前提的具体实例（退出码 0，零警告）。

## 2. 票面待证清单逐项对照表（基线 `93e86d558563463f1765b880ae1eb91b454ee6b6`）

| 票面项 | 拆分内容 | 主干状态 | 主干已有声明（全限定名、文件与行号、覆盖分析） | 本次产出 |
|---|---|---|---|---|
| 1 | 默认规则满足五条接口律（边界合约、成核要求、序嵌入不变、镜像对偶不变、已确认前缀稳定） | 已有（完全覆盖） | `Chan.Proofs.InterfaceLaws.carryNine_contracts`（`Chan/Proofs/InterfaceLaws.lean:1352`）、`carryNine_seeded`（`:1375`）、`carryNine_orderInvariant`（`:1402`）、`carryNine_mirrorInvariant`（`:1407`）、`carryNine_stable`（`:1481`）、`carryNine_interfaceLaws`（`:1667`，任意 `CarryNineParams` 与宇宙 `u`）、`carryNine_default_interfaceLaws`（`:1676`）。陈述直接展开为 `Chan.Defs.Level.InterfaceLaws` 全称契约（任意段列、不要求交替），完全覆盖。 | 不重写陈述，直接引用主干。 |
| 2 | 块内连续延伸界（默认档 9、独立进入段档 10） | 缺 | 主干仅在 `Chan/Proofs/CleanSplitLaws.lean:555` 有 `Chan.Proofs.CleanSplit.cleanSplit_carryBounded9`、在 `Chan/Proofs/SameLevelSearchLead.lean:462` 有 `sameLevelSearchLead_carryBounded3`，对 `carryNineRule` 尚无 `CarryBoundedProp` 定理。 | 新陈述 2 条：`carryNine_carryBounded`、`carryNine_default_carryBounded`；见证 3 条：`default_carryBound_tight_at_9`、`requireEntry_carryBound_tight_at_10`、`default_blockLength_exceeds_9_with_lead`。 |
| 3a | 离线扫描器 `firstBreakOrExpand?` 在 `requireThird = true` 档与最大延伸枢 `departureIndex?` 同输入同输出 | 缺（主干有相关但不覆盖） | 主干已有 `Chan.Proofs.Fm10bExpandBranch.firstBreakOrExpandB_eq_scanHitB`（`Chan/Proofs/Fm10bExpandBranch.lean:349`，桥接结构化扫描）、`Chan.Proofs.ScanLoopTight.firstBreakOrExpandTight?_eq_firstBreakOrExpand?`（`Chan/Proofs/ScanLoopTight.lean:367`，外层循环收紧到 `[z.stop - 1, z.stop]`）、`Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff`（`Chan/Proofs/CenterBasics.lean:466`）与 `departureIndex?_up_down_exclusive`（`:550`）。但主干没有直接把 `firstBreakOrExpand? xs seed true` 与最大延伸枢的 `z.departureIndex? .up xs <|> z.departureIndex? .down xs` 建立逐值等式的定理。 | 新陈述 1 条：`firstBreakOrExpand_true_eq_departureIndex`。 |
| 3b | 在线扫描器 `firstOnlineBreakOrExpand?` 在 `requireThird = true` 档与 `departureIndex?` 的关系 | 缺（主干仅证前缀单调与循环收紧） | 主干已有 `Chan.Proofs.Fm10bExpandBranch.prop4_B`（`Fm10bExpandBranch.lean:845`，在线不反悔）与 `Chan.Proofs.ScanLoopTight.firstOnlineBreakOrExpandTight?_eq_firstOnlineBreakOrExpand?`（`ScanLoopTight.lean:374`），未证在线 T 档与 `departureIndex?` 的切点一致及第二分量恒为 `false`。 | 新陈述 1 条：`firstOnlineBreakOrExpand_true_eq_departureIndex`；分离见证 1 条：`scanner_online_vs_offline_hasExp_sep`。 |
| 3c | 扫描器 `requireThird = false` 档何时与 `requireThird = true` / `departureIndex?` 一致 | 已有部分（缺直接等式） | 主干 `Chan.Proofs.Fm10bExpandBranch.expandB_unreachable_on_zigzag`（`Fm10bExpandBranch.lean:664`）证在 `Alternating xs ∧ Joined xs` 下 `scanHitB?` 不走 `.viaExpand`；`not_prop3_B`（`:1162`）在一般段列 `ceAll_P3P7` 上证伪一般段列的同锚性；`Chan.Audit.Separation.Fm80UpperScan.oldScannerOutsideCandidates`（`Fm80UpperScan.lean:55`）仅对比旧无门控 S0 与现行扫描器。缺少直接以 `Chan.Defs.Alt.Zigzag` 为前提连接 `firstBreakOrExpand? _ _ false` 与 `firstBreakOrExpand? _ _ true` 的定理。 | 新陈述 1 条：`firstBreakOrExpand_false_eq_true_of_zigzag`；分离见证 1 条：`scanner_nonAlt_false_vs_true_sep`。 |
| 4 | 途径二成立蕴含存在正式第三类事件，且两枢按 `zZone` 为扩展关系 | 缺 | 主干仅有前缀与保序/对偶引理（`Chan/Proofs/InterfaceLaws.lean:293, 738, 1264`）以及与九段窗互斥引理（`Chan/Proofs/CleanSplitLaws.lean:33`、`CleanSplitRelations.lean:304`）；无定理把 `earlyTimingPullback xs seed j = true` 展开为原序列 `xs` 上的正式第三类事件 `z.thirdAt d xs k = true` 与按 `zZone` 的扩展关系，也无默认规则升级分流定理。 | 新陈述 2 条：`earlyTimingPullback_implies_third_and_zZone_expansion`、`carryNine_upgrade_cases`；正例见证 1 条：`pullback_witness_third_and_zZone`。 |
| 5 | 标准上涨折线不判升级 | 缺 | 主干未见针对标准上涨折线（如 `10->6->9->7->20->16->19->17` 或参数化七段标准两枢上涨折线）的 `earlyTimingPullback = false`、`carryClass ≠ some 1` 及 `zone` vs `zZone` 分离定理；`Chan/Audit/Separation/Fm80Centers.lean:27` 的 `fullHullVsZ` 仅是下跌方向 `[0,10,2,8,-10,-6,-8,-6]` 的全包络与 `zZone` 读数对照，未涉 `carryNineRule` 与 `earlyTimingPullback`。 | 新陈述 2 条：`standardUp_not_upgrade`、`standardUp_zZone_separated_and_default_ordinary`；经典判例见证 1 条：`standardUp_example_not_upgrade_and_uptrend`。 |
| 6 | 九段进位区间内核判例（目标 `[4015, 4122]`） | 形状未定（缺仓内出处数据） | `formal_math/sources/cases/fm60a/inventory/cases.jsonl` 与 `classification.jsonl`（`FM60A-017` 至 `FM60A-021`）及 `author-statements/kernel-cases.jsonl` 均明确登记 2007 年 5 月 30 日至 31 日上证 1 分钟 OHLC 行情与原配图 0 至 10 线段逐段价格仓内缺失（`data_status: "仓内没有"`、`status: "依赖图片"`）；`FM60A-038.csv` 仅是日线；原文 `docs/chanlun/text/blog/056-第56课.md` 与 `057-第57课.md` 仅出现 4087、4122、4077、4015 四个点位，不含全部 9 或 10 个线段的端点坐标。 | 登记为未决，不写陈述，不用手编数据顶替。 |
| 7 | 默认规则是否满足规则级唯一占优（`Chan.Defs.Level.DeterministicRule`） | 已有（完全覆盖） | `Chan.Proofs.CanonicalTower.carry_det_param`（`Chan/Proofs/CanonicalTowerExistence.lean:174`）对全部 `p : CarryNineParams` 与宇宙 `u` 证明 `DeterministicRule (carryNineRule p)`；`Chan.Proofs.CanonicalTower.carry_det`（`:206`）直接证明 `DeterministicRule (carryNineRule CarryNineParams.default)`。另 `localCanonical_carry_param_unique`（`:222`）、`localCanonical_carry_default_unique`（`:227`）、`canonicalUniqueSpec_carry_default`（`:298`）与 `closed_unique_carry`（`:346`）已给出存在唯一规范塔。 | 不重写一般陈述，直接引用主干；附 1 条破并列见证 `default_multiple_upgrades_ranked_uniquely` 展示多升级候选时 `score = 2` 唯一胜出。 |
| 8 | 塔的移位：默认规则满足 `DepthShiftRank (carryNineRule p) (carryNineRule p) k`，从而 FM-21 重起定理无条件可用 | 缺 | 主干 `Chan/Proofs/LevelTowerBasics.lean:25` 定义 `DepthShiftRank`、`:31` 定义 `DepthShiftAgreement`、`:980` 证明 `local_canonical_restart_cuts_iff`；#2649（FM-21）结论对账明确将 `CarryNine` 规则族的 `DepthShiftRank` / `DepthShiftAgreement` 全称分类转交 FM-22。 | 新陈述 3 条：`carryNine_depthShiftAgreement`、`carryNine_depthShiftRank`、`carryNine_local_canonical_restart_cuts_iff`。 |
| 9 | 「连接段最完美」的第二准则 | 形状未定（登记为开放项） | `Chan/Defs/Level/Canonical.lean:57-91` 仅定义抽象偏好接口 `GlobalPref`、`GlobalPrefLaws`、`IsGlobalCanonical`、`IsGlobalCanonicalBy`，主干无第二准则的具体定义。票面已明写总计划第 5.2 节允许未形式化不阻塞关票，本票登记为开放项。 | 登记为开放项，不写陈述。 |

## 3. 新陈述清单、完整签名与实算依据

以下 12 条新陈述全部位于 `Fm22Stmts.lean` 的 `Chan.Proofs.CarryNineBasics` 命名空间（辅助定义：`segFromPair`、`polySegs`、`StandardUpPrices`）。实算脚本见任务目录 `explore_fm22.py`、`explore_fm22_extra.py` 及日志 `explore_fm22.log`、`explore_fm22_extra.log`。

### 3.1 第 2 项：块内连续延伸界

1. **`Chan.Proofs.CarryNineBasics.carryNine_carryBounded`**
   ```lean
   theorem carryNine_carryBounded (p : CarryNineParams) :
       CarryBoundedProp (carryNineRule.{u} p) p.carryBound
   ```
2. **`Chan.Proofs.CarryNineBasics.carryNine_default_carryBounded`**
   ```lean
   theorem carryNine_default_carryBounded :
       CarryBoundedProp (carryNineRule.{u} CarryNineParams.default) 9
   ```
- **写前实算结果**：在全部 8 组 `CarryNineParams` 上抽检 15,000 个混合样本（交替共端折线与一般非交替带跳空段列，长 3 至 15，共 120,000 次检验），`CarryBounded (carryNineRule p) p.carryBound` 违例数为 0。同时观测到默认档在 `flat9Segs` 上达到延伸 9（界 8 失败），独立进入段档在 `flat10Segs` 上达到延伸 10（界 9 失败），默认档在带前导段或途径二时总块长可达 10 至 14（`BlockLengthBounded` 界 9 失败）。

### 3.2 第 3 项：扫描器与 `departureIndex?` 一致

3. **`Chan.Proofs.CarryNineBasics.firstBreakOrExpand_true_eq_departureIndex`**
   ```lean
   theorem firstBreakOrExpand_true_eq_departureIndex {P : Type} [LinearOrder P]
       (xs : List (Seg P)) (seed : Nat) :
       firstBreakOrExpand? xs seed true =
         (Center.window? xs seed (seed + extRun xs seed)).bind fun z =>
           (z.departureIndex? .up xs <|> z.departureIndex? .down xs).map fun k =>
             (z.stop, hasExpansionAfter xs z k)
   ```
4. **`Chan.Proofs.CarryNineBasics.firstOnlineBreakOrExpand_true_eq_departureIndex`**
   ```lean
   theorem firstOnlineBreakOrExpand_true_eq_departureIndex {P : Type} [LinearOrder P]
       (xs : List (Seg P)) (seed : Nat) :
       firstOnlineBreakOrExpand? xs seed true =
         (Center.window? xs seed (seed + extRun xs seed)).bind fun z =>
           (z.departureIndex? .up xs <|> z.departureIndex? .down xs).map fun _ =>
             (z.stop, false)
   ```
5. **`Chan.Proofs.CarryNineBasics.firstBreakOrExpand_false_eq_true_of_zigzag`**
   ```lean
   theorem firstBreakOrExpand_false_eq_true_of_zigzag {P : Type} [LinearOrder P]
       (z : Zigzag P) (seed : Nat) :
       firstBreakOrExpand? z.val.items seed false =
         firstBreakOrExpand? z.val.items seed true
   ```
- **写前实算结果**：
  - 完整复现裁定书 `evidence/2296-ruling-r2/w2-2296-ruling-r2.md`（第 92、410、427 行）的 109,225 条端点相接路径（价位 0 至 4、长度 0 至 7 段，相邻点不等）：`firstBreakOrExpand? xs 0 true` 命中 20,140 条，与右端公式逐分量失配 0 条；`firstOnlineBreakOrExpand? xs 0 true` 切点与离线 T 档失配 0 条，完整二元组分离 4,970 条（因在线版一到前缀长度 `k + 2` 即命中，后缀仅剩 1 段无法成核，`hasExp` 恒为 `false`）；17,963 条严格交替共端路径中 F 档与 T 档失配 0 条（命中 2,030 条）；非交替共端路径中 F 档与 T 档失配 3,072 条（首例 `[0, 1, 0, 2, 3, 0, 2, 3]`）。
  - 一般非交替非共端随机段列 50,000 条（含随机 `seed`）：离线 T 档命中 1,574 次，与右端公式失配 0 次；另 30,000 条一般段列对拍在线 T 档完整公式（第二分量恒 `false`），命中 943 次，失配 0 次。
- **前提实例**：`Fm22PremiseCheck.zigzagInstance`（7 段严格交替共端折线 `[0, 3, 2, 3, 0, 1, 0, 1]`）。

### 3.3 第 4 项：途径二蕴含正式第三类事件与按 `zZone` 扩展

6. **`Chan.Proofs.CarryNineBasics.earlyTimingPullback_implies_third_and_zZone_expansion`**
   ```lean
   theorem earlyTimingPullback_implies_third_and_zZone_expansion {P : Type u} [LinearOrder P]
       {xs : List (Seg P)} {seed j : Nat}
       (h : earlyTimingPullback xs seed j = true) :
       j ≤ xs.length ∧
       ∃ (z next : Center P) (d : Dir) (k n : Nat),
         Center.window? xs seed z.stop = some z ∧
         z.cover.length ≤ 9 ∧
         z.thirdAt d xs k = true ∧
         firstSeedFrom xs (k + 1) = some n ∧
         Center.window? xs n j = some next ∧
         next.cover.length ≤ 9 ∧
         (relPos z.zZone next.zZone = .expansionUp ∨ relPos z.zZone next.zZone = .expansionDown)
   ```
7. **`Chan.Proofs.CarryNineBasics.carryNine_upgrade_cases`**
   ```lean
   theorem carryNine_upgrade_cases {P : Type u} [LinearOrder P]
       (p : CarryNineParams) {xs : List (Seg P)} {past : List Nat} {i j : Nat}
       (h : carryClass p xs past i j = some 1) :
       ∃ seed, carrySeed? p xs (carryStart p i) = some seed ∧
         ((j = seed + 9 ∧ (Center.window? xs seed (seed + 9)).isSome = true ∧ nineAt xs seed = true) ∨
          (earlyTimingPullback xs seed j = true ∧ blockExtWithin p.carryBound (xs.extract i j) = true))
   ```
- **写前实算结果**：50,000 条随机一般段列抽检（含 `j > xs.length`），`earlyTimingPullback` 命中 195 次，其中 `j > xs.length` 违例 0 次、原序列 `xs` 上 `z.thirdAt d xs k = true` 违例 0 次、原序列 `xs` 上 `firstSeedFrom xs (k + 1) = some n` 违例 0 次。另 30,000 次默认规则升级分流抽检，命中 1,738 次（途径一 572 次、途径二 1,166 次、重叠 0 次、违例 0 次）。
- **前提实例**：`Fm22PremiseCheck.premise_earlyTimingPullback`、`premise_carryNine_upgrade_nine`、`premise_carryNine_upgrade_pullback`。

### 3.4 第 5 项：标准上涨折线不判升级

8. **`Chan.Proofs.CarryNineBasics.standardUp_not_upgrade`**
   ```lean
   theorem standardUp_not_upgrade {P : Type u} [LinearOrder P]
       {p0 p1 p2 p3 p4 p5 p6 p7 : P}
       (h : StandardUpPrices p0 p1 p2 p3 p4 p5 p6 p7)
       (p : CarryNineParams) (past : List Nat) (j : Nat) :
       let xs := polySegs [p0, p1, p2, p3, p4, p5, p6, p7]
       earlyTimingPullback xs 0 j = false ∧
       carryClass p xs past 0 j ≠ some 1
   ```
9. **`Chan.Proofs.CarryNineBasics.standardUp_zZone_separated_and_default_ordinary`**
   ```lean
   theorem standardUp_zZone_separated_and_default_ordinary {P : Type u} [LinearOrder P]
       {p0 p1 p2 p3 p4 p5 p6 p7 : P}
       (h : StandardUpPrices p0 p1 p2 p3 p4 p5 p6 p7) (past : List Nat) :
       let xs := polySegs [p0, p1, p2, p3, p4, p5, p6, p7]
       (∃ z1 z2 : Center P,
         Center.window? xs 0 4 = some z1 ∧
         Center.window? xs 4 7 = some z2 ∧
         relPos z1.zone z2.zone = .expansionUp ∧
         relPos z1.zZone z2.zZone = .separatedUp ∧
         expandsWith z1 z2 = false) ∧
       (∀ j, carryClass CarryNineParams.default xs past 0 j = if j == 4 then some 0 else none)
   ```
- **写前实算结果**：在价位 0 至 7 上全量穷举所有满足 `StandardUpPrices` 的 8 元组，共 1,890 条七段折线，其中 `relPos z1.zone z2.zone ≠ .expansionUp` 为 0 条、`relPos z1.zZone z2.zZone ≠ .separatedUp` 为 0 条、`earlyTimingPullback xs 0 j = true` 为 0 条、全部 8 组 `CarryNineParams` 下 `carryClass p xs past 0 j = some 1` 为 0 条、默认规则 `carryClass ≠ (if j == 4 then some 0 else none)` 为 0 条。
- **前提实例**：`Fm22PremiseCheck.premise_standardUpPrices`（对应经典例 `10->6->9->7->20->16->19->17`）。

### 3.5 第 8 项：塔的移位

10. **`Chan.Proofs.CarryNineBasics.carryNine_depthShiftAgreement`**
    ```lean
    theorem carryNine_depthShiftAgreement (p : CarryNineParams) (k : Nat) :
        DepthShiftAgreement (carryNineRule.{u} p) (carryNineRule.{u} p) k
    ```
11. **`Chan.Proofs.CarryNineBasics.carryNine_depthShiftRank`**
    ```lean
    theorem carryNine_depthShiftRank (p : CarryNineParams) (k : Nat) :
        DepthShiftRank (carryNineRule.{u} p) (carryNineRule.{u} p) k
    ```
12. **`Chan.Proofs.CarryNineBasics.carryNine_local_canonical_restart_cuts_iff`**
    ```lean
    theorem carryNine_local_canonical_restart_cuts_iff {P : Type u} [LinearOrder P]
        (p : CarryNineParams) {dir : CoarseDirPolicy} {base : AltSeq P}
        (t : LevelTower (carryNineRule.{u} p) dir base) (hc : IsLocalCanonical t = true)
        {k : Nat} {lower : List (Stage P × List Nat)} {st : Stage P}
        (hprefix : realize dir (Stage.bottom base) (t.cuts.take k) = some (lower, st))
        (hk : k ≤ t.cuts.length) (rows : List (List Nat)) :
        Run (carryNineRule.{u} p) dir 0 st rows ↔ rows = t.cuts.drop k
    ```
- **写前实查结果**：直读 `Chan/Defs/Level/CarryNine.lean:181-186`，`carryNineRule p` 的 `rank` 与 `confirmed` 第一个深度参数均写为下划线 `_`，全部 8 组 `CarryNineParams` 均不读取层深，`DepthShiftAgreement` 与 `DepthShiftRank` 对所有 `p` 与 `k` 均以定义相等成立。
- **前提实例**：`Fm22PremiseCheck.premise_carryNine_restart`（9 段平震基底 `flat9Base` 上切点为 `[[0, 9]]` 的非空局部规范塔，`k = 1`）。

## 4. 具体见证清单（`Fm22Witnesses.lean`，共 8 条，零 `sorry`）

| 见证定理名（`ChanTest.CarryNineWitnesses`） | 对应票面项 | 作用 | 公理依赖 |
|---|---|---|---|
| `default_carryBound_tight_at_9` | 第 2 项 | 默认档在 9 段平震折线上单核延伸界 9 紧（界 8 失败） | `propext`, `Quot.sound` |
| `requireEntry_carryBound_tight_at_10` | 第 2 项 | 独立进入段档在 10 段平震折线上单核延伸界 10 紧（界 9 失败） | `propext`, `Quot.sound` |
| `default_blockLength_exceeds_9_with_lead` | 第 2 项 | 分离单核延伸界与总块长界：1 段前导加 9 段同核总长 10，满足 `CarryBounded 9` 但不满足 `BlockLengthBounded 9` | `propext`, `Quot.sound` |
| `scanner_online_vs_offline_hasExp_sep` | 第 3 项 | 分离离线与在线 T 档第二分量：同输入切点同为 4，离线 `hasExp = true` 而在线 `hasExp = false` | `propext` |
| `scanner_nonAlt_false_vs_true_sep` | 第 3 项 | 分离非交替路径上的 F 档与 T 档：T 档与 `departureIndex?` 为 `none` 而 F 档为 `some (3, true)` | `propext` |
| `pullback_witness_third_and_zZone` | 第 4 项 | 途径二正例见证：`earlyTimingPullback = true`、`carryScore = some 2`、正式三卖与 `zZone` 向下扩展 | `propext`, `Quot.sound` |
| `standardUp_example_not_upgrade_and_uptrend` | 第 5 项 | 经典例 `10->6->9->7->20->16->19->17` 全包络误判扩展、`zZone` 判上涨、默认规则不升级且 `classifyTrend = some .uptrend` | `propext`, `Quot.sound` |
| `default_multiple_upgrades_ranked_uniquely` | 第 7 项 | 默认档在 `multiUpgrade8Segs` 上同时出现 `j = 7`（`score = 2`）与 `j = 8`（`score = 1`），占优块尾唯一为 `[7]` | `propext`, `Quot.sound` |

## 5. 形状未定的项及缺失明细

1. **第 6 项（九段进位区间内核判例，目标数值 `[4015, 4122]`）**：
   - 缺失内容：2007 年 5 月 30 日至 31 日上证指数 1 分钟 OHLC 行情数据，或第 57 课原配图上 0 至 10 全部线段端点的仓内出处价格表。
   - 核查轨迹：查遍 `docs/chanlun/text/blog/056-第56课.md`、`057-第57课.md` 与 `formal_math/sources/cases/fm60a/`（`inventory/cases.jsonl`、`inventory/classification.jsonl`、`author-statements/kernel-cases.jsonl` 中的 `FM60A-017` 至 `FM60A-021`）。文字仅给出 4087、4122、4077、4015 四处点位，且清点表已记为「仓内没有」「依赖图片」，另指出 057:42 字面「10 个线段」与九项结合式 `12..910` 存在计数出入。依任务书规定登记为未决，未手编数据顶替。
2. **第 9 项（「连接段最完美」的第二准则）**：
   - 缺失内容：把「连接段最完美」具体化为满足 `Chan.Defs.Level.GlobalPrefLaws` 的偏好族 `onBase : AltSeq A → GlobalPref` 的受锁声明定义。依票面与总计划第 5.2 节登记为开放项，不阻塞关票。

## 6. 观察

1. **第 7 项主干已完全证毕**：票面待证清单沿用旧附录将「默认规则是否满足唯一占优」记作未知，但读取主干 `Chan/Proofs/CanonicalTowerExistence.lean:174, 206` 的真实陈述确认，`carry_det_param` 与 `carry_det` 已对全部参数档（含默认档）在任意宇宙 `u` 上完整证出 `Chan.Defs.Level.DeterministicRule (carryNineRule p)`（另在 160,000 次小模型抽检中复核 0 并列）。原因在于最早升级候选得 `some 2` 严格高于后续升级 `some 1` 与普通块 `some 0`，而无升级时普通块 `carryClass = some 0` 至多存在一个合法块尾。故不重复起草第 7 项一般陈述，仅附一条多升级候选破并列见证。
2. **第 3 项 109,225 条对拍基准出处与扫描器宇宙层级**：109,225 条基准位于 `evidence/2296-ruling-r2/w2-2296-ruling-r2.md`（第 92、410、427 行），即价位 0 至 4、长度 0 至 7 段的全部无连续等值端点相接路径（$5 \times (1 + 4 + 4^2 + \dots + 4^7) = 109,225$）。本地脚本全量重跑 0 失配，并查清两处重要边界：(a) 在线 T 档 `firstOnlineBreakOrExpand? xs seed true` 与离线 T 档切点完全相同，但第二分量 `hasExp` 恒为 `false`，与离线 T 档可分离；(b) 主干 `firstBreakOrExpand?` 与 `firstOnlineBreakOrExpand?` 在 `CarryNine.lean` 中的实际价格类型宇宙为 `Type 0`（受 `Option` 单子绑定推导约束，与 `ScanLoopTight.lean:32` 的说明一致），故第 3 项三条陈述均按 `{P : Type} [LinearOrder P]` 签名，与主干严格对齐。
3. **第 5 项一般陈述范围**：`w2-2296-ruling-r2.md` 第 130 行已记录全覆盖外缘在一般任意两枢上并非总误判，核心结论针对标准两枢上涨折线（离开段触核被纳入前枢覆盖、后枢从回试段起步）。本次用 `StandardUpPrices` 在任意线性序价格载体上刻画七段标准两枢上涨折线，既给出 `zone = .expansionUp` 与 `zZone = .separatedUp` 的系统性分离，又给出全部 8 组 `CarryNineParams` 均不判升级、默认规则唯一产出 `j = 4` 普通块。
4. **`#2293` 图正文 `Not yet specified` 第一条的裁定核查**：经核 `evidence/2320-fable-rulings/RULINGS.md`、#2296 评论与 `Chan/Defs/Level/CarryNine.lean:12-39`，三项取舍均已在 #2320 裁定三与 #2296 声明冻结中定案并落为 `CarryNineParams.default := ⟨.coreBroken, .afterNine, .mayIncludeFirst, true⟩`：(a) 块何时完成默认取 `.coreBroken`（九段前遇首个脱核段截块，满九段必截且由 `nineAt` 决定是否升级），`.seeded` 留作对照；(b) 九段进位后重启方式固定为 `.afterNine`（自 `seed + 9` 右开边界重启，不额外留进入段）；(c) 成核三项默认 `.mayIncludeFirst`（可含首段且 `searchLead = true`），`.requireEntry` 留作对照且延伸界放宽至 10。

## 7. 环境与磁盘读数（`df -h`）

宿主机（macOS，开工前读数见 `df_host.txt`）：
- `/`（`/dev/disk3s1s1`）：总 926Gi，可用 59Gi（`/System/Volumes/Data` 已用 823Gi，使用率 94%）
- `/Volumes/AgentStorage`（`/dev/disk7s1`）：总 931Gi，已用 905Gi，可用 26Gi（使用率 98%）
- `/Users/silencehan/OrbStack`：总 113Gi，已用 58Gi，可用 56Gi（使用率 51%）

OrbStack Linux（`ubuntu`，开工前读数见 `df_orb.txt`）：
- `/`（`/dev/vdb1`）：总 114G，已用 58G，可用 56G（使用率 51%）
- `/tmp`（`tmpfs`）：总 13G，可用 13G

说明：工作目录建于 OrbStack `/var/tmp/fm-pre-w4-draft-fm22/repo`（无 blob 稀疏克隆 `formal_math scripts`），以 `mount --bind` 加 `mount -o remount,ro,bind` 只读挂载金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`，全程零写入共享主检出、零修改金源、零重编 Mathlib。

## 8. 任务目录产出索引

- `Fm22Stmts.lean`：12 条一般陈述与 3 个辅助定义（`Chan.Proofs.CarryNineBasics`）
- `Fm22Witnesses.lean`：8 条内核见证与 9 个辅助定义（`ChanTest.CarryNineWitnesses`）
- `REPORT.md`：本报告
- `explore_fm22.py` / `explore_fm22.log`：109,225 路径全量对拍与随机一般段列实算脚本及日志
- `explore_fm22_extra.py` / `explore_fm22_extra.log`：边界复核与最简见证搜索脚本及日志
- `check_premises.lean` / `check_premises.log`：带前提陈述的非空实例检查草稿及日志
- `audit_deliverables.py` / `audit_deliverables.log`：命名冲突、禁用构造与 SHA-256 核查脚本及日志
- `check_stmts.log`、`check_witnesses.log`、`check_axioms.log`：类型检查与公理检查日志
- `df_host.txt`、`df_orb.txt`：磁盘检查记录
- `BRIEF.md`、辅助抓取记录（`issue_2667.json`、`issue_2293_body.md`、`issue_2296.txt`、`issue_2649.txt`、`w2-2296-plan-appendix.md`、`w2-2296-ruling-r2.md`、`rulings_2320.md` 等）
