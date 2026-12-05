# FM-noCapRule 上层语义前置研究报告（Issue #2477）

- 基线提交：`d30836a667445adfa75ea4193db4a38af032f03f`（与共享缓存 `/Volumes/AgentStorage/fm/tmp/2296-source-review-new4/work_NEW4/Chan/Defs` 全部 27 个文件逐字节一致）
- 工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2477-nocap/`
- 范围声明：本报告仅完成形式化可达性判定、离开位置分歧刻画、候选方案对照与旧教义既有裁定梳理，不对任何一条上层语义作裁定。

---

## 一、结论汇总（三处乘两层的可达性表）

说明：
1. `noCapRule` 在 `Chan/Defs/Level/NoCap.lean` 中仅读取 `firstOnlineBreakOrExpand?`（在线）或 `firstBreakOrExpand?`（离线）返回的 `Prod.fst`（截断点 `cutEnd`），丢弃 `Prod.snd`（`hasExp` 布尔标志）。
2. 因此下表严格区分两类事件：
   - **块闭合分支（`.viaExpand`）**：直接决定切块成败、切点位置 `cutEnd` 或在线触发时刻 `t`。
   - **仅标志位分支（`.viaThird` 的 `Prod.snd`）**：在在线模式中，定理 `online_viaThird_hasExp_false` 证明对任意段列 `xs : List (Seg P)` 恒有 `hit.hasExp = false`，故在线 `.viaThird` 标志位对三处行为全部不可达；仅离线 `firstBreakOrExpand?` 会产出 `.viaThird` 且 `hasExp = true`。
3. 行为 1 进一步区分为**严版**（跳过的 `[z.stop, z.stop + 3)` 是完整中间中枢，即 `firstSeedFrom pref (k + 1) = some n` 且 `z.stop + 3 ≤ n`，对应 `Prop1_ConsecutiveCenters` 反例）与**非严版**（`k = z.stop` 且 `CanSeedCenter pref z.stop = true`，`firstSeedFrom pref (k + 1) = some n` 跳过了起点 `z.stop`，但不要求 `z.stop + 3 ≤ n`，例如 `n = z.stop + 1`）。
4. 行为 2 进一步区分为 `pullbackDep? = none`（在线与离线均可触发）与 `pullbackDep? = some k₂` 且 `k₁ ≠ k₂`（仅离线可触发，由定理 `online_agrees_whenever_dep_some` 证明在线绝不抢占 `pullbackDep? = some`）。

### 1.1 总可达性矩阵

| 目标行为 | 分支与模式 | 第一层：任意 `List (Seg P)` | 第二层：`sameLevelRule 0` 第 1 层 | 第二层：`noCapRule` 第 1 层 | 第二层：`carryNineRule default` 第 1 层 |
|---|---|---|---|---|---|
| 行为 1（`k = z.stop` 时 `k + 1` 跳过起点 `z.stop` 成核，**严版** `z.stop + 3 ≤ n`） | `.viaExpand`（在线+离线，影响块闭合） | **可达**（`layer1_b1_strict_expand`） | **不可达（已证）**（`sl0_tower_level1_alt_seam` + `prop1_strict_of_alt_seam`） | **可达**（`wit_NC_b1_strict_exp_*`，44 段） | **可达**（`wit_C9_b1_strict_exp_*`，49 段） |
| 行为 1（**非严版** `CanSeedCenter z.stop` 且跳过 `z.stop`，`n = z.stop + 1`） | `.viaExpand`（在线+离线，影响块闭合） | **可达**（同上强版蕴含） | **可达**（`wit_SL0_b1_exp_*`，21 段最短） | **可达**（`wit_NC_b1_any_b2_*`，39 段；含严版） | **可达**（`wit_C9_b1_strict_exp_*` 强版蕴含） |
| 行为 1（仅标志位，**严版** `z.stop + 3 ≤ n`） | `.viaThird` 离线（仅 `Prod.snd`） | **可达**（`layer1_b1_strict_third`） | **不可达（已证）**（`sl0_tower_level1_alt_seam` + `prop1_strict_of_alt_seam`） | **可达**（`wit_NC_b1_strict_third_*`，63 段） | **可达**（`wit_C9_b1_strict_third_*`，62 段） |
| 行为 1（仅标志位，**非严版** `n = z.stop + 1`） | `.viaThird` 离线（仅 `Prod.snd`） | **可达**（同上强版蕴含） | **可达**（`wit_SL0_b1_third_*`，21 段） | **可达**（`wit_NC_b1_strict_third_*` 强版蕴含） | **可达**（`wit_C9_b1_strict_third_*` 强版蕴含） |
| 行为 1（仅标志位，在线） | `.viaThird` 在线（仅 `Prod.snd`） | **不可达（已证）**（`online_viaThird_hasExp_false`） | **不可达（已证）** | **不可达（已证）** | **不可达（已证）** |
| 行为 2（离开位置分歧：`pullbackDep? = none` 而 `noCapDep = some k`） | `.viaExpand`（在线+离线，影响块闭合） | **可达**（`layer1_b2_dep_none`） | **可达**（`wit_SL0_b2_b3_exp_*` / `wit_SL0_b1_exp_*`，21 段最短） | **可达**（`wit_NC_b1_any_b2_*`，39 段；`wit_NC_b1_strict_exp_*`，44 段） | **可达**（`wit_C9_b3_exp_*`，46 段；`wit_C9_b1_strict_exp_*`，49 段） |
| 行为 2（离开位置分歧：`pullbackDep? = some k₂` 被抢占为 `some k₁`，`k₁ < k₂`） | `.viaExpand` 离线（影响离线切点） | **可达**（`layer1_b2_dep_some_offline`） | **可达**（`wit_SL0_b2_some_*`，21 段最短） | **可达**（`wit_NC_b2_some_*`，50 段） | **可达**（`wit_C9_b2_some_*`，46 段） |
| 行为 2（离开位置分歧：`pullbackDep? = some k₂`） | `.viaExpand` 在线 | **不可达（已证）**（`online_agrees_whenever_dep_some`） | **不可达（已证）** | **不可达（已证）** | **不可达（已证）** |
| 行为 3（`hasExpansionAfter` 不限同侧，仅异侧后枢扩展） | `.viaExpand`（在线+离线，影响块闭合） | **可达**（`layer1_b3_expand`） | **可达**（`wit_SL0_b2_b3_exp_*`，21 段最短） | **可达**（`wit_NC_b1_strict_exp_*`，44 段） | **可达**（`wit_C9_b3_exp_*`，46 段） |
| 行为 3（仅标志位，离线异侧后枢） | `.viaThird` 离线（仅 `Prod.snd`） | **可达**（`layer1_b3_third`） | **不可达（已证）**（`sl0_tower_level1_alt_seam` + `viaThird_sameSide_of_alt_seam`） | **可达**（`wit_NC_b3_third_*`，43 段） | **可达**（`wit_C9_b3_third_*`，44 段） |
| 行为 3（仅标志位，在线） | `.viaThird` 在线（仅 `Prod.snd`） | **不可达（已证）**（`online_viaThird_hasExp_false`） | **不可达（已证）** | **不可达（已证）** | **不可达（已证）** |

### 1.2 结构根因小结

1. **`sameLevelRule 0` 第 1 层为何阻断「严版行为 1」与「`.viaThird` 行为 3」**：因为第 0 层固定按步长 3 切块且每块可成中枢，由 `sl0_tower_level1_alt_seam` 证得第 1 层粗化段列 `ys` 恒保持 `Alternating ys ∧ SeamMonotone ys`（接缝单调：升段后接降段满足 `s₂.hi ≥ s₁.lo`，降段后接升段满足 `s₂.lo ≤ s₁.hi`）。由此 `no_two_consecutive_nonseed_of_alt_seam` 证得任意相邻两个三元组不可能同时不成核，进而 `firstSeedFrom ys (k + 1) = some n → n ≤ k + 2`（排除了 `z.stop + 3 ≤ n` 的严版跳过），且 `.viaThird` 情形下若存在扩展后枢必已同侧（`viaThird_sameSide_of_alt_seam`）。但 `SeamMonotone` 弱于 `Joined`，故单段越核后 `k = z.stop - 1` 或 `k = z.stop` 处的 `.viaExpand` 仍可达，因此非严版行为 1、行为 2、`.viaExpand` 行为 3 在 `sameLevelRule 0` 第 1 层全部可达。
2. **`noCapRule` 与 `carryNineRule default` 第 1 层为何全部可达**：第 0 层存在偶数长块（如 4 段、6 段、8 段），在 `CoarseDirPolicy.firstSegment` 策略下第 1 层段列同时打破 `Alternating` 与 `SeamMonotone`，因此三处行为（含严版行为 1、离线抢占型行为 2 以及离线 `.viaThird` 行为 3）在满足 `ValidDecomp = true ∧ IsLocalCanonical = true` 的规范塔第 1 层上全部可达，且全部给出 `decide +kernel` 内核见证。

---

## 二、每条定理与见证的陈述原文

以下逐字照抄 `/Volumes/AgentStorage/fm/tmp/fm-pre-2477-nocap/NEW4/ChanExplore/` 三个文件中的全部 82 条公开定理陈述（全部经 Lean 4.36.0 `-D warningAsError=true` 零警告编译通过，全部 82 条经 `AuditAxioms.lean` 核验仅依赖标准公理或无公理）。

### `NEW4/ChanExplore/NoCapUpperTheorems.lean`（26 条公开定理）

- 第 49 行：

```lean
theorem firstOnlineBreakOrExpandB_eq_onlineScanHitB (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpand? xs seed req =
      (onlineScanHitB? xs seed req).map (fun p => (p.2.cutEnd, p.2.hasExp))
```

- 第 245 行：

```lean
theorem thirdAt_dir_exclusive {z : Center P} {xs : List (Seg P)} {k₁ k₂ : Nat}
    (h1 : z.thirdAt .up xs k₁ = true) (h2 : z.thirdAt .down xs k₂ = true) : False
```

- 第 254 行：

```lean
theorem departureIndex?_eq_some_of_thirdAt {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (ht : z.thirdAt d xs k = true) :
    z.departureIndex? d xs = some k
```

- 第 278 行：

```lean
theorem thirdAt_of_departureIndex?_eq_some {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (hd : z.departureIndex? d xs = some k) :
    z.thirdAt d xs k = true
```

- 第 375 行：

```lean
theorem departureIndex_requires_maximal {xs : List (Seg P)} {seed j k : Nat} {z : Center P}
    (hw : Center.window? xs seed j = some z)
    (hdep : (z.departureIndex? .up xs <|> z.departureIndex? .down xs) = some k) :
    j = seed + extRun xs seed
```

- 第 478 行：

```lean
theorem viaThird_eq_pullbackDep {xs : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (h : scanHitB? xs seed req = some hit) (hb : hit.branch = .viaThird) :
    pullbackDep? xs seed = some hit.k
```

- 第 504 行：

```lean
theorem viaExpand_ne_pullbackDep {xs : List (Seg P)} {seed : Nat} {hit : ScanHit P}
    (h : scanHitB? xs seed false = some hit) (hb : hit.branch = .viaExpand) :
    pullbackDep? xs seed ≠ some hit.k
```

- 第 535 行：

```lean
theorem scanHitB?_isSome_of_pullbackDep {xs : List (Seg P)} {seed k : Nat} {req : Bool}
    (hdep : pullbackDep? xs seed = some k) :
    (scanHitB? xs seed req).isSome = true
```

- 第 576 行：

```lean
theorem offline_dep_ne_iff (xs : List (Seg P)) (seed : Nat) :
    noCapDepOffline? xs seed ≠ pullbackDep? xs seed ↔
      ∃ hit, scanHitB? xs seed false = some hit ∧ hit.branch = .viaExpand
```

- 第 726 行：

```lean
theorem online_viaThird_hasExp_false {xs : List (Seg P)} {seed t : Nat} {req : Bool}
    {hit : ScanHit P}
    (h : onlineScanHitB? xs seed req = some (t, hit)) (hb : hit.branch = .viaThird) :
    t = hit.k + 2 ∧ hit.hasExp = false
```

- 第 779 行：

```lean
theorem online_agrees_whenever_dep_some {xs : List (Seg P)} {seed k : Nat}
    (hdep : pullbackDep? xs seed = some k) :
    ∃ hit, onlineScanHitB? xs seed false = some (k + 2, hit) ∧
      hit.branch = .viaThird ∧ hit.k = k ∧ hit.hasExp = false
```

- 第 938 行：

```lean
theorem pullbackDep_of_online_viaThird {xs : List (Seg P)} {seed t : Nat} {req : Bool}
    {hit : ScanHit P}
    (h : onlineScanHitB? xs seed req = some (t, hit)) (hb : hit.branch = .viaThird) :
    pullbackDep? xs seed = some hit.k
```

- 第 994 行：

```lean
theorem online_dep_ne_iff_viaExpand (xs : List (Seg P)) (seed : Nat) :
    noCapDepOnline? xs seed ≠ pullbackDep? xs seed ↔
      ∃ t hit, onlineScanHitB? xs seed false = some (t, hit) ∧ hit.branch = .viaExpand
```

- 第 1026 行：

```lean
theorem online_dep_ne_iff (xs : List (Seg P)) (seed : Nat) :
    noCapDepOnline? xs seed ≠ pullbackDep? xs seed ↔
      pullbackDep? xs seed = none ∧ (noCapDepOnline? xs seed).isSome = true
```

- 第 1046 行：

```lean
theorem dep_eq_on_zigzag_offline {xs : List (Seg P)} {seed : Nat}
    (halt : Alternating xs) (hjoin : Joined xs) :
    noCapDepOffline? xs seed = pullbackDep? xs seed
```

- 第 1072 行：

```lean
theorem dep_eq_on_zigzag_online {xs : List (Seg P)} {seed : Nat}
    (halt : Alternating xs) (hjoin : Joined xs) :
    noCapDepOnline? xs seed = pullbackDep? xs seed
```

- 第 1087 行：

```lean
theorem viaExpand_min_length_seven {xs : List (Seg P)} {seed : Nat} {hit : ScanHit P}
    (h : scanHitB? xs seed false = some hit) (hb : hit.branch = .viaExpand) :
    7 ≤ xs.length
```

- 第 1116 行：

```lean
theorem seamMonotone_of_joined {xs : List (Seg P)} (hjoin : Joined xs) : SeamMonotone xs
```

- 第 1180 行：

```lean
theorem sl0_coarsen_alt_and_seamMonotone {base ys : List (Seg P)}
    (halt : Alternating base) (hjoin : Joined base)
    (hlen : ys.length * 3 ≤ base.length)
    (hblk : ∀ i, i < ys.length →
      Center.CanSeedCenter base (3 * i) = true ∧
      BlockRule.coarsen base (3 * i) (3 * i + 3) .firstSegment = ys[i]?) :
    Alternating ys ∧ SeamMonotone ys
```

- 第 1290 行：

```lean
theorem no_two_consecutive_nonseed_of_alt_seam {ys : List (Seg P)} {j : Nat}
    (halt : Alternating ys) (hseam : SeamMonotone ys) (hlen : j + 3 < ys.length)
    (h0 : Center.CanSeedCenter ys j = false) (h1 : Center.CanSeedCenter ys (j + 1) = false) :
    False
```

- 第 1400 行：

```lean
theorem firstSeedFrom_le_add_two_of_alt_seam {ys : List (Seg P)} {k n : Nat}
    (halt : Alternating ys) (hseam : SeamMonotone ys)
    (hfs : firstSeedFrom ys (k + 1) = some n) :
    n ≤ k + 2
```

- 第 1411 行：

```lean
theorem prop1_strict_of_alt_seam {ys : List (Seg P)} {seed n m : Nat} {req : Bool} {hit : ScanHit P}
    (halt : Alternating ys) (hseam : SeamMonotone ys)
    (h : scanHitB? ys seed req = some hit)
    (hfs : firstSeedFrom ys (hit.k + 1) = some n)
    (hm_ge : hit.z.stop ≤ m) (hm_le : m + 3 ≤ n) :
    (Center.window? ys m (m + 3)).isNone = true
```

- 第 1433 行：

```lean
theorem viaThird_sameSide_of_alt_seam {ys : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (halt : Alternating ys) (hseam : SeamMonotone ys)
    (h : scanHitB? ys seed req = some hit) (hb : hit.branch = .viaThird)
    (hexp : hit.hasExp = true) :
    hasSameSideExpansionAfter ys hit.z hit.side hit.k = true
```

- 第 1625 行：

```lean
theorem zigzag_hit_props {xs : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (halt : Alternating xs) (hjoin : Joined xs)
    (h : scanHitB? xs seed req = some hit) :
    hit.branch = .viaThird ∧ hit.k + 1 = hit.z.stop ∧
      (hit.hasExp = true → hasSameSideExpansionAfter xs hit.z hit.side hit.k = true)
```

- 第 1727 行：

```lean
theorem zigzag_alt_and_joined (z : Zigzag P) :
    Alternating z.val.items ∧ Joined z.val.items
```

- 第 1847 行：

```lean
theorem sl0_tower_level1_alt_seam {P : Type} [LinearOrder P] (sub : BlockRule.{0})
    (base : Zigzag P) (t : LevelTower (sameLevelRule 0 sub) .firstSegment base.toAltSeq)
    (hvalid : ValidDecomp t = true)
    {st0 top : Stage P} {cuts0 : List Nat} {rest : List (Stage P × List Nat)}
    (hstages : t.stages? = some ((st0, cuts0) :: rest, top)) :
    let ys := match rest with | [] => top.items | (st1, _) :: _ => st1.items
    Alternating ys ∧ SeamMonotone ys
```


### `NEW4/ChanExplore/NoCapUpperCandidates.lean`（10 条公开定理）

- 第 108 行：

```lean
theorem hasExpFrom_false_eq (xs : List (Seg P)) (z : Center P) (side : Dir) (k : Nat) :
    hasExpFrom false xs z side (k + 1) = hasExpansionAfter xs z k
```

- 第 111 行：

```lean
theorem hasExpFrom_true_eq (xs : List (Seg P)) (z : Center P) (side : Dir) (k : Nat) :
    hasExpFrom true xs z side (k + 1) = hasSameSideExpansionAfter xs z side k
```

- 第 115 行：

```lean
theorem candBaseline_eq_scanHitB (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    candBaseline xs seed req = scanHitB? xs seed req
```

- 第 131 行：

```lean
theorem candBaseline_online_eq (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    onlineScanHitCand? .afterK .current false xs seed req = onlineScanHitB? xs seed req
```

- 第 346 行：

```lean
theorem cand_eq_scanHitB_on_zigzag (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed : Nat} {req : Bool}
    (halt : Alternating xs) (hjoin : Joined xs) :
    scanHitCand? sp cp sameSide xs seed req = scanHitB? xs seed req
```

- 第 568 行：

```lean
theorem cand_online_eq_on_zigzag (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed : Nat} {req : Bool}
    (halt : Alternating xs) (hjoin : Joined xs) :
    onlineScanHitCand? sp cp sameSide xs seed req = onlineScanHitB? xs seed req
```

- 第 597 行：

```lean
theorem cand_fromStop_no_skip_center (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed n m : Nat} {req : Bool} {hit : ScanHit P}
    (_h : scanHitCand? .fromStop cp sameSide xs seed req = some hit)
    (hfs : firstSeedFrom xs hit.z.stop = some n)
    (hm_ge : hit.z.stop ≤ m) (hm_lt : m < n) :
    (Center.window? xs m (m + 3)).isNone = true
```

- 第 625 行：

```lean
theorem cand_requireThird_no_expand (sp : ExpStartPolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (h : scanHitCand? sp .requireThird sameSide xs seed req = some hit) :
    hit.branch = .viaThird
```

- 第 648 行：

```lean
theorem cand_sameSide_prop7 (cp : ClosurePolicy)
    {xs : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (h : scanHitCand? .afterK cp true xs seed req = some hit)
    (hbr : hit.branch = .viaExpand) :
    hasSameSideExpansionAfter xs hit.z hit.side hit.k = true
```

- 第 703 行：

```lean
theorem cand_online_monotone (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    Prop4_OnlineMonotone (fun xs seed req => firstOnlineBreakOrExpandCand? sp cp sameSide xs seed req)
```


### `NEW4/ChanExplore/NoCapUpperWitnesses.lean`（46 条公开定理）

- 第 106 行：

```lean
theorem layer1_b1_strict_expand :
    (scanHitB? ceAB_P1_joined 0 false).any (fun h =>
      h.branch == .viaExpand && h.k == h.z.stop &&
      Center.CanSeedCenter ceAB_P1_joined h.z.stop &&
      firstSeedFrom ceAB_P1_joined (h.k + 1) == some 7 &&
      decide (h.z.stop + 3 ≤ 7)) = true
```

- 第 120 行：

```lean
theorem layer1_b1_strict_third :
    (scanHitB? wL1_b1_third 0 false).any (fun h =>
      h.branch == .viaThird && h.hasExp && h.k == h.z.stop &&
      Center.CanSeedCenter wL1_b1_third h.z.stop &&
      firstSeedFrom wL1_b1_third (h.k + 1) == some 6 &&
      decide (h.z.stop + 3 ≤ 6)) = true
```

- 第 129 行：

```lean
theorem layer1_b2_dep_none :
    noCapDepOffline? ceAll_P3P7 0 = some 3 ∧
    noCapDepOnline? ceAll_P3P7 0 = some 3 ∧
    pullbackDep? ceAll_P3P7 0 = none
```

- 第 140 行：

```lean
theorem layer1_b2_dep_some_offline :
    noCapDepOffline? wL1_b2_some 0 = some 3 ∧
    pullbackDep? wL1_b2_some 0 = some 4 ∧
    noCapDepOnline? wL1_b2_some 0 = some 4
```

- 第 147 行：

```lean
theorem layer1_b3_expand :
    (scanHitB? ceAll_P3P7 0 false).any (fun h =>
      h.branch == .viaExpand && h.hasExp &&
      !hasSameSideExpansionAfter ceAll_P3P7 h.z h.side h.k) = true
```

- 第 158 行：

```lean
theorem layer1_b3_third :
    (scanHitB? wL1_b3_third 0 false).any (fun h =>
      h.branch == .viaThird && h.hasExp &&
      !hasSameSideExpansionAfter wL1_b3_third h.z h.side h.k) = true
```

- 第 181 行：

```lean
theorem wit_SL0_b1_exp_canonical :
    ValidDecomp tower_SL0_b1_exp = true ∧ IsLocalCanonical tower_SL0_b1_exp = true
```

- 第 185 行：

```lean
theorem wit_SL0_b1_exp_behavior :
    (level1Of tower_SL0_b1_exp).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (onlineScanHitB? ys 0 false).any (fun p =>
        let pref := ys.take p.1
        p.1 == 7 && p.2.branch == .viaExpand && p.2.k == 3 && p.2.z.stop == 3 &&
        Center.CanSeedCenter pref 3 && firstSeedFrom pref 4 == some 4) &&
      pullbackDep? ys 0 == none) = true
```

- 第 195 行：

```lean
theorem wit_SL0_b1_exp_cands :
    (level1Of tower_SL0_b1_exp).map (fun ys =>
      (evalAllCandidatesOffline ys 0, evalAllCandidatesOnline ys 0)) =
    some (
      [ some (3, 3, true, true), some (3, 3, true, true), some (3, 3, true, true),
        none, some (3, 3, true, true), some (3, 3, true, true),
        some (3, 3, true, true), none ],
      [ some (7, 3, 3, true, true), some (6, 3, 3, true, true), some (6, 3, 3, true, true),
        none, some (7, 3, 3, true, true), some (7, 3, 3, true, true),
        some (6, 3, 3, true, true), none ])
```

- 第 219 行：

```lean
theorem wit_SL0_b2_b3_exp_canonical :
    ValidDecomp tower_SL0_b2_b3_exp = true ∧ IsLocalCanonical tower_SL0_b2_b3_exp = true
```

- 第 223 行：

```lean
theorem wit_SL0_b2_b3_exp_behavior :
    (level1Of tower_SL0_b2_b3_exp).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (onlineScanHitB? ys 0 false).any (fun p =>
        let pref := ys.take p.1
        p.1 == 7 && p.2.branch == .viaExpand && p.2.k == 3 && p.2.z.stop == 4 &&
        !hasSameSideExpansionAfter pref p.2.z p.2.side p.2.k) &&
      pullbackDep? ys 0 == none) = true
```

- 第 233 行：

```lean
theorem wit_SL0_b2_b3_exp_cands :
    (level1Of tower_SL0_b2_b3_exp).map (fun ys =>
      (evalAllCandidatesOffline ys 0, evalAllCandidatesOnline ys 0)) =
    some (
      [ some (3, 4, true, true), some (3, 4, true, true), some (3, 4, true, true),
        none, some (3, 4, true, true), none,
        some (4, 4, true, true), none ],
      [ some (7, 3, 4, true, true), some (7, 3, 4, true, true), some (7, 3, 4, true, true),
        none, some (7, 3, 4, true, true), none,
        some (7, 4, 4, true, true), none ])
```

- 第 257 行：

```lean
theorem wit_SL0_b2_some_canonical :
    ValidDecomp tower_SL0_b2_some = true ∧ IsLocalCanonical tower_SL0_b2_some = true
```

- 第 261 行：

```lean
theorem wit_SL0_b2_some_behavior :
    (level1Of tower_SL0_b2_some).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      noCapDepOffline? ys 0 == some 3 &&
      pullbackDep? ys 0 == some 4 &&
      noCapDepOnline? ys 0 == some 4) = true
```

- 第 269 行：

```lean
theorem wit_SL0_b2_some_cands :
    (level1Of tower_SL0_b2_some).map (fun ys => evalAllCandidatesOffline ys 0) =
    some [ some (3, 4, true, true), some (3, 4, true, true), some (3, 4, true, true),
           some (4, 4, false, false), some (4, 4, false, false), some (4, 4, false, false),
           some (4, 4, true, false), some (4, 4, true, false) ]
```

- 第 288 行：

```lean
theorem wit_SL0_b1_third_canonical :
    ValidDecomp tower_SL0_b1_third = true ∧ IsLocalCanonical tower_SL0_b1_third = true
```

- 第 292 行：

```lean
theorem wit_SL0_b1_third_behavior :
    (level1Of tower_SL0_b1_third).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (scanHitB? ys 0 false).any (fun h =>
        h.branch == .viaThird && h.hasExp && h.k == 3 && h.z.stop == 3 &&
        Center.CanSeedCenter ys 3 && firstSeedFrom ys 4 == some 4)) = true
```

- 第 318 行：

```lean
theorem wit_NC_b1_strict_exp_canonical :
    ValidDecomp tower_NC_b1_strict_exp = true ∧ IsLocalCanonical tower_NC_b1_strict_exp = true
```

- 第 322 行：

```lean
theorem wit_NC_b1_strict_exp_behavior :
    (level1Of tower_NC_b1_strict_exp).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (onlineScanHitB? ys 0 false).any (fun p =>
        let pref := ys.take p.1
        p.1 == 9 && p.2.branch == .viaExpand && p.2.k == 3 && p.2.z.stop == 3 &&
        Center.CanSeedCenter pref 3 && firstSeedFrom pref 4 == some 6 &&
        !hasSameSideExpansionAfter pref p.2.z p.2.side p.2.k) &&
      pullbackDep? ys 0 == none) = true
```

- 第 333 行：

```lean
theorem wit_NC_b1_strict_exp_cands :
    (level1Of tower_NC_b1_strict_exp).map (fun ys =>
      (evalAllCandidatesOffline ys 0, evalAllCandidatesOnline ys 0)) =
    some (
      [ some (3, 3, true, true), some (3, 3, true, true), some (3, 3, true, true),
        none, some (3, 3, true, true), none,
        some (3, 3, true, true), none ],
      [ some (9, 3, 3, true, true), some (6, 3, 3, true, true), some (6, 3, 3, true, true),
        none, some (9, 3, 3, true, true), none,
        some (6, 3, 3, true, true), none ])
```

- 第 358 行：

```lean
theorem wit_NC_b1_any_b2_canonical :
    ValidDecomp tower_NC_b1_any_b2 = true ∧ IsLocalCanonical tower_NC_b1_any_b2 = true
```

- 第 362 行：

```lean
theorem wit_NC_b1_any_b2_behavior :
    (level1Of tower_NC_b1_any_b2).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      noCapDepOnline? ys 0 == some 3 &&
      pullbackDep? ys 0 == none) = true
```

- 第 382 行：

```lean
theorem wit_NC_b2_some_canonical :
    ValidDecomp tower_NC_b2_some = true ∧ IsLocalCanonical tower_NC_b2_some = true
```

- 第 386 行：

```lean
theorem wit_NC_b2_some_behavior :
    (level1Of tower_NC_b2_some).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      noCapDepOffline? ys 0 == some 3 &&
      pullbackDep? ys 0 == some 4 &&
      noCapDepOnline? ys 0 == some 4) = true
```

- 第 394 行：

```lean
theorem wit_NC_b2_some_cands :
    (level1Of tower_NC_b2_some).map (fun ys => evalAllCandidatesOffline ys 0) =
    some [ some (3, 4, true, true), some (3, 4, true, true), some (3, 4, true, true),
           some (4, 4, false, false), some (4, 4, false, false), some (4, 4, false, false),
           some (4, 4, true, false), some (4, 4, true, false) ]
```

- 第 414 行：

```lean
theorem wit_NC_b1_strict_third_canonical :
    ValidDecomp tower_NC_b1_strict_third = true ∧ IsLocalCanonical tower_NC_b1_strict_third = true
```

- 第 418 行：

```lean
theorem wit_NC_b1_strict_third_behavior :
    (level1Of tower_NC_b1_strict_third).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (scanHitB? ys 0 false).any (fun h =>
        h.branch == .viaThird && h.hasExp && h.k == 3 && h.z.stop == 3 &&
        Center.CanSeedCenter ys 3 && firstSeedFrom ys 4 == some 6)) = true
```

- 第 426 行：

```lean
theorem wit_NC_b1_strict_third_cands :
    (level1Of tower_NC_b1_strict_third).map (fun ys => evalAllCandidatesOffline ys 0) =
    some [ some (3, 3, true, false), some (3, 3, true, false), some (3, 3, true, false),
           some (3, 3, true, false), some (3, 3, true, false), some (3, 3, false, false),
           some (3, 3, true, false), some (3, 3, true, false) ]
```

- 第 446 行：

```lean
theorem wit_NC_b3_third_canonical :
    ValidDecomp tower_NC_b3_third = true ∧ IsLocalCanonical tower_NC_b3_third = true
```

- 第 450 行：

```lean
theorem wit_NC_b3_third_behavior :
    (level1Of tower_NC_b3_third).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (scanHitB? ys 0 false).any (fun h =>
        h.branch == .viaThird && h.hasExp &&
        !hasSameSideExpansionAfter ys h.z h.side h.k)) = true
```

- 第 458 行：

```lean
theorem wit_NC_b3_third_cands :
    (level1Of tower_NC_b3_third).map (fun ys => evalAllCandidatesOffline ys 0) =
    some [ some (3, 4, true, false), some (3, 4, true, false), some (3, 4, true, false),
           some (3, 4, true, false), some (3, 4, true, false), some (3, 4, false, false),
           some (3, 4, false, false), some (3, 4, false, false) ]
```

- 第 483 行：

```lean
theorem wit_C9_b1_strict_exp_canonical :
    ValidDecomp tower_C9_b1_strict_exp = true ∧ IsLocalCanonical tower_C9_b1_strict_exp = true
```

- 第 487 行：

```lean
theorem wit_C9_b1_strict_exp_behavior :
    (level1Of tower_C9_b1_strict_exp).any (fun ys =>
      firstSeedFrom ys 0 == some 1 &&
      (onlineScanHitB? ys 1 false).any (fun p =>
        let pref := ys.take p.1
        p.1 == 10 && p.2.branch == .viaExpand && p.2.k == 4 && p.2.z.stop == 4 &&
        Center.CanSeedCenter pref 4 && firstSeedFrom pref 5 == some 7) &&
      pullbackDep? ys 1 == none) = true
```

- 第 497 行：

```lean
theorem wit_C9_b1_strict_exp_cands :
    (level1Of tower_C9_b1_strict_exp).map (fun ys =>
      (evalAllCandidatesOffline ys 1, evalAllCandidatesOnline ys 1)) =
    some (
      [ some (4, 4, true, true), none, none,
        none, some (4, 4, true, true), some (4, 4, true, true),
        none, none ],
      [ some (10, 4, 4, true, true), none, none,
        none, some (10, 4, 4, true, true), some (10, 4, 4, true, true),
        none, none ])
```

- 第 522 行：

```lean
theorem wit_C9_b3_exp_canonical :
    ValidDecomp tower_C9_b3_exp = true ∧ IsLocalCanonical tower_C9_b3_exp = true
```

- 第 526 行：

```lean
theorem wit_C9_b3_exp_behavior :
    (level1Of tower_C9_b3_exp).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (onlineScanHitB? ys 0 false).any (fun p =>
        let pref := ys.take p.1
        p.1 == 7 && p.2.branch == .viaExpand && p.2.k == 3 && p.2.z.stop == 4 &&
        !hasSameSideExpansionAfter pref p.2.z p.2.side p.2.k) &&
      pullbackDep? ys 0 == none) = true
```

- 第 536 行：

```lean
theorem wit_C9_b3_exp_cands :
    (level1Of tower_C9_b3_exp).map (fun ys =>
      (evalAllCandidatesOffline ys 0, evalAllCandidatesOnline ys 0)) =
    some (
      [ some (3, 4, true, true), some (3, 4, true, true), some (3, 4, true, true),
        none, some (3, 4, true, true), none,
        some (4, 4, true, true), none ],
      [ some (7, 3, 4, true, true), some (7, 3, 4, true, true), some (7, 3, 4, true, true),
        none, some (7, 3, 4, true, true), none,
        some (7, 4, 4, true, true), none ])
```

- 第 561 行：

```lean
theorem wit_C9_b2_some_canonical :
    ValidDecomp tower_C9_b2_some = true ∧ IsLocalCanonical tower_C9_b2_some = true
```

- 第 565 行：

```lean
theorem wit_C9_b2_some_behavior :
    (level1Of tower_C9_b2_some).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      noCapDepOffline? ys 0 == some 3 &&
      pullbackDep? ys 0 == some 4 &&
      noCapDepOnline? ys 0 == some 4) = true
```

- 第 573 行：

```lean
theorem wit_C9_b2_some_cands :
    (level1Of tower_C9_b2_some).map (fun ys => evalAllCandidatesOffline ys 0) =
    some [ some (3, 4, true, true), some (3, 4, true, true), some (3, 4, true, true),
           some (4, 4, false, false), some (4, 4, false, false), some (4, 4, false, false),
           some (4, 4, true, false), some (4, 4, true, false) ]
```

- 第 593 行：

```lean
theorem wit_C9_b1_strict_third_canonical :
    ValidDecomp tower_C9_b1_strict_third = true ∧ IsLocalCanonical tower_C9_b1_strict_third = true
```

- 第 597 行：

```lean
theorem wit_C9_b1_strict_third_behavior :
    (level1Of tower_C9_b1_strict_third).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (scanHitB? ys 0 false).any (fun h =>
        h.branch == .viaThird && h.hasExp && h.k == 3 && h.z.stop == 3 &&
        Center.CanSeedCenter ys 3 && firstSeedFrom ys 4 == some 6)) = true
```

- 第 605 行：

```lean
theorem wit_C9_b1_strict_third_cands :
    (level1Of tower_C9_b1_strict_third).map (fun ys => evalAllCandidatesOffline ys 0) =
    some [ some (3, 3, true, false), some (3, 3, true, false), some (3, 3, true, false),
           some (3, 3, true, false), some (3, 3, true, false), some (3, 3, false, false),
           some (3, 3, true, false), some (3, 3, true, false) ]
```

- 第 625 行：

```lean
theorem wit_C9_b3_third_canonical :
    ValidDecomp tower_C9_b3_third = true ∧ IsLocalCanonical tower_C9_b3_third = true
```

- 第 629 行：

```lean
theorem wit_C9_b3_third_behavior :
    (level1Of tower_C9_b3_third).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (scanHitB? ys 0 false).any (fun h =>
        h.branch == .viaThird && h.hasExp &&
        !hasSameSideExpansionAfter ys h.z h.side h.k)) = true
```

- 第 637 行：

```lean
theorem wit_C9_b3_third_cands :
    (level1Of tower_C9_b3_third).map (fun ys => evalAllCandidatesOffline ys 0) =
    some [ some (3, 4, true, false), some (3, 4, true, false), some (3, 4, true, false),
           some (3, 4, true, false), some (3, 4, true, false), some (3, 4, false, false),
           some (3, 4, false, false), some (3, 4, false, false) ]
```


---

## 三、B 项：离开位置差异的刻画与统计

记两条对比通道的离开位置读数（定义于 `NoCapUpperTheorems.lean`）：
- `pullbackDep? xs seed`：`carryNineRule` 途径二（`earlyTimingPullback`）对最大延伸中枢 `z = window? xs seed (seed + extRun xs seed)` 在 `z.extendsWith xs[z.stop]? = false` 时调用 `z.departureIndex? xs` 得到的离开下标（说明：`departureIndex_requires_maximal` 证明了非最大延伸中枢上 `departureIndex?` 恒为 `none`，故途径二中唯一不同于 `pullbackDep?` 的是 `carryNine` 对块长的 9 段封顶 `extra < 7`）。
- `noCapDepOffline? xs seed`：`scanHitB? xs seed false` 返回的 `hit.k`（对应 `firstBreakOrExpand? xs seed false`）。
- `noCapDepOnline? xs seed`：`onlineScanHitB? xs seed false` 返回的 `hit.k`（对应 `firstOnlineBreakOrExpand? xs seed false`）。

### 3.1 底层交替共端段列（`Alternating xs ∧ Joined xs`）

**结论：完全恒同（零分歧）。**
- 离线恒同定理：`dep_eq_on_zigzag_offline` 证明对任意 `Alternating xs ∧ Joined xs` 与任意 `seed`，`noCapDepOffline? xs seed = pullbackDep? xs seed`。
- 在线恒同定理：`dep_eq_on_zigzag_online` 证明对任意 `Alternating xs ∧ Joined xs` 与任意 `seed`，`noCapDepOnline? xs seed = pullbackDep? xs seed`。
- 证明路径：由 `Fm10bExpandBranch.expandB_unreachable_on_zigzag` 得 `.viaExpand` 分支在交替共端序列上不可达，故任何命中必走 `.viaThird`，再由 `viaThird_eq_pullbackDep` / `online_agrees_whenever_dep_some` / `pullbackDep_of_online_viaThird` 得到逐点恒等。

### 3.2 粗化段列上的差异充要条件（任意 `List (Seg P)`）

1. **离线充要条件（`offline_dep_ne_iff`）**：
   `noCapDepOffline? xs seed ≠ pullbackDep? xs seed ↔ ∃ hit, scanHitB? xs seed false = some hit ∧ hit.branch = .viaExpand`
   具体分为两类互不相交的情形：
   - **情形 O1（无三类点，扩展闭合）**：`pullbackDep? xs seed = none`，而 `scanHitB? xs seed false` 在 `k ∈ {z.stop - 1, z.stop}` 处以 `.viaExpand` 闭合（`noCapDepOffline? = some k`）。
   - **情形 O2（离线抢占三类点）**：`pullbackDep? xs seed = some z.stop`（即 `k = z.stop` 处存在真三类点），但 `scanHitB?` 离线先扫到 `k = z.stop - 1` 处满足 `gateB ∧ crosses ∧ hasExpansionAfter`，提前以 `.viaExpand` 闭合（`noCapDepOffline? = some (z.stop - 1)`）。此情形要求 `z.stop ≥ seed + 4`（即中枢至少 4 段），在三条现行规则的第 1 层均已给出内核见证（`wit_SL0_b2_some_*`、`wit_NC_b2_some_*`、`wit_C9_b2_some_*`）。

2. **在线充要条件（`online_dep_ne_iff` 与 `online_dep_ne_iff_viaExpand`）**：
   - `online_agrees_whenever_dep_some` 证明：只要 `pullbackDep? xs seed = some k`，在前缀长度 `t = k + 2` 处 `.viaThird` 必然成立，而在任何更短前缀 `t' < k + 2` 中最大可用后枢终点不足以构成 3 段后枢（`t' ≤ k + 1` 使 `firstSeedFrom (xs.take t') (k' + 1)` 必为 `none` 或 `k' < z.stop - 1` 被 `gateB` 过滤；且 `k' = z.stop - 1` 若在 `t' ≤ k + 1 = z.stop + 1` 要成 3 段后枢需 `z.stop + 3 ≤ t'`，矛盾）。因此在线模式绝不会抢占 `pullbackDep? = some k`。
   - 故在线分歧的精确充要条件为：
     `noCapDepOnline? xs seed ≠ pullbackDep? xs seed ↔ pullbackDep? xs seed = none ∧ (noCapDepOnline? xs seed).isSome = true`
     且等价于 `∃ t hit, onlineScanHitB? xs seed false = some (t, hit) ∧ hit.branch = .viaExpand`。

3. **长度下界定理（`viaExpand_min_length_seven`）**：
   任意触发 `.viaExpand` 的段列必满足 `seed + 7 ≤ xs.length`（即至少需要 7 段第 1 层粗化段；在 `sameLevelRule 0` 下至少需要 `7 × 3 = 21` 段底层折线）。

### 3.3 枚举计数与固定种子漂移抽样统计

#### （1）精确全量枚举：`sameLevelRule 0` 在最小长度 21 段（7 个 3 段中枢块）、值域 `0..3`

底层折线共有 22 个整数顶点、21 段交替段，要求全部 7 个 3 段窗口均可成核（`CanSeedCenter`）。该空间中首段向上共有 `61,409,280` 条，由上下镜像对称知双向全空间精确总数为 **`122,818,560`** 条；其中全部 `122,818,560` 条的第 1 层粗化段列均有 `firstSeedFrom ys 0 = some 0`。精确枚举计数如下：

| 统计项 | 首段向上计数 | 双向总计（×2） | 占总数比例 |
|---|---:|---:|---:|
| 全空间总条数（7 块 × 3 段，值域 `0..3`） | 61,409,280 | 122,818,560 | 100% |
| 离线离开位置分歧总计（`noCapDepOffline? ≠ pullbackDep?`） | 3,526 | 7,052 | 0.00574% |
| 其中情形 O1（`pullbackDep? = none`） | 3,476 | 6,952 | 0.00566% |
| 其中情形 O2（离线抢占，`pullbackDep? = some 4` vs `k = 3`） | 50 | 100 | 0.000081% |
| 在线离开位置分歧总计（`noCapDepOnline? ≠ pullbackDep?`） | 3,476 | 6,952 | 0.00566% |
| 其中在线 `k = z.stop - 1` | 1,430 | 2,860 | 0.00233% |
| 其中在线 `k = z.stop` | 2,046 | 4,092 | 0.00333% |
| 在线行为 1（非严版：`k = z.stop` 且跳过起点 `z.stop` 成核） | 2,046 | 4,092 | 0.00333% |
| 行为 1 严版（`z.stop + 3 ≤ n`，在线或离线，任一分支） | 0 | 0 | 0%（已证不可达） |
| 离线 `.viaThird` 行为 1（非严版） | 1,408 | 2,816 | 0.00229% |
| 在线行为 3（`.viaExpand` 异侧后枢） | 1,430 | 2,860 | 0.00233% |
| 离线 `.viaThird` 行为 3（异侧后枢） | 0 | 0 | 0%（已证不可达） |

**绝对最短分歧见证（21 段底层折线 / 22 顶点，7 段第 1 层粗化段，已全部写入 `NoCapUpperWitnesses.lean` 并由 `decide +kernel` 验证）**：
1. 在线 + 离线分歧（情形 O1 `dep = none`）兼 `.viaExpand` 行为 3：`[0, 1, 0, 1, 0, 2, 1, 2, 1, 2, 0, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 2]`（`tower_SL0_b2_b3_exp`，`k = 3`, `z.stop = 4`, `pullbackDep? = none`）。
2. 在线 + 离线分歧（情形 O1 `dep = none`）兼非严版行为 1：`[2, 3, 2, 3, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1]`（`tower_SL0_b1_exp`，`k = 3 = z.stop`, `n = 4`, `pullbackDep? = none`）。
3. 离线抢占分歧（情形 O2 `dep = some 4` vs `noCapDepOffline? = some 3`，在线一致 `some 4`）：`[0, 1, 0, 1, 0, 2, 1, 2, 1, 2, 0, 3, 2, 3, 2, 3, 2, 3, 2, 3, 0, 2]`（`tower_SL0_b2_some`）。

#### （2）固定种子漂移多块随机抽样（三条现行规则横向对比）

说明：`carryNineRule default` 与 `noCapRule` 的第 0 层单块长度可变（3 至 9 段或更长），达到 7 段第 1 层粗化段通常需要 35 至 60+ 段底层折线，全空间不可穷举。故采用固定种子 `seed = 2477`、样本量 `N = 100,000` 条漂移交替折线（9 至 14 块随机游走），在三条现行规则的规范切分第 1 层上同步统计（统计首个 `seed = firstSeedFrom ys 0`）：

| 规则 | `ys.length ≥ 7` | 有首个 `seed` | 离线分歧总计（O1 / O2） | 在线分歧总计（`k=stop-1` / `k=stop`） | 在线行为 1（非严 / 严版） | 在线行为 3（`.viaExpand`） | 离线 `.viaThird`（B1非严 / B1严 / B3） |
|---|---:|---:|---:|---:|---:|---:|---:|
| `carryNineRule default` | 11,537 | 11,535 | 405（302 / 103） | 302（81 / 221） | 196 / 0 | 95 | 318 / 0 / 0 |
| `noCapRule` | 8,512 | 8,491 | 548（548 / 0） | 548（0 / 548） | 480 / 2 | 12 | 2 / 0 / 4 |
| `sameLevelRule 0` | 56,685 | 56,685 | 2,690（1,909 / 781） | 1,909（537 / 1,372） | 1,271 / 0 | 640 | 5,026 / 0 / 0 |

注：上述抽样中未命中项（如 `carryNine` 的严版行为 1 与离线 `.viaThird` 行为 3、`noCap` 的离线抢占 O2 与离线 `.viaThird` 严版行为 1）均已通过定向搜索构造出具体规范塔，并在 `NoCapUpperWitnesses.lean` 中经 `decide +kernel` 验证可达。

---

## 四、C 项：各层可达行为的候选修复表

本节仅列出候选方案并进行机械对照，**不作任何裁定**。参数化框架定义于 `NEW4/ChanExplore/NoCapUpperCandidates.lean`：
- 后枢起扫策略 `ExpStartPolicy`：`afterK`（现行 `k + 1`）、`fromStop`（`z.stop`）、`fromCutEnd`（`cutEnd`，跳空从 `k` 起、连续从 `k + 1` 起）。
- 闭合分支策略 `ClosurePolicy`：`current`（现行同 `k` 先三类后扩展）、`requireThird`（取消独立 `.viaExpand` 闭合，离开位置对齐途径二 `departureIndex?`）、`thirdFirst`（离线先全序列查三类点，无三类点才走 `.viaExpand`）。
- 方向限制开关 `sameSide : Bool`：`false`（现行 `expandsWith`，不限同侧）、`true`（`sameSideExpands`，限定同侧）。

### 4.1 8 个候选方案对照总表

| 编号 | 候选名称（Lean 缩写） | 改动点 | 底层交替共端恒同 | 消除行为 1 | 消除行为 2 | 消除行为 3 | `Fm10bExpandBranch.lean` 前提与结论保持情况 |
|---|---|---|---|---|---|---|---|
| C0 | 现行基线（`candBaseline`） | 无（`afterK`, `current`, `false`） | 恒同（`candBaseline_eq_scanHitB` / `candBaseline_online_eq`） | 否 | 否 | 否 | 全部保持（即为现行 `scanHitB?` / `firstOnlineBreakOrExpand?`） |
| C1-1 | `candC1Stop` | `ExpStartPolicy.fromStop`（`z.stop` 起扫） | **恒同**（`cand_eq_scanHitB_on_zigzag` / `cand_online_eq_on_zigzag`） | **是**（`cand_fromStop_no_skip_center` 证不再跳过起点 `z.stop`） | 否（仍留 `.viaExpand`） | 否 | `Prop1b`/`Prop2`/`Prop4`/`Prop6`/`expand_unreachable_on_zigzag`/`Prop1,3,7_zigzag` 全保持；在线 `T_tier_online_unchanged` 保持；离线 `T_tier_unchanged` 仅 `Prod.fst` 保持，`Prod.snd` 在 `.viaThird` 情形可改变 |
| C1-2 | `candC1CutEnd` | `ExpStartPolicy.fromCutEnd`（跳空从 `k`、非跳空从 `k + 1`） | **恒同**（同上） | 仅跳空离开时消除；非跳空 `k = z.stop` 仍跳过 `z.stop` | 否 | 否 | 同 C1-1（`cand_online_monotone` 亦全保持） |
| C2-1 | `candC2ReqThird` | `ClosurePolicy.requireThird`（取消独立 `.viaExpand` 闭合） | **恒同**（同上） | 消除 `.viaExpand` 块闭合影响；离线 `.viaThird` 的 `Prod.snd` 标志位仍受起扫点影响 | **完全消除**（`cand_requireThird_no_expand` 证与 `pullbackDep?` 逐点一致） | 消除 `.viaExpand` 块闭合影响；离线 `.viaThird` 标志位仍不受同侧限制 | `Prop1b`/`Prop2`/`Prop4`/`Prop5`/`Prop6`/`expand_unreachable_on_zigzag`/`Prop1,3,7_zigzag` 全保持；**`noCapRule` 的 `.viaExpand` 扩展切块通道完全关闭**（等价于 `req = true`） |
| C2-2 | `candC2ThirdFirst` | `ClosurePolicy.thirdFirst`（离线三类点优先于扩展） | **恒同**（同上） | 否 | **仅消除离线抢占 O2**；保留 O1（`dep = none` 时仍走 `.viaExpand`） | 否 | 使离线与在线在 `dep = some` 时一致；其余性质与 C0 一致，且 `cand_online_monotone` 保持 |
| C3-1 | `candC3SameSide` | `sameSide = true`（`hasSameSideExpansionAfter`） | **恒同**（同上） | 否 | 部分减少（仅过滤异侧 `.viaExpand`） | **完全消除**（`cand_sameSide_prop7` 证全序列满足 `Prop7_SameSideExpansion`） | 强化使 `Prop7_SameSideExpansion` 在任意段列成立；其余同 C1-1（离线 `.viaThird` 仅 `Prod.snd` 可变） |
| C13 | `candC13StopSameSide` | `fromStop` + `current` + `sameSide = true` | **恒同**（同上） | **是**（`cand_fromStop_no_skip_center`） | 否（保留同侧 `.viaExpand`） | **是**（`cand_sameSide_prop7`） | 同时满足无跳过 `z.stop` + 全序列 `Prop7` + `Prop4` 单调性 + `Zigzag` 恒同；保留同侧扩展闭合通道 |
| C123 | `candC123All` | `fromStop` + `requireThird` + `sameSide = true` | **恒同**（同上） | **是**（连同离线 `.viaThird` 标志位） | **是**（`cand_requireThird_no_expand`） | **是**（`cand_sameSide_prop7`） | 彻底关闭 `.viaExpand` 闭合分支，且离线 `.viaThird` 的 `hasExp` 标志位亦同时满足不跳过 `z.stop` 与同侧扩展 |

### 4.2 各候选在 A 项规范塔见证上的内核求值结果（全部经 `rfl` 核验）

读数格式：离线为 `(k, cutEnd, hasExp, isExpand)`，在线为 `(tOnline, k, cutEnd, hasExp, isExpand)`；`none` 表示不闭合。

| 见证（规则与特征） | 模式 | C0 现行 | C1-1 `fromStop` | C1-2 `fromCutEnd` | C2-1 `reqThird` | C2-2 `3rdFirst` | C3-1 `sameSide` | C13 `stop+same` | C123 全改 |
|---|---|---|---|---|---|---|---|---|---|
| `tower_SL0_b1_exp`（SL0 非严 B1+B2） | 离线 | `(3,3,T,T)` | `(3,3,T,T)` | `(3,3,T,T)` | `none` | `(3,3,T,T)` | `(3,3,T,T)` | `(3,3,T,T)` | `none` |
| `tower_SL0_b1_exp`（同上） | 在线 | `(7,3,3,T,T)` | **`(6,3,3,T,T)`** | **`(6,3,3,T,T)`** | `none` | `(7,3,3,T,T)` | `(7,3,3,T,T)` | **`(6,3,3,T,T)`** | `none` |
| `tower_SL0_b2_b3_exp`（SL0 B2+B3 异侧） | 在线 | `(7,3,4,T,T)` | `(7,3,4,T,T)` | `(7,3,4,T,T)` | `none` | `(7,3,4,T,T)` | **`none`** | `(7,4,4,T,T)` | `none` |
| `tower_SL0_b2_some`（SL0 离线抢占 O2） | 离线 | `(3,4,T,T)` | `(3,4,T,T)` | `(3,4,T,T)` | **`(4,4,F,F)`** | **`(4,4,F,F)`** | **`(4,4,F,F)`** | **`(4,4,T,F)`** | **`(4,4,T,F)`** |
| `tower_NC_b1_strict_exp`（NC 严 B1+B2+B3） | 在线 | `(9,3,3,T,T)` | **`(6,3,3,T,T)`** | **`(6,3,3,T,T)`** | `none` | `(9,3,3,T,T)` | **`none`** | **`(6,3,3,T,T)`** | `none` |
| `tower_NC_b2_some`（NC 离线抢占 O2） | 离线 | `(3,4,T,T)` | `(3,4,T,T)` | `(3,4,T,T)` | **`(4,4,F,F)`** | **`(4,4,F,F)`** | **`(4,4,F,F)`** | **`(4,4,T,F)`** | **`(4,4,T,F)`** |
| `tower_NC_b1_strict_third`（NC 离线 `.viaThird` 严 B1） | 离线 | `(3,3,T,F)` | `(3,3,T,F)` | `(3,3,T,F)` | `(3,3,T,F)` | `(3,3,T,F)` | `(3,3,F,F)` | `(3,3,T,F)` | `(3,3,T,F)` |
| `tower_NC_b3_third`（NC 离线 `.viaThird` B3） | 离线 | `(3,4,T,F)` | `(3,4,T,F)` | `(3,4,T,F)` | `(3,4,T,F)` | `(3,4,T,F)` | **`(3,4,F,F)`** | **`(3,4,F,F)`** | **`(3,4,F,F)`** |
| `tower_C9_b1_strict_exp`（C9 严 B1+B2，`seed=1`） | 在线 | `(10,4,4,T,T)` | **`none`** | **`none`** | `none` | `(10,4,4,T,T)` | `(10,4,4,T,T)` | **`none`** | `none` |
| `tower_C9_b3_exp`（C9 B2+B3 异侧） | 在线 | `(7,3,4,T,T)` | `(7,3,4,T,T)` | `(7,3,4,T,T)` | `none` | `(7,3,4,T,T)` | **`none`** | `(7,4,4,T,T)` | `none` |
| `tower_C9_b2_some`（C9 离线抢占 O2） | 离线 | `(3,4,T,T)` | `(3,4,T,T)` | `(3,4,T,T)` | **`(4,4,F,F)`** | **`(4,4,F,F)`** | **`(4,4,F,F)`** | **`(4,4,T,F)`** | **`(4,4,T,F)`** |
| `tower_C9_b1_strict_third`（C9 离线 `.viaThird` 严 B1） | 离线 | `(3,3,T,F)` | `(3,3,T,F)` | `(3,3,T,F)` | `(3,3,T,F)` | `(3,3,T,F)` | `(3,3,F,F)` | `(3,3,T,F)` | `(3,3,T,F)` |
| `tower_C9_b3_third`（C9 离线 `.viaThird` B3） | 离线 | `(3,4,T,F)` | `(3,4,T,F)` | `(3,4,T,F)` | `(3,4,T,F)` | `(3,4,T,F)` | **`(3,4,F,F)`** | **`(3,4,F,F)`** | **`(3,4,F,F)`** |

注：观察 `tower_SL0_b2_b3_exp` 与 `tower_C9_b3_exp` 上的 `C13`（`fromStop + sameSide`）：在 `k = 3` 处原异侧扩展被 `sameSide` 拒掉后，扫描推进到 `k = 4 = z.stop` 处从 `z.stop = 4` 起扫又找到了同侧扩展后枢，因此 `C13` 改在 `k = 4` 闭合而非 `none`；而在 `tower_C9_b1_strict_exp` 上，原跳过起点 `4` 后在 `7` 成核的后枢可与前枢扩展，但 `C1-1` / `C1-2` 从 `4` 起扫先命中了起点 `4` 的不扩展中枢，故直接变为 `none`。这说明 C1 与 C3 之间存在非平凡交互效应。

### 4.3 博文正本四步核对引文（正本路径 `docs/chanlun/text/blog/`）

以下全部按「行号未漂 / 逐字无删改 / `↑正文` 界内且无行首注 / 目视避开行内注」四步核对：

1. **`docs/chanlun/text/blog/020-第20课.md`（`↑正文` 标记位于第 94 行）**：
   - `020:44`（纯正文，无行首注、无行内注）：
     > 缠中说禅走势级别延续定理二：更大级别缠中说禅走势中枢产生，当且仅当围绕连续两个同级别缠中说禅走势中枢产生的波动区间产生重叠。
     （与行为 1 相关：定理要求「连续两个同级别走势中枢」，若扫描跳过了起点 `z.stop` 处的紧邻中枢，则直接检验的是非连续后枢。）
   - `020:58`（纯正文，无行首注、无行内注）：
     > 缠中说禅走势中枢中心定理二：前后同级别的两个缠中说禅走势中枢，后GG<前DD，等价于下跌及其延续；后DD>前GG等价于上涨及其延续。后ZG<前ZD且后GG>=前DD，或后ZD>前ZG且后DD=<前GG，则等价于形成高级别的走势中枢。
     （与行为 3 相关：原文扩展判据是关于两个中枢位置关系的对称析取，未在定理二条文本身中附加离开方向 `side`；而 `sameSideExpands` 相当于将后半句的两项分别绑定到向下离开与向上离开。）
   - `020:60`（纯正文，无行首注、无行内注）：
     > 由定理一，可以得到第三类买卖点定理：一个次级别走势类型向上离开缠中说禅走势中枢，然后以一个次级别走势类型回试，其低点不跌破ZG，则构成第三类买点；一个次级别走势类型向下离开缠中说禅走势中枢，然后以一个次级别走势类型回抽，其高点不升破ZD，则构成第三类卖点。
     （与行为 2 相关：第三类买卖点定义同时要求离开与回试/回抽不破中枢核心边界。）
   - 核对附注：`020:56` 行末嵌有行内注`（注：3买卖点后中枢移动趋势延续或者3买卖点后中枢扩展成高级别中枢）`，不可作为缠师原文引用。

2. **`docs/chanlun/text/blog/036-第36课.md`（`↑正文` 标记位于第 42 行）**：
   - `036:30`（界内无行首注，但**句中嵌有两处行内注**，已目视剥离：第一处为 `(注：注意中枢出现3买卖点的扩展成功标志性意义）`，第二处为 `(娇注：因为精确线段定义在后期给出，此处这个中枢划分非合理划分）`）。剥离行内注后的缠师正文前半段逐字为：
     > 有人可能要问，那么中枢扩展的定义是否不适用？当然适用，中枢扩展的定义是在两个中枢都完全走出来的情况下定义的，而实际操作中，往往第二个中枢还没有走完，还在继续延伸中，所以，除非出现明确的、符合理论定义的破坏，就可以根据有利于判断、操作的原则，对走势进行当下的组合
     （与行为 2 相关：缠师在此段正文直接讨论了「两个中枢都完全走出来」的中枢扩展定义与「明确的、符合理论定义的破坏」之间的关系，注意该行内注中「3买卖点的扩展成功标志性意义」并非缠师原文。）

3. **`docs/chanlun/text/blog/018-第18课.md`（`↑正文` 标记位于第 68 行）**：
   - `018:64`（纯正文，无行首注、无行内注）：
     > 某级别“缠中说禅走势中枢”的破坏，当且仅当一个次级别走势离开该“缠中说禅走势中枢”后，其后的次级别回抽走势不重新回到该“缠中说禅走势中枢”内。
     （与行为 2 相关：中枢破坏的充要定义要求离开加回抽不回，即第三类买卖点。）

---

## 五、D 项：旧教义 `.chanlun/definitions/zhongshu.md` 既有裁定排查

检索基线提交 `d30836a667445adfa75ea4193db4a38af032f03f` 的 `.chanlun/definitions/zhongshu.md`，梳理与三处行为及上层粗化前提直接相关的既有裁定（仅如实对照，不以旧教义直接代裁 `formal_math` 新框架）：

| 条款与位置 | 原话摘要 | 与现行 `noCapRule` 及各候选的关系 |
|---|---|---|
| **§4.3 扩展（中心定理二后半）**<br>`zhongshu.md:260-266` | 给出充要式 `(后ZG < 前ZD ∧ 后GG ≥ 前DD) ∨ (后ZD > 前ZG ∧ 后DD ≤ 前GG)`，并援引 Z-8 说明「数的是 2 个中枢，构造侧数的是 3 个走势单元（含连接段）」。 | 判据形态与现行 `expandsWith`（C0）的对称析取一致，未附加与离开方向 `side` 的同侧绑定；与 C3-1（`hasSameSideExpansionAfter`）形成对照：C3-1 额外要求向上离开仅认 `后ZD > 前ZG ∧ 后DD ≤ 前GG`，向下离开仅认 `后ZG < 前ZD ∧ 后GG ≥ 前DD`。 |
| **§5.1 至 §5.3 【S-3】中枢破坏 ≡ 第三类买卖点**<br>`zhongshu.md:322-357` | 裁定中枢破坏当且仅当离开后回抽不回到中枢内（`018:64`、`020:60`、`101:20`），明确否决塔中「仅看单段离开核心、不看下一段回抽」的单段判据（§5.2 判为残缺实现而非候选口径），并要求判据收成一份、级别无关各级复用（§5.3）；§5.7 推论二（`:384-388`）引 `021:34` 指出三类点之后分中枢扩张与中枢新生两路。 | 直接指向行为 2：现行 `noCapRule` 的 `.viaExpand` 分支允许在无三类点（`pullbackDep? = none`）时仅凭单段越核加后枢扩展闭合中枢，与 S-3「破坏必由三类点确认」存在张力；候选 C2-1（`requireThird`）与 S-3 对齐，而 C2-2（`thirdFirst`）仅消除离线抢占 O2、仍保留无三类点扩展闭合 O1。 |
| **§4.1 延伸端点条款与 §6.1 【Z-5】续扫锚 = 跳过突破段（`last + 2`）**<br>`zhongshu.md:250-252`、`:398-415` | Z-5 裁定中枢结算后下一中枢扫描起点为「该中枢最后成员段下标 + 2」，即跳过突破段（连接段不属于任何中枢，引 `027:854`「两个中枢不可能共用一个次级走势」与 `028:770`「跳空的级别是无限低的，不构成任何中枢中的一段」）。§4.1 端点条款（#1478）同时附带退场条件②：「上级单元（端点不相连、方向交替无保证）上两种测试若给出不同成员集，须另裁」。 | 与行为 1 呈微妙双面对照：<br>1. 当 `k = z.stop` 时，`last = z.stop - 1`，现行 `k + 1 = z.stop + 1 = last + 2` 恰好对应 Z-5 的「跳过突破段 `xs[z.stop]`」，而候选 C1-1（`z.stop` 起扫）或 C1-2（跳空时从 `k = z.stop` 起扫）会把 `xs[z.stop]` 纳入后枢候选，不再跳过它；<br>2. 反之当 `k = z.stop - 1` 时，现行 `k + 1 = z.stop = last + 1` 并未跳过 `xs[z.stop]`，而 `cutEnd` 在跳空离开时为 `k`、非跳空离开时为 `k + 1`，与旧教义 `last + 2` 口径亦存在错位。 |
| **§1.4 【Z-3】方向交替是必要条件 & §1.5 【Z-8】连接段算一个单元**<br>`zhongshu.md:81-113` | Z-3 要求构成中枢的三个次级别单元方向必须交替；Z-8 指出两中枢之间的连接段本身是一个次级别走势单元（引 `049:138`），并记录旧塔丢连接段的缺口。 | 揭示了第二层可达性的根本前提差异：旧教义假定各层单元方向交替且连接段独立成单元；而 `formal_math` 当前体系按 `#2320 裁定一` 采用 `CoarseDirPolicy.firstSegment` 将偶数长块直接粗化为上层单段，导致 `noCapRule` 与 `carryNineRule default` 第 1 层允许同向相邻段与断缝，这正是第二层三处行为（尤其严版行为 1 与离线 `.viaThird` 行为 3）得以可达的直接来源。 |

---

## 六、没做完或证不出的

1. **第 2 层及以上塔深未单独构造规范塔见证**：本次第二层构造与证明全部聚焦于从底层 `Zigzag` 经一步 `BlockRule.coarsen` 得到的第 1 层粗化段列。对于 `sameLevelRule 0` 之上的第 2 层（以及 `sameLevelRule 1 sub`），因第 1 层粗化段列本身已可出现偶数长子块（或直接交由委托子规则 `sub` 切分），直觉上第 2 层起不再保持 `Alternating ∧ SeamMonotone`，但本次未对第 2 层及以上塔深单独构造 Lean 内核见证或证明不变量。
2. **`carryNineRule default` 与 `noCapRule` 第 1 层未做全量穷举**：两者第 0 层单块长度可变（3 至 9 段或更长），达到 7 段第 1 层粗化段通常需要 35 至 60 余段底层折线，全空间呈指数级爆炸无法穷举；因此 B 项精确全量枚举仅针对 `sameLevelRule 0` 在 21 段（7 块 × 3 段）、值域 `0..3` 的全部 `122,818,560` 条折线完成，`carryNineRule default` 与 `noCapRule` 的频次统计仅提供固定种子（`seed = 2477`, `N = 100,000`）漂移抽样计数，且抽样未命中的低频项已另行以内核见证证明可达。
3. **非最小长度的 `carryNineRule` / `noCapRule` 见证未做最小长度极值证明**：`tower_NC_*`（39 至 63 段）与 `tower_C9_*`（44 至 62 段）均为合法规范塔内核见证，但未证明它们是各自规则下长度绝对最小的底层折线（仅 `tower_SL0_*` 的 21 段达到了 `viaExpand_min_length_seven` 推导出的 `7 × 3 = 21` 理论绝对下界）。
4. **候选方案未接入完整 `LevelTower` 多层递归回测**：`NoCapUpperCandidates.lean` 对 8 个候选完成了 `scanHitCand?` / `onlineScanHitCand?` 的性质定理证明与 A 项见证内核对拍，但未将各候选重新封装成 `BlockRule` 去评估多层递归切分下的宏观差异。
5. **不做任何语义裁定**：按任务边界，本报告不推荐、不否决任何候选方案。

---

## 七、产物清单、sha256、既有文件摘要对比、日志与镜像

### 7.1 产物清单与 sha256

所有新建源码与日志均位于 `/Volumes/AgentStorage/fm/tmp/fm-pre-2477-nocap/`（临时搜索目录与中间二进制已清理）：

| 文件相对路径 | 字节数 | SHA-256 |
|---|---:|---|
| `NEW4/ChanExplore/NoCapUpperTheorems.lean` | 97980 | `1389325d7a01010892fc462ad16967c1fdae70fbe8c6d4104058f076b22f41f0` |
| `NEW4/ChanExplore/NoCapUpperCandidates.lean` | 38579 | `240fa6cf5733c33d14d5f5296e7c0acaa66b1ab3f43e6f20a813b1f60f3a4076` |
| `NEW4/ChanExplore/NoCapUpperWitnesses.lean` | 30730 | `44d02b02a9522f720eccf0caf63835c192e14c4b6f95cd6110b6e89040a38160` |
| `NEW4/ChanExplore/AuditAxioms.lean` | 5294 | `cb2439f475703e1f459f89305f679f7f869ef203d0563f915c96c148f6ebbb56` |
| `lean.sh` | 490 | `19423e31adc4d7f2ae59009e30469cef2717973b6b17476b7bb6869da6a86d55` |
| `BUILD.log` | 249 | `4c545b23acd9c9d1ba55d3b2fa06c7db88b9f180bc03136fbd130e394d7af38d` |
| `AXIOMS.log` | 8478 | `34eba190d54e17b17c4520388882b02cd9ab61bf681d8af881c87589dcec7d4d` |
| `defs-proofs-before.sha256` | 2674 | `8be98fe23ccdc2c0863bacb1169ddd355935f0c6bd80502a3c8a6100206e9d1d` |
| `defs-proofs-after.sha256` | 2674 | `8be98fe23ccdc2c0863bacb1169ddd355935f0c6bd80502a3c8a6100206e9d1d` |
| `DEFS_PROOFS_DIFF.log` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |

注：`REPORT.md` 自身不包含自身哈希；其同步后的内容以镜像提交为准。

### 7.2 既有文件前后摘要对比

- 对比范围：`NEW4/Chan/Defs/`（27 个文件）与 `NEW4/Chan/Proofs/Fm10bExpandBranch.lean`（1 个文件），合计 28 个既有文件。
- 操作前清单：`defs-proofs-before.sha256`（SHA-256：`8be98fe23ccdc2c0863bacb1169ddd355935f0c6bd80502a3c8a6100206e9d1d`）
- 操作后清单：`defs-proofs-after.sha256`（SHA-256：`8be98fe23ccdc2c0863bacb1169ddd355935f0c6bd80502a3c8a6100206e9d1d`）
- `diff -u` 结果：`DEFS_PROOFS_DIFF.log` 精确为 **0 字节**（28 个既有文件零改动）。
- 禁用符号核验：`NEW4/ChanExplore/*.lean` 扫描 `sorry`、`native_decide`、`axiom `、`unsafe `、`implemented_by`、`@[extern` 全部 **0 命中**。

### 7.3 构建日志与公理审计日志位置

- 构建日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2477-nocap/BUILD.log`（三个模块全部以 `lean --threads=2 -D warningAsError=true` 编译，`EXIT=0`，零警告）。
- 公理审计日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2477-nocap/AXIOMS.log`（`ChanExplore/AuditAxioms.lean` 对全部 82 条公开定理执行 `#print axioms`，全部仅依赖标准公理 `propext` / `Classical.choice` / `Quot.sound` 或无公理，无 `sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler`）。

### 7.4 镜像同步

- 同步命令：`/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "2477-nocap"`
- 同步输出记录与最终提交 SHA 见同目录 `MIRROR.log`（以及最终对话回复）。
