## 结论对账（FM-22，#2667）

### 待证清单

1. **主干已有。** 默认规则满足五条接口律：`Chan.Proofs.InterfaceLaws.carryNine_default_interfaceLaws` 证明默认参数九段规则 `Chan.Defs.Level.carryNineRule Chan.Defs.Level.CarryNineParams.default` 满足主干总接口律 `Chan.Defs.Level.InterfaceLaws`（边界、成核、序嵌入不变、镜像对偶不变、已确认前缀稳定五项）；`Chan.Proofs.InterfaceLaws.carryNine_interfaceLaws` 对任意参数档 `p : Chan.Defs.Level.CarryNineParams` 证明同一结论。

2. **定理。** 块内单核连续延伸界：`Chan.Proofs.CarryNineBasics.carryNine_carryBounded` 对全部 8 组 `CarryNineParams` 参数档证明 `carryNineRule p` 满足单核连续延伸界 `Chan.Defs.Level.CarryBoundedProp (carryNineRule p) p.carryBound`（`p.entry = .mayIncludeFirst` 时界为 9，`p.entry = .requireEntry` 时界为 10）；`Chan.Proofs.CarryNineBasics.carryNine_default_carryBounded` 特化为默认参数档满足界 9。紧性与边界见证：`ChanTest.CarryNineWitnesses.default_carryBound_tight_at_9`、`ChanTest.CarryNineWitnesses.requireEntry_carryBound_tight_at_10` 与 `ChanTest.CarryNineBoundaryWitnesses.all8Params_carryBound_tight` 在手给平摆折线（9 段 `flat9Segs`/`flat9` 或 10 段 `flat10Segs`/`flat10`）与手给参数档上见证各档 `CarryBounded` 取 `p.carryBound` 为真、取 `p.carryBound - 1` 为假；`ChanTest.CarryNineWitnesses.default_blockLength_exceeds_9_with_lead` 在手给带前导段的 10 段折线 `leadPlusNineSegs` 上见证默认参数档满足 `CarryBounded`（界 9）而不满足总块长界 `BlockLengthBounded`（界 9）。

3. **定理，附反例。** 扫描器与 `departureIndex?` 对照：对任意 `Type 0` 线性序价格载体、任意段列 `xs` 与起点 `seed`，`Chan.Proofs.CarryNineBasics.firstBreakOrExpand_true_eq_departureIndex` 与 `Chan.Proofs.CarryNineBasics.firstOnlineBreakOrExpand_true_eq_departureIndex` 分别证明离线扫描器 `Chan.Defs.Level.firstBreakOrExpand?` 与在线扫描器 `Chan.Defs.Level.firstOnlineBreakOrExpand?` 的 `requireThird = true` 档等于最大延伸枢 `Center.window? xs seed (seed + extRun xs seed)` 经 `z.departureIndex? .up xs <|> z.departureIndex? .down xs` 映射后的结果（离线第二分量为 `hasExpansionAfter xs z k`，在线恒为 `false`）；`Chan.Proofs.CarryNineBasics.firstBreakOrExpand_false_eq_true_of_zigzag` 在输入为 `Type 0` 共端交替折线 `Chan.Defs.Alt.Zigzag` 的前提下证明离线 `requireThird = false` 档与 `true` 档相等。边界分离见证：`ChanTest.CarryNineWitnesses.scanner_online_vs_offline_hasExp_sep` 在手给 7 段折线 `pullback7Segs` 上分离离线与在线 `true` 档的第二分量；`ChanTest.CarryNineWitnesses.scanner_nonAlt_false_vs_true_sep`（手给 7 段非交替共端段列 `nonAlt7Segs`）与 `ChanTest.CarryNineBoundaryWitnesses.altNonJoined_separates_false_vs_true`（手给 8 段严格交替但不共端段列 `altNonJoined`）见证脱离共端交替折线前提时 `false` 档与 `true` 档分离。

4. **定理。** 途径二与升级分流：`Chan.Proofs.CarryNineBasics.earlyTimingPullback_implies_third_and_zZone_expansion` 证明当 `Chan.Defs.Level.earlyTimingPullback xs seed j = true` 时，必有 `j ≤ xs.length`，且存在覆盖段数各不超过 9 的前枢 `z`（`[seed, z.stop)`）与后枢 `next`（`[n, j)`）、方向 `d` 与下标 `k`、`n`，满足正式第三类事件 `z.thirdAt d xs k = true`、`firstSeedFrom xs (k + 1) = some n` 及按 `zZone` 的扩展关系（`.expansionUp` 或 `.expansionDown`）；`Chan.Proofs.CarryNineBasics.carryNine_upgrade_cases` 对任意参数档 `p` 证明 `carryClass p xs past i j = some 1` 时必落途径一九段进位或途径二回拉（且块内延伸满足 `p.carryBound`）。具体正例见证见 `ChanTest.CarryNineWitnesses.pullback_witness_third_and_zZone`（手给 7 段折线 `pullback7Segs`）。

5. **定理，附反例。** 标准上涨折线不判升级：在前提 `Chan.Proofs.CarryNineBasics.StandardUpPrices`（8 个价位构成首段向下、相邻严格交替的 7 段折线，满足 `p3 ≤ p0`、`p7 ≤ p4` 使前 3 段与后 3 段各成核且 `max p0 p2 < min p5 p7`）下，`Chan.Proofs.CarryNineBasics.standardUp_not_upgrade` 证明对全部 8 组参数档、任意历史与终点 `j`，`earlyTimingPullback xs 0 j = false` 且 `carryClass p xs past 0 j ≠ some 1`；`Chan.Proofs.CarryNineBasics.standardUp_zZone_separated_and_default_ordinary` 证明前枢 `[0, 4)` 与后枢 `[4, 7)` 满足 `relPos z1.zone z2.zone = .expansionUp`、`relPos z1.zZone z2.zZone = .separatedUp` 与 `expandsWith z1 z2 = false`，且默认参数档下 `carryClass` 仅于 `j = 4` 返回 `some 0`、其余返回 `none`。具体正例 `ChanTest.CarryNineWitnesses.standardUp_example_not_upgrade_and_uptrend` 在手给首段向下 7 段折线 `standardUp7Segs` 上见证上述性质及两枢构成 `.uptrend`。反例见证 `ChanTest.CarryNineBoundaryWitnesses.standardUp8_with_up_entry_upgrades_under_default` 在手给首段向上的 8 段折线 `standardUpWithUpEntry8`（价位 `[0, 10, 6, 9, 7, 20, 16, 19, 17]`，前加一段向上进入段）上见证默认参数档 `earlyTimingPullback … 0 8 = true`、`carryClass … 0 8 = some 1`、块尾为 `[(5, 0), (8, 2)]`，而手给 `{ CarryNineParams.default with entry := .requireEntry }` 档块尾为 `[(5, 0)]`。

6. **未决。** 九段进位区间 `[4015, 4122]` 内核判例：仓内未找到该判例对应的行情与端点数据出处，按票面约定不用手编数据顶替。

7. **主干已有。** 默认规则满足规则级唯一占优：`Chan.Proofs.CanonicalTower.carry_det` 证明默认参数九段规则满足规则级确定性 `Chan.Defs.Level.DeterministicRule`（任意参数档见 `Chan.Proofs.CanonicalTower.carry_det_param`）；配合三段下界 `Chan.Proofs.CanonicalTower.carry_minThree`（任意参数档见 `Chan.Proofs.CanonicalTower.carry_minThree_param`），主干 `Chan.Proofs.CanonicalTower.localCanonical_carry_default_unique` 与 `Chan.Proofs.CanonicalTower.canonicalUniqueSpec_carry_default` 给出 `Chan.Defs.Level.IsLocalCanonical` 规范塔的存在唯一性（任意参数档见 `Chan.Proofs.CanonicalTower.localCanonical_carry_param_unique`、`Chan.Proofs.CanonicalTower.canonicalUniqueSpec_carry_param`）。具体占优筛选见证见 `ChanTest.CarryNineWitnesses.default_multiple_upgrades_ranked_uniquely`（手给 8 段折线 `multiUpgrade8Segs` 上默认参数档于 `[(4, 0), (7, 2), (8, 1)]` 中唯一选出 `[7]`）。

8. **定理。** 塔的移位：`Chan.Proofs.CarryNineBasics.carryNine_depthShiftAgreement` 与 `Chan.Proofs.CarryNineBasics.carryNine_depthShiftRank` 对任意参数档 `p` 与任意移位深度 `k` 证明 `carryNineRule p` 自身满足 `Chan.Proofs.LevelTowerBasics.DepthShiftAgreement` 与 `Chan.Proofs.LevelTowerBasics.DepthShiftRank`；`Chan.Proofs.CarryNineBasics.carryNine_local_canonical_restart_cuts_iff` 在塔满足 `Chan.Defs.Level.IsLocalCanonical = true`、`k ≤ t.cuts.length` 且前 `k` 行切点沿同策略 `dir` 实现出阶段 `st` 的前提下，证明从深度 0 与 `st` 重起满足 `Run (carryNineRule p) dir 0 st rows` 当且仅当 `rows = t.cuts.drop k`。

9. **未决。** 「连接段最完美」的第二准则：缺受锁的偏好族定义，按总计划第 5.2 节与票面约定登记为开放项，不阻塞关票。

### 阶梯读数

第一级（`gemini-4-neon`，`thought_level: high`）：尝试 12 条，证出 12 条，都在第一轮；第二级与第三级各尝试 0 条。11 条见证文件定理（`CarryNineWitnesses` 8 条、`CarryNineBoundaryWitnesses` 3 条）随冻结件入库，不计入证明阶梯。出处：https://github.com/Newchanlun/NewChanlun/issues/2667#issuecomment-7525747561 。

### 入库与核验

PR #2682，squash 提交 {{SQUASH_2682}}；独审评论：{{REVIEW_2682}}。本票新增文件：`formal_math/Chan/Proofs/CarryNineBasics.lean`（12 条公开定理、3 个公开定义）、`formal_math/ChanTest/CarryNineWitnesses.lean`（8 条公开定理）与 `formal_math/ChanTest/CarryNineBoundaryWitnesses.lean`（3 条公开定理）。

### 留给后续

- 第 6 项未决：九段进位区间 `[4015, 4122]` 内核判例缺仓内行情与端点数据出处，等补齐可溯源输入数据后再落见证。
- 第 9 项开放项：「连接段最完美」的第二准则缺受锁的偏好族定义，等后续声明评审定型，不阻塞本票关票。
- 已登记的默认参数档现象：在手给带向上进入段的 8 段上涨折线 `[0, 10, 6, 9, 7, 20, 16, 19, 17]` 上，默认参数档将其判为升级（`carryClass … 0 8 = some 1`），而 `.requireEntry` 档不升级；是否调整默认参数档语义，等后续声明评审裁定。
