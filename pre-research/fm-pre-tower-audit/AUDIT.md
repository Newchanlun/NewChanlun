# 独立审计报告：规范塔「塔顶只查起点 0」（T1–T11、D1–D3）

- **审计角色**：非作者独立审查（只读核验受审目录，未改任何原件，未碰 Git 分支/PR/票）
- **核验时间（UTC）**：2026-12-03 23:29 – 23:45 UTC（早于硬性截止 2026-12-04 01:30 UTC / 10:30 KST）
- **受审对象（只读）**：
  - 交付目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-canonical-tower-top0/`（核心源码 `NEW4/ChanExplore/TopZero.lean`）
  - 前序目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-canonical-tower/`（`NEW4/ChanExplore/{Greedy,Rules}.lean`、`REPORT.md`）
  - 锁定定义原件：`/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Defs/`
- **独立复跑目录**：`/Volumes/AgentStorage/fm/tmp/fm-pre-tower-audit/`（APFS `cp -cR` 克隆 `NEW4` 与独立草稿 `scratch-swap`；开工可用 13 GiB，收尾可用 12 GiB，除克隆 `packages` 外净增 97 MiB，远低于 4 GiB 上限）

## 总体结论

**核心 Lean 证明成立、无作弊与构建卫生问题，但存在多处范围、语义或调用前提上的表述须加限定。**

- **T1–T11**：支持 **6** 条（T1, T2, T3, T7, T8, T11）；支持但须加限定 **5** 条（T4, T5, T6, T9, T10）；不支持 **0** 条。
- **D1–D3**：支持 **0** 条；支持但须加限定 **3** 条（D1, D2, D3）；不支持 **0** 条。

---

## 一、逐条主张判定表（T1–T11、D1–D3）

| 编号 | 结论 | 证据文件与行号 | 限定语或反例 |
|---|---|---|---|
| **T1** | 支持 | `2296-new4/NEW4/Chan/Defs/Level/Canonical.lean:33-40`；`fm-pre-canonical-tower-top0/NEW4/ChanExplore/TopZero.lean:10-16`；`logs/audit-env.log:215-218` | 无额外限定。两者详化签名（含宇宙参数 `u`）一致，定义体仅塔顶末项由 `(List.range top.items.length).all (fun i => ...)` 换成 `(r.ends levels.length top.items [] 0).isEmpty`，其余逐字相同；空段列上均返回 `true`。 |
| **T2** | 支持 | `TopZero.lean:22-40`；`logs/audit-checks.log:25` | 无额外限定。`z1` 对任意 `LevelTower r dir base`（不需 `ValidDecomp` 或规则前提）证得 `IsLocalCanonical t = true → IsTopZeroCanonical t = true`，公理 `[propext, Quot.sound]`。 |
| **T3** | 支持 | `TopZero.lean:78-81`；`Greedy.lean:124-156`；`logs/audit-checks.log:26` | 无额外限定（与签名一致，固定同一 `(P, LinearOrder P, r, dir, base)` 下任意两座满足 `IsTopZeroCanonical` 的 `LevelTower` 切点相同，不需 `DeterministicRule`/`InterfaceLaws`/`ValidDecomp`）。 |
| **T4** | **支持但须加限定** | `TopZero.lean:88-127`；`logs/audit-checks.log:27` | 须限定：①「合法块至少三段」`hmin`（及 `DeterministicRule r`）须对当前价格类型 `P` 的**所有层深 `k`、一般段列 `List (Seg P)`（不限交替 `AltSeq`）及任意 `past`**成立；②「每个输入」指任意底层交替段列 `base : AltSeq P`，构造出的 `TopZeroDecomp` 允许为空塔 `[]`。 |
| **T5** | **支持但须加限定** | `TopZero.lean:84-86,134-205`；`Chan/Defs/Level/NoCap.lean:25`；`logs/audit-env.log:219-224` | 须限定：① `carry_minThree` 仅证于默认参数 `CarryNineParams.default`，非任意 `CarryNineParams`；② `sameLevel_minThree` 为条件定理，需子规则满足 `MinThree sub`；③ `nocap_minThree` 受锁定 `noCapRule : BlockRule.{0}` 约束，价格类型量化于 `Type 0`（其余两项宇宙多态）。三者对 `k` 与一般 `List (Seg A)` 确均全称、无交替/共端限制。 |
| **T6** | **支持但须加限定** | `TopZero.lean:211-254`；`Chan/Defs/Limits/Liveness.lean:51-55`；`scripts/AuditChecks.lean:44-53` | 须限定：①「不需要 `InterfaceLaws`」仅指**证明** `z4_*`（`spec_topZero` 忽略 `_laws`）以及无前件变体 `z4_*_all`（`TopZeroUnique`）；`CanonicalUniqueSpec` 自身类型仍含 `InterfaceLaws rule → ...`，若下游仅经 `z4_*` 取塔仍须先证尚未证明的 `InterfaceLaws`；② `CanonicalUniqueSpec` 不约束传入的 `canonical` 谓词（本审计 `spec_trivial_empty` 证得连 `t.cuts = []` 对任意规则都是定理），传入新谓词弱于原意；③ `z4_nocap*`/`z4_sameLevel_nocap*` 限于 `Type 0`，`z4_carry*` 限于 `CarryNineParams.default`。 |
| **T7** | 支持 | `TopZero.lean:257-260`；`logs/audit-checks.log:41` | 无额外限定。`z5` 组合 `z1` 与 `z2`，固定 `(r, dir, base)` 下任给旧规范塔与新规范塔即得 `old.sameCuts new`（无需 `ValidDecomp` 或规则前提）。 |
| **T8** | 支持 | `TopZero.lean:276-305`；`Rules.lean:267-283`；`WITNESSES.log:1-4`；`scripts/AuditChecks.lean:162-167,354-362` | 附注：`z6_carry`/`z6_nocap`/`z6_sameLevel` 内核证得空塔存在且切点唯一，旧无塔性由 `Rules.lean:272-277`（`missing_C/N/S`）证得；`ends(1)` 具体值 `[(6,0)]`/`[(6,0)]`/`[(4,0)]` 在交付中为 `#eval`，本审计已通过 `t8_ends1_proved` 以 `decide` 核实；`z6_sameLevel` 量化任意 `sub : BlockRule.{0}`（`k=0` 不读 `sub`）。 |
| **T9** | **支持但须加限定** | `AuditDeps.lean:15-37`；`lakefile.toml:4`；`logs/audit-env.log:1-83`；`logs/swap-build.log`、`logs/swap-greedy.log` | 须限定：① 36 模块指 `Chan/` 目录内 `.lean` 文件（不含根 `Chan.lean` 0 声明；扩至 `Chan`+`ChanTest`+`ChanDyn`+`ChanChallenge` 共 44 模块、3,738 常量，引用数仍为 3 与 0）；② **不含默认构建目标 `ChanExplore`（7 模块）**：若计入 `ChanExplore`，`IsLocalCanonical` 另有 13 个引用者（共 16 个）、`CanonicalUniqueSpec` 有 7 个引用者，且替换后默认 `lake build` 因 `ChanExplore.Greedy` 4 处类型不合失败；③「不依赖全起点条款」仅指可编过，`IsCanonical`/`LocalCanonicalDecomp` 的外延与文档语义会随之改变。 |
| **T10** | **支持但须加限定** | `Greedy.lean:194-199,384-399,400-480`；`Rules.lean:81,272-277`；`TopZero.lean:78,115`；`scripts/AuditChecks.lean:339-352` | 须限定：① 仅**结论**成立，原 `Greedy.lean` 证明体在替换 `IsLocalCanonical` 后于 `:194,:396,:463,:474` 编译报错（`Rules.lean` 的 `badTop_empty`/`missing_*` 则变为假命题）；② `TopZero.lean` 未在 Lean 中直接对 `Greedy.Trace` 证 G2 失效定理，本审计已在 `AuditChecks.lean` 补证 `g2_counterexample_C/N/S`（`LHS → RHS` 失效，`RHS → LHS` 仍由 `g2 + z1` 成立）。 |
| **T11** | 支持 | `logs/build.log`、`logs/build-wfail.log`；`logs/audit-env.log:113-190`；`logs/defs-ref.sha256`、`logs/defs-src.sha256` | 附注：作者 `AuditDeps.lean:55` 仅查 `ci.isPartial \|\| ci.isUnsafe`（单靠它查不出 Lean 4 降级为 `.opaqueInfo` 的 `partial def`），但本审计已独立核对全部 `.opaqueInfo`（仅标准库 `Lean.opaqueId`、`String.Internal.append`）、`defnInfo.safety`、`implemented_by`、`extern` 及全包源码 grep，确认无用户 `partial`/`unsafe`/`sorry`/`native_decide`，且 27 个 `Chan/Defs` 文件逐字节与原件一致。 |
| **D1** | **支持但须加限定** | `TopZero.lean:208-224`；`Tower.lean:43-59`；`CutChain.lean:11-27`；`Rule.lean:26-28`；`scripts/AuditChecks.lean:13-41` | 须限定：①「三条规则」在 Lean 中仅覆盖 `carryNineRule CarryNineParams.default`、`noCapRule`（`Type 0`）与 `sameLevelRule d sub`（`sub` 须具 `DeterministicRule`+`MinThree`，实例化为前两者）；②「每个输入」指底层 `AltSeq P`，「规范塔」指 `TopZeroDecomp`（**包含空塔 `[]`**）；③ `TopZero.lean` 字面证的是 `sameCuts` 唯一，但本审计已证 `topZeroDecomp_eq_of_sameCuts`（仅 `[propext]`），在 Lean 类型内确实等价于「恰有一座 `TopZeroDecomp`」（不含塔外 `StageLedger` 数据字段）。 |
| **D2** | **支持但须加限定** | `Liveness.lean:51-55`；`Canonical.lean:33,54,100`；`TopZero.lean:227-254`；`scripts/AuditChecks.lean:44-53` | 须限定：形式上确实可不改受锁文件证出 `CanonicalUniqueSpec ... IsTopZeroCanonical`，但**不能说直接完成规范塔落地**——① 受锁默认名 `IsLocalCanonical`、`IsCanonical`（#2320 裁定二）、`LocalCanonicalDecomp` 仍维持旧定义，不改则造成双口径分叉；② `CanonicalUniqueSpec` 不约束传入谓词强弱（连 `cuts = []` 都可过 `spec_trivial_empty`），过此 spec 不等于满足原语义意图；③ `CanonicalUniqueSpec` 仍以未证的 `InterfaceLaws rule` 为前件，下游经它取塔仍会卡住（无前件取塔须走 `TopZeroUnique`）。 |
| **D3** | **支持但须加限定** | `TopZero.lean:276-293`；`Rules.lean:267-277`；`scripts/AuditChecks.lean:169-337` | 须限定：① Lean 中对三条规则各证了**一个具体空塔见证**（对存在命题「可以是空塔」在默认九段、无上限、`sameLevelRule 0` 上充分，但 `TopZero.lean` 未证非默认 `CarryNineParams` 及 `d ≥ 1` 同级别规则；本审计补证了 `sameLevel_succ_empty_carry` 覆盖 `d+1`）；② **并非所有恢复出来的塔都是空塔**：默认九段（22 段 `bC22`）、无上限（28 段 `bN28`）与 `sameLevelRule 1`（13/17 段 `bS1C`/`bS1N`）均存在非空恢复塔（失败在深度 1 塔顶），仅 `sameLevelRule 0` 全称必然恢复为空塔（`sameLevel0_no_nonempty_recovered`）；③「从起点 0 起什么都没完成」发生在**当前塔顶层 `levels.length`**（深度 0 时为空塔，深度 `≥ 1` 时为非空塔）。 |

---

## 二、封闭阻断检查清单（1–9 逐项回答）

### 1. 定理陈述一致性与 `CanonicalUniqueSpec` 语义核查

- **陈述核对**：通过 Python 脚本逐块比对 `fm-pre-canonical-tower-top0/REPORT.md:101-212` 摘录的 31 段 Lean 声明与 `NEW4/ChanExplore/TopZero.lean`，**31/31 逐字一致，零篡改**。但自然语言转述（T4/T5/T6/D1/D2/D3）有范围省略，已在表一标出。
- **`CanonicalUniqueSpec` 原定义**（`Chan/Defs/Limits/Liveness.lean:51-55`）：
  ```lean
  def CanonicalUniqueSpec (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
      (extractBase : History P → AltSeq P)
      (canonical : (h : History P) → LevelTower rule dir (extractBase h) → Prop) : Prop :=
    InterfaceLaws rule → ∀ h, ∃ a : CanonicalDecomp rule dir (extractBase h) (canonical h),
      ∀ b : CanonicalDecomp rule dir (extractBase h) (canonical h), a.val.sameCuts b.val
  ```
  - 它断言的是**带前件 `InterfaceLaws rule → ...` 的「存在性 + 切点唯一性（`sameCuts`）」两者**（其中 `CanonicalDecomp` 要求 `ValidDecomp t = true ∧ canonical h t`，`Canonical.lean:95-97`）。
  - 唯一性字面写在 `sameCuts`（`a.cuts = b.cuts`）上，而非 `a = b`（但见第 2 项，在 Lean 中两者等价）。
- **传入 `IsTopZeroCanonical` 后的含义与原意对照**：
  - 原 `IsLocalCanonical`（`Canonical.lean:30-40`）的文档与代码均要求最高层对**所有局部起点 `i < top.items.length`** 均不可再成块；传入 `IsTopZeroCanonical`（`TopZero.lean:10-16`）后，仅要求最高层局部起点 `0` 不可成块，允许最高层 `i ≥ 1` 仍有合法块。语义严格变弱。
  - 更根本的是：`CanonicalUniqueSpec` 把 `canonical` 留给调用方且未加任何下界约束。本审计在 `scripts/AuditChecks.lean:44-53` 证得 `spec_trivial_empty`（公理 `[propext, Quot.sound]`）：连平凡谓词 `fun _ t => t.cuts = []` 对任意 `BlockRule` 都使 `CanonicalUniqueSpec` 成为定理。因此「满足 `CanonicalUniqueSpec`」本身不能替代对新规范语义强度的审查。
  - 此外，`spec_topZero`（`TopZero.lean:227-231`）证明体确实忽略 `_laws`，但 `CanonicalUniqueSpec` 类型里仍保留 `InterfaceLaws rule → ...`；外部调用方若想在未证 `InterfaceLaws` 时取塔，不能用 `z4_*`，必须用 `z4_*_all`（`TopZeroUnique`）。

### 2. 「唯一」的含义：`sameCuts` 与塔相等

- 逐一检查组成 `TopZeroDecomp r dir base` 的全部结构体字段：
  - `CutChain n`（`Chan/Defs/Alt/CutChain.lean:11-16`）：`marks : List Nat`（数据），其余 `nonempty`、`increasing`、`bounded` 全在 `Prop`。
  - `NestedCuts n`（`CutChain.lean:24-27`）：`rows : List (CutChain n)`（数据），`nested` 在 `Prop`。
  - `LevelTower r dir base`（`Chan/Defs/Level/Tower.lean:43-46`）：`partition : NestedCuts base.items.length`（数据），`anchored` 与 `realized` 全在 `Prop`。
  - `CanonicalDecomp` / `TopZeroDecomp`（`Canonical.lean:95-97`、`TopZero.lean:18-19`）：子类型谓词 `ValidDecomp t = true ∧ IsTopZeroCanonical t = true` 在 `Prop`。
  - `CoarseDirPolicy`（`Chan/Defs/Level/Rule.lean:26-28`）：仅单一构造子 `.firstSegment`（本审计 `coarseDirPolicy_eq` 零公理证得 `∀ d1 d2, d1 = d2`）。
- **结论**：在 Lean 4 内核中（由于 `Prop` 的定义级证明无关性），固定 `(P, LinearOrder P, r, dir, base)` 时，**两座 `sameCuts` 相同的 `LevelTower`（及 `TopZeroDecomp`）不可能在任何字段上不同**，`stages?` 与 `closingDir?` 也是 `cuts` 的确定性函数。本审计已在 `scripts/AuditChecks.lean:13-37` 直接证得：
  - `levelTower_eq_of_sameCuts : a.sameCuts b → a = b`（公理仅 `[propext]`）
  - `topZeroDecomp_eq_of_sameCuts : a.val.sameCuts b.val → a = b`（公理仅 `[propext]`）
- 注：`Tower.lean:55` 与 `REPORT.md:42` 写「不比较证书」指的是 `sameCuts` 的句法定义只比 `a.cuts = b.cuts`；而真正带有非 `Prop` 额外数据字段的证书位于 `LevelTower` 之外的 `StageLedger` / `Decomposition`（`Chan/Defs/Signal/Phase.lean:36-62`，含 `price`、`completed`、`centers`、`origin`，由外部 `certify` 传入）。
- **D1 措辞是否要改**：**要改**，但主要原因不是 `sameCuts` 推不出塔相等（数学上可推出，只是原文件未陈述 `a = b`），而是须补明：① 三条规则的具体参数/子规则/宇宙范围（`CarryNineParams.default`、`noCapRule : BlockRule.{0}`、`sameLevelRule d sub` 需子规则前提）；② 输入为底层 `AltSeq P`；③ 所得唯一规范塔是 `TopZeroDecomp`，**允许空塔 `[]`**。

### 3. 空虚性检查

- **`stages? = none` 分支**：`ValidDecomp`（`Canonical.lean:17`）与 `IsTopZeroCanonical`（`TopZero.lean:12`）在 `none` 分支均返回 `false`，且 `LevelTower.realized`（`Tower.lean:46`）保证 `stages?` 恒为 `some`，不存在因还原失败平凡成立的漏洞。
- **空塔是否对任意输入都合格**：**否**。本审计在 `scripts/AuditChecks.lean:57-73` 证得全称定理：
  - `emptyTower_rejected`：只要 `r.ends 0 base.items [] 0 ≠ []`，就有 `IsTopZeroCanonical (emptyTower r dir base) = false`。
  - `topZero_nonempty_of_ends`：只要 `r.ends 0 base.items [] 0 ≠ []`，任何 `a : TopZeroDecomp r dir base` 必有 `a.val.cuts ≠ []`。
- **具体非空正例核验**（`scripts/AuditChecks.lean:94-154`）：取 6 段交替共端折线 `bPos = prices [0, 2, 0, 1, 0, 3, 2]`（`bPos_zigzag` 内核已证）：
  - **默认九段（`pos_checks_carry`）**：`IsTopZeroCanonical emptyTower = false`（空塔被拒）；显式非空塔 `tPosC`（`cuts = [[0, 5]]`）满足 `ValidDecomp = true ∧ IsLocalCanonical = true ∧ IsTopZeroCanonical = true`；所有 `TopZeroDecomp`（含 `z3`/`z4_carry_all` 构造出的塔）均必有 `cuts = [[0, 5]]`，非空且与旧塔相同。
  - **无上限（`pos_checks_nocap`）**：空塔被拒（`false`）；`tPosN`（`cuts = [[0, 5]]`）新旧皆规范；所有 `TopZeroDecomp` 必为 `[[0, 5]]`。
  - **同级别 0（`pos_checks_sameLevel`）**：空塔被拒（`false`）；`tPosS`（`cuts = [[0, 3]]`）新旧皆规范；所有 `TopZeroDecomp` 必为 `[[0, 3]]`。
- **空底列边界**（`emptyBase_both`，`AuditChecks.lean:156-159`）：`base.items = []` 时新旧规范对空塔均为 `true`。
- **`CanonicalUniqueSpec` 假前件空虚性**：`spec_topZero` 忽略 `_laws` 且 `z4_*_all` 无前件直接证出结论，不依赖 `InterfaceLaws` 为假。

### 4. `z3` 两前提对三条规则的证出与传递链核查

逐条追踪 `TopZero.lean:211-254` 到生产定义的完整链条（无 `sorry`、无白名单外公理、无未展开假设）：
- **默认九段**（`z4_carry_all` `:211`, `z4_carry` `:233`）：
  - 前提 1：`carry_det : DeterministicRule (carryNineRule CarryNineParams.default)`（`Rules.lean:218-246`，直接展开 `CarryNine.lean:144-187` 的 `carryScore`/`carryClass`）。
  - 前提 2：`carry_minThree : MinThree (carryNineRule CarryNineParams.default)`（`TopZero.lean:134-143`，经 `score_info` 与 `firstSeed_ge` 直接展开 `carryClass` 第 147 行 `j < seed + 3`）。
- **无上限**（`z4_nocap_all` `:214`, `z4_nocap` `:238`）：
  - 前提 1：`nocap_det : DeterministicRule noCapRule`（`Rules.lean:62-76`，直接展开 `NoCap.lean:17-27` 的 `completesUncapped`）。
  - 前提 2：`nocap_minThree : MinThree noCapRule`（`TopZero.lean:182-197`，经 `firstOnlineBreakOrExpand?` → `scan_minThree` `:153-180` → `window_start` `:145-151` & `firstSeed_ge` `:129-132`，直接展开 `CarryNine.lean:85-105` 与 `Center.lean:138-139` 的 `z.start + 3 ≤ k`）。
- **同级别规则**（`z4_sameLevel*` `:218-224,242-254`）：
  - 前提 1：`sameLevel_det`（`Rules.lean:250-261`，直接展开 `SameLevel.lean:16-20`，`k < d` 委派 `sub`，`k = d` 唯一强制 `j = i+3`，`k > d` 为 `none`）。
  - 前提 2：`sameLevel_minThree`（`TopZero.lean:199-205`，直接展开 `SameLevel.lean:18`）。
  - 全部由 `z4_sameLevel_carry*` 与 `z4_sameLevel_nocap*` 用上述两条已证前提实例化，零桥接缺口。

### 5. T5 的全称范围核查

- `MinThree` 原文（`TopZero.lean:84-86`）：
  ```lean
  def MinThree (r : BlockRule.{u}) : Prop :=
    ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat)
      (i j sc : Nat), r.rank k xs past i j = some sc → i+3 ≤ j
  ```
- **层深 `k` 与段列 `xs`**：确为全称量化 `k : Nat` 与一般段列 `xs : List (Seg A)`，**没有任何 `AltSeq`、方向交替（`IsChain (·.dir ≠ ·.dir)`）、端点相接（`zigEnd = zigStart`）或来源单调限制**，`past`、`i`、`j`、`sc` 亦全称。
- **实际边界限制**（见 T5 限定语）：① `carry_minThree` 固定为 `CarryNineParams.default`；② `nocap_minThree` 中 `u = 0`（`A : Type`），源自锁定 `NoCap.lean:25` 的 `noCapRule : BlockRule.{0}`；③ `sameLevel_minThree` 以 `hs : MinThree sub` 为前提。

### 6. T8 复跑求值与「旧无塔、新非空」输入探索

- **三个旧无塔见证独立复跑**（`scripts/AuditChecks.lean:162-167,354-362`，输出见 `logs/audit-checks.log:21-24`）：与 `WITNESSES.log` 逐字一致，并经 `t8_ends1_proved` 以 `decide` 内核证明：
  - 默认九段 `bC = [0,2,0,3,2,3,0,1]`：`cuts=[]`, `Valid=true`, `Old=false`, `New=true`, `ends(0)=[]`, `ends(1)=[(6,0)]`。
  - 无上限 `bN = [0,1,0,3,2,3,0,1]`：`cuts=[]`, `Valid=true`, `Old=false`, `New=true`, `ends(0)=[]`, `ends(1)=[(6,0)]`。
  - 同级别 0 `bS = [1,0,3,2,3]`（委托无上限或默认九段均同）：`cuts=[]`, `Valid=true`, `Old=false`, `New=true`, `ends(0)=[]`, `ends(1)=[(4,0)]`。
- **「旧规范无塔、新规范下塔非空」输入（全部为严格交替共端 `Zigzag`，均在 `scripts/AuditChecks.lean` 由 Lean 内核证明）**：
  1. **默认九段（存在）**：22 段折线 `bC22 = [18,14,16,1,10,7,19,18,19,3,6,3,9,8,15,12,19,18,19,16,18,12,15]`（通过 `scripts/find_nonempty.cpp` 随机搜索发现，`AuditChecks.lean:231-234,274-283` 内核证 `recovered_C22`）：
     - `Zigzag = true`、`¬ Nonempty (LocalCanonicalDecomp D .firstSegment bC22)`；
     - 唯一新规范塔非空：`cuts = [[0,3,6,9,12,16,21]]`（`ValidDecomp = true`、`IsTopZeroCanonical = true`）；
     - 深度 1 塔顶（6 段）：`ends(0) = []`，`ends(1) = [(5, 0)]`（故旧规范在深度 1 拒之，新规范保留 1 行）。
  2. **无上限（存在）**：28 段折线 `bN28 = [7,14,11,13,12,19,14,17,3,16,11,12,2,15,5,8,4,6,1,4,1,12,4,19,9,12,10,15,14]`（`AuditChecks.lean:236-239,285-295` 内核证 `recovered_N28`）：
     - `Zigzag = true`、`¬ Nonempty (LocalCanonicalDecomp noCapRule .firstSegment bN28)`；
     - 唯一新规范塔非空：`cuts = [[0,5,10,14,18,23,27]]`；
     - 深度 1 塔顶（6 段）：`ends(0) = []`，`ends(1) = [(5, 0)]`。
  3. **同级别规则（按目标深度 `d` 严格分界）**：
     - **`d = 0`（`sameLevelRule 0 sub`）：全称不存在**（不是搜索未找到，而是数学不可能）。本审计在 `AuditChecks.lean:169-211` 内核证明 `sameLevel0_no_nonempty_recovered`：对任意 `sub` 与任意 `base : AltSeq P`，任何非空 `TopZeroDecomp` 升层后处于深度 `levels.length ≥ 1 > 0`，此时 `sameLevelRule 0 sub` 在所有起点上 `ends` 恒空，故该非空塔**必已满足旧规范**；因此凡旧无塔输入，新规范塔必为 `[]`。
     - **`d = 1`（`sameLevelRule 1 sub`）：存在**。取前序报告 `fm-pre-canonical-tower/REPORT.md:85-86` 的 13 段与 17 段折线，在 `AuditChecks.lean:219-229,255-272` 内核证得 `recovered_S1C` 与 `recovered_S1N`：
       - `sameLevelRule 1 D`：13 段 `bS1C = [13,17,14,27,18,20,0,1,0,10,6,15,1,2]` → 旧无塔，新规范唯一非空塔 `cuts = [[0,3,6,9,12]]`（深度 1 塔顶 `ends(0) = []`, `ends(1) = [(4, 0)]`）。
       - `sameLevelRule 1 noCapRule`：17 段 `bS1N = [40,50,42,48,32,36,33,35,24,29,25,28,16,20,17,27,8,12]` → 旧无塔，新规范唯一非空塔 `cuts = [[0,4,8,12,16]]`（深度 1 塔顶 `ends(0) = []`, `ends(1) = [(4, 0)]`）。

### 7. T9 全包引用清点与草稿替换复现

使用独立脚本 `scripts/AuditEnv.lean` 载入全部 51 个模块（含私有常量与生成项，反向传递闭包覆盖别名与结构体字段），并对照文本 `grep`（日志见 `logs/audit-env.log`）：
- **模块计数**：
  - `Chan/` 目录下确为 **36** 个模块（`Audit/Literal/` 4 + `Defs/` 27 + `Hypotheses/` 1 + `Proxy/` 3 + `Smoke` 1，共 3,632 常量）。
  - 加上包根 `Chan.lean`（1，仅 `public import Chan.Smoke`，0 声明）、`ChanTest`（1）、`ChanDyn`（5）、`ChanChallenge`（1），所有非探索目标共 **44** 个模块、3,738 常量。
  - `ChanExplore`（含根 `ChanExplore.lean`）共 **7** 个模块（合计 51 模块、4,058 常量），且列在 `lakefile.toml:4` 的 `defaultTargets` 内。
- **引用者计数**：
  - 在 `Chan/` 36 模块及全部 44 非探索模块中（两次扫描结果完全相同，`logs/audit-env.log:1-36`）：
    - `IsLocalCanonical`：**3 个**——`IsCanonical`（直接，`Canonical.lean:54`）、`isLocalCanonical_eq_of_sameCuts`（直接，`Canonical.lean:43`）、`LocalCanonicalDecomp`（经 `IsCanonical` 间接，`Canonical.lean:100`）。
    - `IsCanonical`：**1 个**——`LocalCanonicalDecomp`（直接）。
    - `LocalCanonicalDecomp`：**0 个**。
    - `CanonicalUniqueSpec`：**0 个**。
    - （参考：`CanonicalDecomp` 有 2 个引用者：`LocalCanonicalDecomp`、`CanonicalUniqueSpec`。）
  - 计入 `ChanExplore`（全部 51 模块，`logs/audit-env.log:37-83`）：
    - `IsLocalCanonical`：**16 个**（新增 13 个：`Greedy` 6 个含 `IsLocalCanonical.eq_1`、`Rules` 4 个、`TopZero` 3 个）。
    - `CanonicalUniqueSpec`：**7 个**（`Greedy.localSpec` 与 `TopZero` 的 `spec_topZero`/`z4_*` 共 6 条）。
- **草稿替换复现**（`/Volumes/AgentStorage/fm/tmp/fm-pre-tower-audit/scratch-swap`，仅替换 `Canonical.lean:39-40`）：
  - `lake build --wfail Chan ChanTest ChanDyn ChanChallenge`：退出码 0，3,623 jobs，零警告（重编 `Canonical`、`Liveness`、`Dynamics`，日志 `logs/swap-build.log`）。
  - `lake build ChanExplore.Oracle`：退出码 0（仅 `import` 未引用 `IsLocalCanonical`，日志 `logs/swap-oracle.log`）。
  - `lake build ChanExplore.Greedy`：预期失败，与作者 `SWAP.greedy.log` 一致在 `:194`、`:396`、`:463`、`:474` 报 4 处类型不合（日志 `logs/swap-greedy.log`）。

### 8. 构建卫生与完整性核查

- **干净重编**：在 `/Volumes/AgentStorage/fm/tmp/fm-pre-tower-audit/NEW4` 删除 `ChanExplore/{TopZero,Greedy,Rules,Oracle,Witnesses}` 的 `.olean`/`.ilean`/`.c`/`.setup.json` 后分别执行：
  - `lake build --no-ansi`：退出码 0，3,638 jobs，无警告（`logs/build.log`）。
  - 再次删缓存后 `lake build --wfail --no-ansi`：退出码 0，3,638 jobs，零警告（`logs/build-wfail.log`）。
- **全文关键词检索**（`fm-pre-canonical-tower-top0/NEW4` 全部 `.lean` 文件，不含 `.lake`）：
  - `sorry`、`admit`、`axiom`（除 `#print axioms`）、`native_decide`、`partial`、`unsafe`、`implemented_by`、`extern`、`opaque`、`ofReduceBool`、`trustCompiler`：**词边界 0 命中**（子串仅命中 `ChanDyn/Well.lean:18,21,45` 的业务字段名 `externalForce`）。
  - `set_option` 仅在 `TopZero.lean:276-277,283-284` 与 `Rules.lean:270-271` 调高 `maxRecDepth`/`maxHeartbeats` 供 `decide` 使用，无安全影响。
- **公理与传递依赖**（`scripts/AuditChecks.lean` + `scripts/AuditEnv.lean`，日志 `logs/audit-checks.log:25-44`、`logs/audit-env.log:179-190`）：
  - 20 条显式公开定理 + 8 条显式私有定理（共 28 条）以及 `ChanExplore.TopZero` 全模块 59 条定理常量（传递闭包 3,517 常量；含定义的 72 常量传递闭包 3,520 常量）：
    - 公理集合严格为 `{propext, Classical.choice, Quot.sound}` 子集。
    - `isPartial = 0`、`isUnsafe = 0`、`nonSafeDefs = 0`。
    - `opaques` 仅 2 项 Lean 标准库内置（`Lean.opaqueId`、`String.Internal.append`）；`implemented_by`（12 项）与 `extern`（51 项）全为 Lean 核心/编译器派生 `.ctorIdx._impl` 与 `Nat`/`Int`/`Array`/`String`/`panicCore` 原语，**无任何用户侧 `partial`/`opaque`/`unsafe`/`implemented_by`/`extern`**。
- **`Chan/Defs` 摘要比对**：对 `2296-new4/NEW4/Chan/Defs` 与 `fm-pre-canonical-tower-top0/NEW4/Chan/Defs` 全部 **27 个文件**重算 `shasum -a 256` 并执行 `diff -ru`，摘要与源码均 100% 逐字节相同（`logs/defs-ref.sha256`、`logs/defs-src.sha256`）。

### 9. D3 如实性核查（「三条规则都如此」的证据程度）

- 「恢复出来的塔**可以是**空塔」是**存在命题**；对于 `carryNineRule CarryNineParams.default`（`bC`）、`noCapRule`（`bN`）与 `sameLevelRule 0 sub`（`bS`），`TopZero.lean:278-293`（`z6_*`）与 `Rules.lean:272-277`（`missing_*`）确实各给出了 1 个内核证明的具体见证，因此**对这三个具体规则实例而言，Lean 确实已经支持了「可以是空塔」**（尽管证据形态确实是三个具体见证，而非关于「何时恢复为空塔」的刻画定理）。
- **但三处必须如实限定**：
  1. `TopZero.lean` 没有证 `carryNineRule` 的其他参数组合，也没有证目标深度 `d ≥ 1` 的同级别规则的空塔恢复（虽然易证：本审计 `sameLevel_succ_empty_carry` 已在 `AuditChecks.lean:318-337` 补证对任意 `d : Nat`，`sameLevelRule (d+1) D` 在 `bC` 上同样旧无塔、新为空塔）。
  2. 不能由此误读为「恢复出来的塔都是空塔」：如第 6 项所示，默认九段（22 段 `bC22`）、无上限（28 段 `bN28`）和深度 1 同级别（13/17 段 `bS1C`/`bS1N`）均已内核证得存在**非空**恢复塔；唯有 `sameLevelRule 0` 必然全部恢复为空塔。
  3. D3 后半句「存在性是靠承认『从起点 0 起什么都没完成』换来的」应对齐到**当前塔顶层 `levels.length`**（包含深度 0 致空塔，也包含深度 `≥ 1` 塔顶局部起点 0 无块尾致非空塔）。

---

## 三、独立复跑命令与产物清单

全部产物位于 `/Volumes/AgentStorage/fm/tmp/fm-pre-tower-audit/`：

| 用途 | 命令 | 结果与日志 |
|---|---|---|
| 空间检查与 APFS 克隆 | `df -h /Volumes/AgentStorage`；`cp -cR .../fm-pre-canonical-tower-top0/NEW4 .../fm-pre-tower-audit/NEW4` | 13 GiB → 12 GiB 可用；除 `packages` 净增 97 MiB |
| 干净重编（默认 + `--wfail`） | 删 `ChanExplore/*` 构建产物后运行 `lake build --no-ansi` 与 `lake build --wfail --no-ansi` | 两次均退出码 0，3,638 jobs，0 警告（`logs/build.log`、`logs/build-wfail.log`） |
| 全文卫生扫描 + `Chan/Defs` 校验 | `grep -n -E ...` 全包扫描；`shasum -a 256` 与 `diff -ru` 对比 27 文件 | 0 作弊命中；27/27 逐字节一致（`logs/defs-ref.sha256`、`logs/defs-src.sha256`） |
| 全包常量依赖 + 传递闭包审计 | `lake env lean --run scripts/AuditEnv.lean <36 Chan> SEP <8 Other> SEP <7 Explore>` | 退出码 0；核实 36/44/51 模块引用数、59 定理/3,517 常量闭包、公理/opaque/safety/extern（`logs/audit-env.log`） |
| 非空恢复塔搜索 | `clang++ -O3 -std=c++17 scripts/find_nonempty.cpp -o scripts/find_nonempty && ./scripts/find_nonempty` | 找到 22 段 C 与 28 段 N 深度 1 失穷尽折线（`logs/find-nonempty.log`） |
| Lean 内核综合核验 | `lake env lean scripts/AuditChecks.lean` | 退出码 0，0 警告，0 `sorryAx`；证出 `eq_of_sameCuts`、`spec_trivial_empty`、`emptyTower_rejected`、`pos_checks_*`、`sameLevel0_no_nonempty_recovered`、`recovered_{S1C,S1N,C22,N28}`、`sameLevel_succ_empty_carry`、`g2_counterexample_*`、`t8_ends1_proved` 及全部 20 公开定理公理复核（`logs/audit-checks.log`） |
| 独立草稿替换编译 | 在 `scratch-swap/` 替换 `Canonical.lean:39-40` 后运行 `lake build --wfail Chan ChanTest ChanDyn ChanChallenge`、`ChanExplore.Oracle`、`ChanExplore.Greedy` | 非探索目标与 `Oracle` 退出码 0；`Greedy` 4 处预期报错（`logs/swap-build.log`、`logs/swap-oracle.log`、`logs/swap-greedy.log`） |

---

## 四、未覆盖项

1. **不做语义裁定**：按审计边界，未评判工程/教义上是否应该将规范塔顶层从全起点改为只查起点 0。
2. **未补证 `InterfaceLaws`**：三条规则的完整五项 `InterfaceLaws` 实例不在本轮交付也不在本审计范围内。
3. **非默认 `CarryNineParams` 参数组合**：未对 `CarryNineParams` 除 `.default` 之外的参数组合验证 `DeterministicRule`、`MinThree` 或空塔/非空恢复见证。
4. **C / N 非空恢复塔的最小长度**：已内核证得默认九段 22 段（`bC22`）与无上限 28 段（`bN28`）两个真实 `Zigzag` 非空恢复例，未对更短长度（<22 / <28）作穷举下界证明。
