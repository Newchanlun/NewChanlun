VERDICT: BLOCK

# 票 #2487 独审补证与结论草稿非作者核对报告

总评：独审补证 `Audit2487` 的全部 Lean 证明与补充见证经从零重编与独立重算全部成立，K4 在主干 `origin/main` 副本上的落地试编也全部零告警并通过 `fm_audit` 四步门禁；**判 BLOCK 的对象是结论草稿**，因裁定 5 存在事实归属错误（把票 #2487 票面问题误归到研究报告 `REPORT.md` 名下，属「不为真」），另裁定 2 第一条把 `017:52` 与 `017:58` 混为一谈、G9 对 `IsLocalCanonical` 塔顶条款机制表述失准、G10 吸收前导产生偶长非末块过于全称，以及裁定 3 缺 B1 在 B 族内选取的结构理由、裁定 4 对 #2493 现状与 D 外置表达须精确化。全部可按 K3 所附替换文字直接修订后重签。

核对人：gemini-4-neon（原研究执行人，非独审补证与结论草稿作者）
核对基线：研究基线主干 `76b852ba9d1aff378247fbde25e6d690de0356e9`；当前 `origin/main` 为 `dd54bef2deb01520609515d5bbfe3bcec53b15b4`；审计目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-2487-audit/`（镜像提交 `221c85320a21e611a3d3254a8513c50537963dc1`）。

## K1 补证重编与公理核查

### 1. 重编结果与卫生核查

- 基线导出：从 `76b852ba9d1aff378247fbde25e6d690de0356e9` 导出 `formal_math` 主干源码到私有工作目录，合入原研究模块 `ChanExplore.Leading2487.*`（6 个模块）与审计目录全部 6 个 Lean 文件（`AllLaws.lean`、`Declarations.lean`、`Extra.lean`、`Suffix.lean`、`Termination.lean`、`Witnesses.lean`），另加独立元编程核查脚本 `Audit2487/CheckK1.lean`。
- 编译选项：全部 49 个模块（36 个主干依赖模块、6 个研究模块、6 个审计模块、1 个核查模块）在 Lean `v4.36.0` 下以 `-D autoImplicit=false -D relaxedAutoImplicit=false -D linter.unusedVariables=true -D warningAsError=true` 从零编译通过，退出码均为 0，零告警。
- `Audit2487.Declarations` 重跑输出：`自动非安全声明 ChanExplore.Leading2487.Defs ChanExplore.Leading2487.OpUnit.ctorIdx._impl`，`定理 725 定义项 129 非安全项 1`，与 `AUDIT.md` 所记一致。
- `Audit2487.*` 传递公理与安全性核查：枚举 5 个命名空间模块全部 72 个环境常量（含私有与编译器生成项），无任何 `axiom` 声明，无任何 `unsafe` 声明，每条定理与定义的传递公理全部落在 `{propext, Classical.choice, Quot.sound}` 之内。
- 禁用标识符扫描：对全部 6 个审计 `.lean` 源文件扫描 `sorry`、`admit`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`native_decide`、`dbg_trace`、`LCNF`、`set_option debug.skipKernelTC`、`trustCompiler`、`opaque`，命中数为 0。

### 2. `Audit2487` 全部定理名单与完整陈述

公开定理共 9 条，私有定理 1 条（另 `Witnesses.lean` 含 11 条匿名 `example`，全部由 `decide +kernel` 核过）。共用宇宙参数 `u` 与隐式前提 `{P : Type u} [LinearOrder P]`（`lawsAlla`/`lawsAllb`/`lawsAllc` 不依赖 `P`）。

1. `Audit2487.lawsAlla`（`AllLaws.lean`，公理 `[propext, Classical.choice, Quot.sound]`）：
```lean
theorem Audit2487.lawsAlla :
    LawContracts ruleC1aAll.{u} ∧
    LawOrderInvariant ruleC1aAll.{u} ∧
    LawMirrorInvariant ruleC1aAll.{u} ∧
    LawStable ruleC1aAll.{u}
```

2. `Audit2487.lawsAllb`（`AllLaws.lean`，公理 `[propext, Classical.choice, Quot.sound]`）：
```lean
theorem Audit2487.lawsAllb :
    LawContracts ruleC1bAll.{u} ∧
    LawOrderInvariant ruleC1bAll.{u} ∧
    LawMirrorInvariant ruleC1bAll.{u} ∧
    LawStable ruleC1bAll.{u}
```

3. `Audit2487.lawsAllc`（`AllLaws.lean`，公理 `[propext, Classical.choice, Quot.sound]`）：
```lean
theorem Audit2487.lawsAllc :
    LawContracts ruleC1cAll.{u} ∧
    LawOrderInvariant ruleC1cAll.{u} ∧
    LawMirrorInvariant ruleC1cAll.{u}
```

4. `Audit2487.cFinite`（`Extra.lean`，公理 `[propext, Classical.choice, Quot.sound]`）：
```lean
theorem Audit2487.cFinite {P : Type u} [LinearOrder P]
    (d : Nat) (sub : BlockRule.{u}) (hd : DeterministicRule sub) (hm : MinThree sub)
    (dir : CoarseDirPolicy) (base : AltSeq P) :
    LocalCanonicalUnique (ruleC1c d sub) dir base
```

5. `Audit2487.earlyFalse`（`Extra.lean`，公理 `[propext, Classical.choice, Quot.sound]`）：
```lean
theorem Audit2487.earlyFalse {P : Type u} [LinearOrder P]
    (xs : List (Seg P)) (seed j : Nat) (h : xs.length ≤ 5) :
    earlyTimingPullback xs seed j = false
```

6. `Audit2487.shortRank`（`Extra.lean`，公理 `[propext, Classical.choice, Quot.sound]`）：
```lean
theorem Audit2487.shortRank {P : Type u} [LinearOrder P]
    (xs : List (Seg P)) (h : xs.length ≤ 5) (e : EntryPolicy)
    (search : Bool) (past : List Nat) (k i j : Nat) (hj : j ≤ xs.length) :
    (carryNineRule (Audit2487.params e search)).rank k xs past i j =
      ((carrySeed? (Audit2487.params e search) xs (carryStart (Audit2487.params e search) i)).bind
        fun s => if j = s + 3 then some 0 else none)
```

7. `Audit2487.dUnique`（`Suffix.lean`，公理 `[propext, Classical.choice, Quot.sound]`）：
```lean
theorem Audit2487.dUnique {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u}) (dir : CoarseDirPolicy) (b : AltSeq P) :
    ∃! rows, Audit2487.DRows sub dir b rows
```

8. `Audit2487.dNonempty`（`Suffix.lean`，公理 `[propext, Classical.choice, Quot.sound]`）：
```lean
theorem Audit2487.dNonempty {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u}) (dir : CoarseDirPolicy) (b : AltSeq P)
    (rows : List (List Nat)) (h : Audit2487.DRows sub dir b rows) :
    rows ≠ [] ↔ (firstSeedFrom b.items 0).isSome = true
```

9. `Audit2487.cAllNonemptyInput`（`Termination.lean`，公理 `[propext, Classical.choice, Quot.sound]`）：
```lean
theorem Audit2487.cAllNonemptyInput {P : Type u} [LinearOrder P]
    (dir : CoarseDirPolicy) (b : AltSeq P) (h : 0 < b.items.length) :
    ¬ Nonempty (LocalCanonicalDecomp ruleC1cAll dir b)
```

10. 私有辅助定理 `Audit2487.noPositiveRun`（`Termination.lean`，公理 `[propext, Classical.choice, Quot.sound]`）：
```lean
private theorem Audit2487.noPositiveRun {P : Type u} [LinearOrder P]
    {k : Nat} {s : Stage P} {rows : List (List Nat)} {dir : CoarseDirPolicy}
    (hrun : Run ruleC1cAll dir k s rows) (hpos : 0 < s.items.length) :
    False
```

### 3. `Audit2487` 全部定义体

核心定义（`Extra.lean`、`Suffix.lean`）：
```lean
def Audit2487.params (e : EntryPolicy) (search : Bool) : CarryNineParams :=
  ⟨.seeded, .afterNine, e, search⟩

def Audit2487.suffix {P : Type u} [LinearOrder P] (b : AltSeq P) (s : Nat) : AltSeq P :=
  ⟨b.items.drop s, b.alternating.drop s⟩

def Audit2487.DRows {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u}) (dir : CoarseDirPolicy) (b : AltSeq P) (rows : List (List Nat)) : Prop :=
  match firstSeedFrom b.items 0 with
  | none => rows = []
  | some s => ∃ t : LocalCanonicalDecomp (ruleA0 0 sub) dir (Audit2487.suffix b s),
      rows = t.val.cuts.map (List.map (s + ·))
```

见证辅助定义（`Witnesses.lean`）：
```lean
def Audit2487.xs (ps : List Nat) : List (Seg Nat) := segsOfPrices ps

def Audit2487.row (r : BlockRule.{0}) (ps : List Nat) (cs : List (List Nat)) : Bool :=
  let s : Stage Nat := ⟨xs ps, List.range ((xs ps).length + 1)⟩
  match realize .firstSegment s cs with
  | none => false
  | some (ls, t) =>
    ls.zipIdx.all (fun ((v, lc), k) => DeterministicBlocks r k v.items lc) &&
    (r.ends ls.length t.items [] 0).isEmpty

def Audit2487.up (ps cs : List Nat) : List (Seg Nat) :=
  ((Stage.mk (xs ps) (List.range ((xs ps).length + 1))).ascend .firstSegment cs).map
    (fun p => p.2.items) |>.getD []

def Audit2487.dirRanges (ss : List (Seg Nat)) :=
  ss.map fun s => (s.dir, s.range.lo, s.range.hi)

def Audit2487.bn (e : EntryPolicy) (q : Bool) : BlockRule :=
  carryNineRule ⟨.seeded, .afterNine, e, q⟩

def Audit2487.four := [1, 0, 3, 2, 3]
def Audit2487.seed3 := [0, 2, 1, 2]
def Audit2487.no3 := [1, 0, 3, 2]
def Audit2487.aa := ruleA0 0 noCapRule
def Audit2487.bb := ruleB1 0 noCapRule
def Audit2487.aRules : List BlockRule := [aa, ruleA1]
def Audit2487.bRules : List BlockRule := [bb, ruleB2 0 noCapRule, ruleB3 0 noCapRule, ruleB4]
def Audit2487.cRules : List BlockRule := [ruleC1a 0 noCapRule, ruleC1b 0 noCapRule, ruleC1c 0 noCapRule, ruleC1aAll, ruleC1bAll]
def Audit2487.seven := [1, 0, 3, 2, 3, 2, 3, 2]
def Audit2487.ten := [1, 0, 3, 2, 3, 2, 3, 2, 3, 2, 3]
```

## K2 补证与补充见证的含义核对与独立重算

### 1. 四条 `Audit2487` 引用定理核对

1. `Audit2487.cAllNonemptyInput`：
   - 定理含义：对任意线性序载体 `P`、任意粗化方向策略 `dir`、任意非空交替序列 `b : AltSeq P`（`0 < b.items.length`），不存在 `LocalCanonicalDecomp ruleC1cAll dir b`（有限层规范塔）。
   - 与草稿 G5 对照：草稿称「全层版 C1cAll 在任意非空基底上没有有限规范塔（独审 `Audit2487.cAllNonemptyInput`）」，与定理陈述一致。

2. `Audit2487.shortRank`（及草稿 G7 规范塔同切点推论）：
   - 定理含义：对任意线性序段列 `xs`（`xs.length ≤ 5`）、任意 `e : EntryPolicy`、`search : Bool`、`past`、`k`、`i` 和 `j ≤ xs.length`，`carryNineRule (Audit2487.params e search)` 的 `rank k xs past i j` 逐点等于 `(carrySeed? (params e search) xs (carryStart (params e search) i)).bind (fun s => if j = s + 3 then some 0 else none)`。
   - **关于「段数不超过 5 时这两格分别与 A0、B1 的目标深度 0 规范塔同切点」是否有 Lean 定理**：**没有对应的 Lean 定理**。`Audit2487` 仅证明了 `rank` 层面的 `Audit2487.shortRank`（借助 `Audit2487.earlyFalse` 排除途径二），由 `shortRank` 推出 `xs.length ≤ 5` 时与 A0、B1 目标深度 0 规范塔同切点，只是独审报告 `AUDIT.md` R8（第 116 行）的文字推论说明。该推论在数学上成立（因为 `r.ends` 只查 `j ≤ xs.length`，底行每块至少长 3 故长度不超过 5 时至多 1 块，上层段数至多 1 小于 3，故 `carryNineRule` 在 `k = 1` 同样停层，与 A0/B1 在 `k > 0` 停层一致）；草稿 G7 括号里写「独审 `Audit2487.shortRank` 及其推论」，未把推论误写为已证定理，但仍应明确注明该塔切点等价未形式化。

3. `Audit2487.dUnique` 与 `Audit2487.dNonempty`：
   - `dUnique`：对任意 `sub`、`dir`、`b : AltSeq P`，存在唯一的原始坐标切点表 `rows` 满足 `Audit2487.DRows sub dir b rows`。
   - `dNonempty`：对满足 `DRows sub dir b rows` 的 `rows`，`rows ≠ []` 当且仅当 `(firstSeedFrom b.items 0).isSome = true`。
   - 与草稿 G9 对照：陈述与草稿所称一致。

### 2. G7 入口四格表与主干规则入口类型独立重算

直接按主干定义（`CarryNine.lean:127-160`）用独立 Python 实现重算（不以任何待验定理为输入），固定 `timing = .seeded`、`restart = .afterNine`，在 `1,0,3,2,3`（4 段：下 `[0,1]`、上 `[0,3]`、下 `[2,3]`、上 `[2,3]`）与 `0,2,1,2`（3 段：上 `[0,2]`、下 `[1,2]`、上 `[1,2]`）上的规范塔切点表如下：

| `entry` | `searchLead` | `carryStart` / `carrySeed?` 语义 | `1,0,3,2,3` 规范塔切点 | `0,2,1,2` 规范塔切点 |
|---|---|---|---|---|
| `mayIncludeFirst` | `false` | 自 `i` 起只验 `i`（A 型入口） | `[]` | `[[0, 3]]` |
| `mayIncludeFirst` | `true` | 自 `i` 起向右找首核（B 型入口） | `[[0, 4]]` | `[[0, 3]]` |
| `requireEntry` | `false` | 必留首段，只验 `i + 1`；出块左端仍为 `i` | `[[0, 4]]` | `[]` |
| `requireEntry` | `true` | 必留首段，自 `i + 1` 向右找首核；出块左端仍为 `i` | `[[0, 4]]` | `[]` |

复核确认位差异：在 `1,0,3,2,3` 上，`(mayIncludeFirst, true)` 所得 `[0, 4]` 的 `carryScore` 为 `some 0` 且 `timing ≠ .coreBroken`，故 `confirmed = false`；B1 对 `[0, 4]` 的 `confirmed = true`。当 `xs.length > 5` 时（如 9 段 `0,1` 交替），`carryNineRule` 因九段封顶输出 `[[0, 9]]`，而 A0/B1 输出 `[[0, 3, 6, 9]]`。

其余三条主干规则入口类型核对：
- `noCapRule`（`Chan/Defs/Level/NoCap.lean:17-27`）：调用 `firstSeedFrom xs i` 从块首向右找最早首核，属 B 型入口（收块等在线脱核或扩展）。
- `cleanSplitRule`（`Chan/Defs/Level/CleanSplit.lean:93-116`）：在 `evalCleanSplitState = .fresh` 状态下调用 `firstSeedFrom xs i`（第 100 行），属 B 型入口；在 `.mid`、`.last` 状态直接沿既定三分边界收块，不重新寻核。
- `sameLevelRule`（`Chan/Defs/Level/SameLevel.lean:16-20`）：目标层 `k == atDepth` 仅检查 `j == i + 3 && (Center.window? xs i j).isSome`，固定为 A 型入口。

### 3. G8 九点例 `1,0,3,2,3,0,5,4,5` 独立重算

- 输入点列：`1, 0, 3, 2, 3, 0, 5, 4, 5`（9 点，8 段严格交替共端折线）：
  - 段 0：下 `[0, 1]`（`1 -> 0`）；段 1：上 `[0, 3]`（`0 -> 3`）；段 2：下 `[2, 3]`（`3 -> 2`）；段 3：上 `[2, 3]`（`2 -> 3`）；
  - 段 4：下 `[0, 3]`（`3 -> 0`）；段 5：上 `[0, 5]`（`0 -> 5`）；段 6：下 `[4, 5]`（`5 -> 4`）；段 7：上 `[4, 5]`（`4 -> 5`）。
- 独立重算规范塔：`C1aAll` 与 `C1bAll` 均为 `[[0, 1, 4, 5, 8], [0, 5]]`。
- 底行 `[0, 1, 4, 5, 8]` 粗化为 4 条上层段：
  - `up[0]`：原跨度 `[0, 1)`，单段无核前导，方向下，凸包 `[0, 1]`（端价 `1 -> 0`）；
  - `up[1]`：原跨度 `[1, 4)`，含核中枢块（核 `[2, 3]`），方向上，凸包 `[0, 3]`（端价 `0 -> 3`）；
  - `up[2]`：原跨度 `[4, 5)`，单段无核连接/前导（位于第二核 `[5, 8)` 之前），方向下，凸包 `[0, 3]`（端价 `3 -> 0`）；
  - `up[3]`：原跨度 `[5, 8)`，含核中枢块（核 `[4, 5]`），方向上，凸包 `[0, 5]`（端价 `0 -> 5`）。
- 上一层首个三段窗 `[0, 3)` 三项为 `(up[0], up[1], up[2])`，即「无核前导 `[0, 1)`、中枢块 `[1, 4)`、无核残段 `[4, 5)`」；三个凸包依次为 `[0, 1]`、`[0, 3]`、`[0, 3]`；公共交为 `[max(0, 0, 0), min(1, 3, 3)] = [0, 1]`（非空）。故上一层切出原始坐标 `[0, 5]`。与草稿 G8 一致。

### 4. G9 `DRows` 定义与现行三处条款逐处核实

- `DRows` 定义核对（`Audit2487/Suffix.lean:8-14`）：`suffix b s := ⟨b.items.drop s, b.alternating.drop s⟩`；`DRows sub dir b rows` 对 `firstSeedFrom b.items 0` 分支，为 `none` 时要求 `rows = []`，为 `some s` 时要求存在 `t : LocalCanonicalDecomp (ruleA0 0 sub) dir (suffix b s)` 使得 `rows = t.val.cuts.map (List.map (s + ·))`。与草稿 G9 所述一致。
- 票例 `1,0,3,2,3` 独立重算：`firstSeedFrom = some 1`；`xs.drop 1` 为 3 段（上 `[0, 3]`、下 `[2, 3]`、上 `[2, 3]`）；目标深度 0 的 A0 在 `xs.drop 1` 上给出 `[[0, 3]]`；统一加回 `1` 得原坐标切点 `[[1, 4]]`。
- 主干三处条款核实（研究基线 `76b852ba9d` 与 `origin/main` `dd54bef2de` 行号完全一致）：
  1. `LevelTower.anchored`（`formal_math/Chan/Defs/Level/Tower.lean:45`）：`anchored : ∀ row ∈ partition.rows, row.anchoredZero`，直接排斥非零起点行 `[1, 4]`。
  2. `DeterministicBlocks`（`formal_math/Chan/Defs/Level/Rule.lean:189-190`）：开头为 `decide (marks.head? = some 0) && ...`，直接排斥非零起点行（`Stage.ascend` 把原坐标 `[1, 4]` 映为局部切点 `[1, 4]`，`marks.head? = some 1 ≠ some 0`）。
  3. `IsLocalCanonical`（`formal_math/Chan/Defs/Level/Canonical.lean:33-39`，第 39 行）：塔顶条款为 `(r.ends levels.length top.items [] 0).isEmpty`。**此处须精确区分**：该条款并不拒绝非零起点的完成行（对单行 `[1, 4]`，塔顶 `top` 为 1 段且从局部 0 无块，条款为真），但它在空塔 `[]` 时只检查 `top` 的局部起点 `0` 是否成块；因此若只放开前两处零锚而不改塔顶条款与起域选择，票例的空塔 `[]` 仍满足塔顶条款，会与 `[[1, 4]]` 并存从而破坏唯一性。

### 5. G4 末句 B4 升层首核下标为 2 的见证独立重算

- 底层点列：`[1, 0, 3, 2, 3, 2, 5, 4, 5, 4, 7, 6, 7, 6, 7, 6, 7, 6, 7]`（19 点，18 段）。独立核验：相邻方向严格交替（下、上交替共 18 段），相邻端价严格共端（满足 `Zigzag`）。
- `ruleB4` 底行切点：`[0, 4, 8, 12, 15, 18]`（整塔为 `[[0, 4, 8, 12, 15, 18], [0, 18]]`）。
- 升层所得上层段列（5 段）：
  - `up[0]`：原 `[0, 4)`，方向下，凸包 `[0, 3]`，端价 `1 -> 3`；
  - `up[1]`：原 `[4, 8)`，方向下，凸包 `[2, 5]`，端价 `3 -> 5`；
  - `up[2]`：原 `[8, 12)`，方向下，凸包 `[4, 7]`，端价 `5 -> 7`；
  - `up[3]`：原 `[12, 15)`，方向下，凸包 `[6, 7]`，端价 `7 -> 6`；
  - `up[4]`：原 `[15, 18)`，方向上，凸包 `[6, 7]`，端价 `6 -> 7`。
- 上层各三段窗公共交：`[0, 3)` 交为空（`4 > 3`）；`[1, 4)` 交为空（`6 > 5`）；`[2, 5)` 公共交为 `[6, 7]`。故上层首核下标为 `some 2`。
- **关于「任意长」的一般构造是否有 Lean 定理**：**没有 Lean 定理**。`AUDIT.md` R4.5 给出了对任意 `m ≥ 1` 得到上层首核下标 `m - 1` 的文字构造，而 `Audit2487/Witnesses.lean:72-74` 仅对 `m = 3` 单例作了内核验证。草稿 G4 只引了 `m = 3` 的内核见证（未把任意长写成已证 Lean 定理），表述克制。

### 6. G3、G4、G5 引用研究定理的完整陈述与转述核对

以下 6 条定理均来自 `ChanExplore.Leading2487`，与草稿转述逐条对照：

1. `a0_eq_b1_zero_iff`（`Relations.lean:367-370`）：
```lean
theorem a0_eq_b1_zero_iff (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (tA : LocalCanonicalDecomp (ruleA0 0 sub) dir base)
    (tB : LocalCanonicalDecomp (ruleB1 0 sub) dir base) :
    tA.val.cuts = tB.val.cuts ↔ firstSeedFrom base.items (a0Stop base.items) = none
```
转述核对（G3）：`a0Stop` 定义为从 0 起每次步进 3 直到首个不成核位置（`Relations.lean:114-124`），`firstSeedFrom ... = none` 即 `S(t)` 不成立。转述准确，无走样。

2. `b1_eq_b2_zero_all`（`Relations.lean:468-471`）：
```lean
theorem b1_eq_b2_zero_all (sub : BlockRule.{u}) {dir : CoarseDirPolicy} {base : AltSeq P}
    (t1 : LocalCanonicalDecomp (ruleB1 0 sub) dir base)
    (t2 : LocalCanonicalDecomp (ruleB2 0 sub) dir base) :
    t1.val.cuts = t2.val.cuts
```
转述核对（G3）：「B1 与 B2 在每个交替段列上规范切点相同（合法分解的范围不同）」，转述准确，无走样。

3. `b1_eq_b3_zero_zigzag`（`Relations.lean:520-523`）：
```lean
theorem b1_eq_b3_zero_zigzag (sub : BlockRule.{u}) {dir : CoarseDirPolicy} (z : Zigzag P)
    (t1 : LocalCanonicalDecomp (ruleB1 0 sub) dir z.val)
    (t3 : LocalCanonicalDecomp (ruleB3 0 sub) dir z.val) :
    t1.val.cuts = t3.val.cuts
```
转述核对（G3）：「B1 与 B3 在每条共端交替折线上规范切点相同」，转述准确，无走样。

4. `zigzag_seed_or_next_seed`（`LawsCore.lean:337-338`）：
```lean
theorem zigzag_seed_or_next_seed (z : Zigzag P) {i : Nat} (hi : i + 4 ≤ z.val.items.length) :
    CanSeedCenter z.val.items i = true ∨ CanSeedCenter z.val.items (i + 1) = true
```
转述核对（G4）：「对 `Zigzag`，若 `i + 4 ≤ n`，则 `K(i) ∨ K(i+1)`」，转述准确，无走样。

5. `zigzag_firstSeedFrom_le_succ`（`LawsCore.lean:441-442`）：
```lean
theorem zigzag_firstSeedFrom_le_succ (z : Zigzag P) {i s : Nat}
    (h : firstSeedFrom z.val.items i = some s) : s = i ∨ s = i + 1
```
转述核对（G4）：「若从 `i` 找到首核 `s`，则 `s = i` 或 `s = i + 1`」，转述准确，无走样。

6. `skip_nonseeded_lead_incompatible_with_LawSeeded`（`LawsCore.lean:168-173`）：
```lean
theorem skip_nonseeded_lead_incompatible_with_LawSeeded
    (r : BlockRule.{u}) (hseed : LawSeeded r)
    (k : Nat) (xs : List (Seg P)) (past : List Nat) {i s j : Nat}
    (hno : ∀ n, i ≤ n → n + 3 ≤ s → CanSeedCenter xs n = false)
    (hjs : j ≤ s) :
    r.rank k xs past i j = none
```
转述核对（G5）：「满足含核律 `LawSeeded` 的规则不能给落在首核之前的块评分」。该定理比「首核之前」略更一般（仅要求区间 `[i, s)` 内没有任何三段窗成核，不要求 `s` 处本身成核；其首核特化推论为同文件 `skip_lead_before_firstSeed_none`），草稿转述方向准确，无走样。

## K3 结论草稿逐句核对

### 1. 原文引句四步核对表（博文正本 `docs/chanlun/text/blog/`）

以下 7 处引句均按四步（行号、逐字核对、正文界之前且非行首注、目视无行内注）在正本逐行核实：

| 引句位置 | 文件与正文界 | 行号与归属（步 1、3） | 行内注核查（步 4） | 逐字与草稿概括核对（步 2） |
|---|---|---|---|---|
| `017:38` | `017-第17课.md`（界 `:98`） | 界前，无行首注 | 无行内注 | 原文「某级别走势类型中，被至少三个连续次级别走势类型所重叠的部分，称为缠中说禅走势中枢。」草稿概括准确。 |
| `017:50` | `017-第17课.md`（界 `:98`） | 界前，无行首注 | 无行内注 | 原文「任何图形上的“向上+向下+向上”或“向下+向上+向下”都必然产生某一级别的缠中说禅走势中枢……其前提就是该走势可以不断延续下去，不存在永远取消交易的情况」。草稿概括准确。 |
| `017:52` | `017-第17课.md`（界 `:98`） | 界前，无行首注 | 无行内注 | 原文「“缠中说禅技术分析基本原理二”：任何级别任何完成的走势类型，必然包含一个以上的缠中说禅走势中枢。」草稿逐字准确。 |
| `017:58` | `017-第17课.md`（界 `:98`） | 界前，无行首注 | 无行内注 | 原文「“缠中说禅走势分解定理二“：任何级别的任何走势类型，都至少由三段以上次级别走势类型构成。」草稿逐字准确。 |
| `025:40` | `025-第25课.md`（界 `:54`） | 界前，无行首注 | **行末含括号编注** `(实际走势同分日3买扩展日中枢后背驰）`（草稿未引该编注） | 作者正文写周线与日线「形成第一段……其后就开始形成第一个中枢」「形成日线上的第一段……然后三段回拉在20070104结束，形成第一个中枢」。草稿概括未超出作者正文且避开了行末编注。 |
| `029:40` | `029-第29课.md`（界 `:90`） | 界前，无行首注 | 无行内注 | 原文写 `a+A+b+B+c` 中 `a\b\c` 最多 1 分钟级别（极端可为缺口），`A、B` 为 5 分钟中枢至少由 3 段 1 分钟走势类型构成。草稿概括准确。 |
| `033:24` | `033-第33课.md`（界 `:52`） | 界前，无行首注 | 无行内注 | 原文「对a+A+b+B+c，a完全可以有另一种释义，就是把a看成是围绕A这个中枢的一个波动，虽然A其实是后出现的，但不影响这种看法的意义。」草稿概括准确。 |

### 2. 逐条核对结论表

| 条目 | 判定 | 核对要点 |
|---|---|---|
| G1 | 须加限定 | `1,0,3,2,3` 几何事实与各切点表数值均真；但 B4 为全层规则（无目标深度参数），D 为 `Audit2487.DRows` 关系而非现行 `LevelTower` 规范塔，不应笼统并入「目标深度 0 上各读法的规范塔切点表」。 |
| G2 | 须加限定 | 确定性、三段下界、五律、存在唯一与非空充要式均真；但 A1、B4 为全层规则，不带目标深度参数 `d` 与委托子规则 `sub`，非空判据句应将「目标深度 0 规则（A0、B1、B2、B3）」与「全层规则（A1、B4）」分开表述。 |
| G3 | 为真 | `a0_eq_b1_zero_iff`、`a0_eq_b1_zero_of_len_le_3`、`b1_eq_b2_zero_all`、`b1_eq_b3_zero_zigzag`、`b1_eq_b3_zero_of_len_le_4` 与 4 段、5 段分歧见证全部核实无走样。 |
| G4 | 为真 | `zigzag_seed_or_next_seed`、`zigzag_firstSeedFrom_le_succ`、去共端与去交替内核反例、以及 B4 升层首核下标为 2 的 `m = 3` 内核见证均已独立复算核实，且未把任意长文字构造夸大成 Lean 定理。 |
| G5 | 为真 | `skip_nonseeded_lead_incompatible_with_LawSeeded`、C1a/C1b/C1c 反例与 `Audit2487.cAllNonemptyInput` 均与 Lean 定理一致（注：`LawSeeded`/`MinThree`/`LawStable` 反例证在 `d = 0`、`Type 0`，在任意有限 `d` 令 `k = d` 亦可复现）。 |
| G6 | 须加限定 | 原文引句与未找到数字化判例均核实；但「这几句约束的对象是完成的走势类型」略宽（`017:38` 定义中枢，`017:52` 写「完成的走势类型」，`017:58` 写「走势类型」未重出「完成」二字）；另应注明 `025:40` 摘用避开了行末括号编注。 |
| G7 | 须加限定 | 四格入口表与主干三条规则入口类型均复算为真；须明确注明 `Audit2487.shortRank` 只证了 `rank` 逐点等式，规范塔同切点是独审报告 R8 的文字推论（无单独 Lean 定理），且「B1 型入口」只指寻核入口（段数超过 5 时因九段封顶与途径二会与 B1 分歧，如 9 段 `0,1` 交替上 `carryNineRule` 得 `[[0,9]]` 而 B1 得 `[[0,3,6,9]]`）。 |
| G8 | 为真 | `1,0,3,2,3,0,5,4,5` 上 `C1aAll`、`C1bAll` 均切 `[[0,1,4,5,8],[0,5]]`，上层首窗三项凸包 `[0,1]`、`[0,3]`、`[0,3]` 公共交 `[0,1]`，两项为本级无中枢残段，独立重算完全一致。 |
| G9 | 须加限定 | `DRows`、`dUnique`、`dNonempty` 与票例 `[[1,4]]` 均真；但「`IsLocalCanonical` 的塔顶条款都不接纳非零起点的行」不准确。`Canonical.lean:39` 的塔顶条款 `(r.ends levels.length top.items [] 0).isEmpty` 对单行 `[1,4]` 实际为真，并不拒绝非零起点完成行；它的问题是空塔 `[]` 时只检查 `top` 的局部起点 `0`，若只放开前两处零锚而不改塔顶条款与起域选择，空塔 `[]` 会与 `[[1,4]]` 并存而失去唯一性。 |
| G10 | 须加限定 | 7 段、10 段见证与 #2493 读数均核实；但「交替底列上，吸收前导会产生偶数长的非末块」过于全称：吸收奇数长前导且该块非末块时才会产生偶数长非末块（若吸收偶长前导如 2 段跳空前导则块长为 5 属奇数；若该块为末块如 `1,0,3,2,3` 则无下一块）。另 `cleanSplitRule` 首块含前导段应补「`fresh` 状态下」限定。 |
| 裁定 1 | 为真 | 依据 G6 及独审 R5 核查范围，所核原文确不能在四种读法中唯一择一。 |
| 裁定 2 | 须加限定 | 第一条把 `017:52` 与 `017:58` 绑在一起不准确：一般上层或非共端输入上，不成核前导长度可以大于或等于 3，此时并不违反 `017:58` 的三段下界，仅违反 `017:52` 的含枢要求；G5 的一般定理 `skip_nonseeded_lead_incompatible_with_LawSeeded` 对应的也是含核律而非三段下界，仅当前导长度不足 3 时才另违 `017:58`。须拆开表述。第二、三、四条成立（第二条可补注窗内亦无第二个本级中枢可走 `020:44`）。 |
| 裁定 3 | 须加限定 | 并列新增 B 型入口同级别规则而不替换 `sameLevelRule`、不设默认，不构成在 A、B 之间「替原文选」；其依据 G7 经上述限定后如实。但 B 族内部在 B1、B2、B3、B4 中选取 B1 入主干属于结构与工程选择，裁定 3 未说明选 B1 而不选 B2/B3/B4 的理由，应补明（与 #2476 说明为何取 `cleanSplitRule` 同例）。 |
| 裁定 4 | 须加限定 | 实读 #2493 全部评论核实：#2493 结论第 5 条登记的连接单元接口（丙，`pre-research/fm-pre-2493-units/` 及其独审）确属区分「含中枢的块」与「不含中枢的连接单元」的同一类备选接口设计，但其原原型只在单行内标种类、未将标签传入上层段，且上一级带标签成核判据在四种候选（甲、乙、丙、丁）间未定；另对 D 应准确写成「不能直接表示为原坐标系下现行 `LevelTower` 规范塔」（后缀适配器如 `DRows` 仍可外置表达），三处条款的改动机制须与 G9 校正对齐。 |
| 裁定 5 | **不为真** | 五项纠偏中有四项确来自研究报告 `REPORT.md`（`:129, 285`、`:102`、`:159`、`:276-277`），**但「`EntryPolicy` 两值分别对应 A、B」从未出现在研究报告 `REPORT.md` 中**（全文检索 `EntryPolicy`、`mayIncludeFirst`、`requireEntry`、`searchLead` 均为 0 命中）。该说法源头是票 #2487 票面关于「`seeded` 且开启前导搜索的两组」的表述与审计清单 R8（`AUDIT.md:114` 明写「票面所说“seeded 且开启搜索的两组”」）；研究报告 `REPORT.md:151` 实际遗漏的是 `carryNineRule` 仅在开启 `searchLead` 时调用 `firstSeedFrom` 且起算受 `entry` 影响（以及 `recursive_tower.rs` 行号漂移）。把票面表述归到研究报告名下属事实归属错误。 |
| 落地 1（`decl`） | 须加限定 | 经 K4 实测可行：新增 `Chan/Defs/Level/` 文件并只增语句锁，同时按主干门禁与 `#2528` 先例须同步更新 `formal_math/statement-lock.json`、`formal_math/formalization.yaml`、`formal_math/HISTORY.md` 及 `.github/devskim-reviewed-1488.json`（若 `proof` 合入后再补记定理名，可沿 `#2532` 先例补记或一次写清待证状态）。 |
| 落地 2（`proof`） | 为真 | 经 K4 实测全部定理与见证均可在 `Chan/Proofs/` 与 `ChanTest/` 新增模块零告警编过且过 `fm_audit`，无需导入 `ChanExplore`。 |
| 落地 3（不改既有） | 为真 | 经 K4 实测，不改 `sameLevelRule`、`carryNineRule`、`noCapRule`、`cleanSplitRule`、`LevelTower`、以及 `Chan.lean`、`lakefile.toml`、`ChanTest/Probe.lean` 均可全绿通过。 |
| 生产侧出入 1 | 为真 | 在研究基线 `76b852ba9d` 与 `origin/main` `dd54bef2de` 上均核实：`.chanlun/definitions/fenjie.md:41` 所记 `:792-797, :821-857` 已漂，实际 `detect_centers_windowed_resume` 入口在 `rust/src/theta_v0/classifier/recursive_tower.rs:517`，循环在 `:536` 至 `:607`。 |
| 生产侧出入 2 | 须加限定 | 实核 `rust/src/theta_v0/classifier/center.rs:241-252`（`center_from_segments`）与 `:283-290`（`center_from_window`）确均以 `if zd >= zg { return None; }` 要求严格 `zd < zg`（#321 裁定），且 `1,0,2,1` 三段公共交为 `[1,1]`。实读 #2476 评论核实：#2476 在旧教义 `zhongshu.md` §1.3 与 §4.7 层面登记了闭区间与严格不等口径的差异（见 #2476 评论第 79、118、197 行），但未点名 `center.rs` 两个函数行号，宜写清登记出处与 `center.rs` 文件行号。 |

### 3. 全部「须加限定」「不为真」条目的替换文字

#### G1
- 改前：`目标深度 0 上各读法的规范塔切点表：现行（A0，即主干 sameLevelRule）为 []；吸收前导（B1、B2、B3、B4）为 [[0,4]]；前导自成一块（C1a、C1b、C1c）为 [[0,1,4]]；前导留在分解之外（独审补列的 D）在原坐标上为 [[1,4]]。`
- 改后：`在目标深度 0（及对应全层对照）上各读法的规范塔切点表：现行（A0，即主干 sameLevelRule 0 sub，及全层对照 A1）为 []；吸收前导（B1、B2、B3 及全层对照 B4）为 [[0,4]]；前导自成一块（有限深度版 C1a、C1b、C1c 及全层版 C1aAll、C1bAll）为 [[0,1,4]]；前导留在分解之外（独审补列的后缀关系 D，非现行 LevelTower）在原坐标上为 [[1,4]]。`

#### G2
- 改前：`A0、A1、B1、B2、B3、B4 都满足规则级确定性、三段下界、五项接口律，新规范下规范塔存在且切点唯一（目标深度大于 0 时以委托子规则满足相应前提为条件；存在唯一的充分前提是子规则确定且满足三段下界）。目标深度 0 上塔非空的充要条件：A0、A1 是 K(0)；B1、B2、B4 是 S(0)；B3 是 K(0) ∨ K(1)。`
- 改后：`A0、A1、B1、B2、B3、B4 都满足规则级确定性、三段下界、五项接口律，新规范下规范塔存在且切点唯一（带目标深度的 A0、B1、B2、B3 在目标深度大于 0 时以委托子规则满足相应前提为条件，存在唯一的充分前提是子规则确定且满足三段下界；全层规则 A1、B4 无子规则参数、无条件成立）。塔非空的充要条件（目标深度 0 的 A0、B1、B2、B3 及全层规则 A1、B4）：A0、A1 是 K(0)；B1、B2、B4 是 S(0)；B3 是 K(0) ∨ K(1)。`

#### G6
- 改前：`这几句约束的对象是完成的走势类型；把每个有评分的塔块都解释成完成的走势类型，是本包的建模约定。……029:40、033:24、025:40 说明第一个中枢之前可以有运动（033:24 还说 a 可以看成围绕 A 的一个波动），但所核原文没有规定这段运动必须并入首块、必须另列为一个单元、或必须排除在本次分解之外。`
- 改后：`这几句约束的对象是走势类型与中枢（其中 017:52 明确针对完成的走势类型，017:58 针对走势类型，017:38 定义中枢）；把每个有评分的塔块都解释成完成的走势类型，是本包的建模约定。……029:40、033:24、025:40（避开 025:40 行末括号编注）说明第一个中枢之前可以有运动（033:24 还说 a 可以看成围绕 A 的一个波动），但所核原文没有规定这段运动必须并入首块、必须另列为一个单元、或必须排除在本次分解之外。`

#### G7
- 改前：`固定 seeded 与 afterNine，mayIncludeFirst 关搜索是 A 型入口，开搜索是 B1 型入口；段数不超过 5 时这两格分别与 A0、B1 的目标深度 0 规范塔同切点（独审 Audit2487.shortRank 及其推论），同切点不等于确认位相同。`
- 改后：`固定 seeded 与 afterNine，mayIncludeFirst 关搜索是 A 型入口，开搜索是 B 型寻核入口（requireEntry 另为强制独立进入段入口）；段数不超过 5 时，这两格的 rank 与 A0、B1 目标深度 0 逐点一致（独审 Audit2487.shortRank），由此在独审报告 R8 推得两者在此长度域内与 A0、B1 的目标深度 0 规范塔同切点（该塔切点等式为文字推论，未单立 Lean 定理），且同切点不等于确认位相同；段数超过 5 时因九段封顶与途径二，carryNineRule 与 A0、B1 会分歧。`

#### G9
- 改前：`现行 LevelTower 的逐行零锚、DeterministicBlocks 的行首为零、IsLocalCanonical 的塔顶条款都不接纳非零起点的行。`
- 改后：`现行 LevelTower.anchored（Tower.lean:45）的逐行零锚与 DeterministicBlocks（Rule.lean:190）的行首为零都直接拒绝非零起点的行；IsLocalCanonical（Canonical.lean:39）的塔顶条款只检查从局部 0 起不再成块，若仅放开前两处零锚而不改塔顶条款与起域选择，空塔 [] 仍满足塔顶条款，会与非零起点行 [[1,4]] 并存而破坏唯一性。`

#### G10
- 改前：`交替底列上，吸收前导会产生偶数长的非末块，使上一层相邻两段起笔同向（7 段内核见证：B1 切 [0,4,7]）；……cleanSplitRule 在洁净九段上的首块含首核之前的段，与 B1 在 10 段见证上同切 [0,4,7,10]。`
- 改后：`交替底列上，当吸收的前导为奇数长且该块为非末块时，会产生偶数长的非末块，使上一层相邻两段起笔同向（7 段内核见证：B1 切 [0,4,7]；若该块为末块或吸收偶长前导则不触发此情形）；……cleanSplitRule 在 fresh 状态下于洁净九段上的首块含首核之前的段，与 B1 在 10 段见证上同切 [0,4,7,10]。`

#### 裁定 2
- 改前：`- 把不成核的前导记成一个完成的走势块：与 017:52、017:58 不合；在本包里表现为 G5 的一般定理。`
  `- 不带类型地把前导与中枢块一起升层、并把上一层的几何成核当作原文的上级中枢：G8 的见证说明它会把没有中枢的残段算进三个完成走势里。`
- 改后：`- 把不成核的前导记成一个完成的走势块：与 017:52 的含枢要求不合（在本包里对应 G5 的含核律一般定理 skip_nonseeded_lead_incompatible_with_LawSeeded）；当前导段数不足三段时，另与 017:58 的三段下界不合（对应 MinThree 反例；一般上层或非共端序列中长度大于等于三的无核前导不违 017:58，但仍违 017:52）。`
  `- 不带类型地把前导与中枢块一起升层、并把上一层的几何成核当作原文的上级中枢：G8 的见证说明它会把本级没有中枢的残段算进三个完成走势里，且窗内亦无第二个本级中枢可走 020:44 的两枢重叠路径。`

#### 裁定 3
- 改前：`落法：给同级别规则补一个 B 型入口的并列实例，取 B1 的写法（从块首向右找最早的核，块收在该核之末），不替换 sameLevelRule，不设默认；连同它的结构性质、塔非空的充要条件、与 A0 的一致域充要定理（G3）以及共端交替折线上的前导长度定理（G4）一起移入主干。B2、B3、B4、A1 登记为同族的其他写法，定理留在研究目录。`
- 改后：`落法：给同级别规则补一个 B 型入口的并列实例，不替换 sameLevelRule，不设默认（A 与 B 并列保留，不替原文择一）。在 B 族内部选取 B1 的写法（从块首向右找最早的核，块收在该核之末）入库属于结构与工程选择：它与 sameLevelRule 同为目标深度参数化规则（异于全层版 B4），单合法尾且立即确认（在任意交替序列上与多候选版 B2 目标深度 0 规范切点完全一致），且不限制前导至多 1 段从而兼容一般上层段列（异于 B3）。连同它的结构性质、塔非空的充要条件、与 sameLevelRule 的一致域充要定理（G3）以及共端交替折线上的前导长度定理（G4）一起移入主干；B2、B3、B4、A1 登记为同族的其他写法，定理留在研究目录。`

#### 裁定 4
- 改前：`带类型的连接读法与后缀读法 D 幸存，但都不能写成现行接口下的块规则或塔：前者需要在塔的单元上区分「完成块」与「连接」，后者需要相对于指定起域的锚定并改三处条款（G9）。两者登记为未落地的备选接口；带类型的连接读法与 #2493 已登记的连接单元备选是同一类。本票不实现。旧线的横向扫描（C3）登记为先例，它不建塔。`
- 改后：`带类型的连接读法与后缀读法 D 幸存，但都不能直接写成现行接口下的块规则或原坐标系 LevelTower 规范塔：前者需要在塔的单元及上层段上区分「完成块」与「连接」并确定带标签的上层成核判据，后者若内置进塔结构需要改为相对指定起域锚定并同步调整 LevelTower.anchored、DeterministicBlocks 行首检查与 IsLocalCanonical 塔顶及起域选择（G9，否则只能外置为如 DRows 的后缀适配器）。两者登记为未落地的备选接口；带类型的连接读法与 #2493 结论第 5 条已登记的连接单元备选设计（pre-research/fm-pre-2493-units/ 及其独审）同属双类单元接口一类，共享「上层段未传种类标签、四种带标签上层成核判据未定」的既有未决问题。本票不实现。旧线的横向扫描（C3）登记为先例，它不建塔。`

#### 裁定 5（原句含事实归属错误，必须替换）
- 改前：`研究报告里下列说法以独审为准：C 的写法「必然违反 LawSeeded 与 MinThree」应为「含核律排除不含核的块，长度不足三才另违三段下界」；「前导不成核段至多只有 1 段」应带「找得到首核」的前提；「EntryPolicy 两值分别对应 A、B」不成立，见 G7；「候选两两一致域」实为九组具体对照；total_defs=128 应为 128 个安全定义另加 1 个编译器生成的 unsafe 定义（手写源码没有 unsafe）。`
- 改后：`下列研究报告与票面说法以独审为准：研究报告中 C 的写法「必然违反 LawSeeded 与 MinThree」（REPORT.md:129, 285）应为「含核律排除不含核的块，长度不足三才另违三段下界」；「前导不成核段至多只有 1 段」（REPORT.md:102）应带「找得到首核」（或余量至少 4 段）的前提；「候选两两一致域」（REPORT.md:159）实为九组具体对照；total_defs=128（REPORT.md:276-277）应为 128 个安全定义另加 1 个编译器生成的 unsafe 定义 OpUnit.ctorIdx._impl（手写源码没有 unsafe）；REPORT.md:151 泛称 carryNineRule 用 firstSeedFrom 吸收前导，应限定为 searchLead = true 且核首另受 entry 影响（且该处引用的 recursive_tower.rs 行号取自非基线工作树）。此外，票 #2487 票面所提「seeded 且开启搜索的两组」不能按 EntryPolicy 两值一一对应为 A 与 B（见 G7，searchLead 才是固定 mayIncludeFirst 时的 A/B 轴）。`

#### 落地 1（`decl`）
- 改前：`- decl：在 Chan/Defs/Level/ 新增 B1 型入口的同级别规则实例及其所需定义，语句锁只增不改；台账登记 A 与 B 并列、不设默认，以及本结论第 2、4 条的出局与备选。`
- 改后：`- decl：在 Chan/Defs/Level/ 新增 B1 型入口的同级别规则实例（复用 CarryNine.firstSeedFrom，无须新增其他受锁辅助定义），同步更新 formal_math/statement-lock.json（只增不改）、formal_math/formalization.yaml（台账登记 A 与 B 并列、不设默认，以及本结论第 2、4 条的出局与备选）、formal_math/HISTORY.md，并按 #2528 先例刷新 .github/devskim-reviewed-1488.json 中 statement-lock.json 的摘要绑定。`

#### 生产侧出入 2
- 改前：`- 旧线两种中枢构造都要求 zd < zg，本包闭区间成核接受单点公共交（1,0,2,1 的三段公共交是 [1,1]）；这一差别已在 #2476 登记过。`
- 改后：`- 旧线两种中枢构造（rust/src/theta_v0/classifier/center.rs:241-252 的 center_from_segments 与 :283-290 的 center_from_window，按 #321 裁定均检查 if zd >= zg { return None; }）都要求严格 zd < zg，本包闭区间成核接受单点公共交（1,0,2,1 的三段公共交是 [1,1]）；闭区间与旧教义严格不等口径（zhongshu.md §1.3、§4.7）的这一差别已在 #2476 登记过。`

## K4 落地可行性试编（主干 `origin/main` 实核提交 `dd54bef2deb01520609515d5bbfe3bcec53b15b4`）

### 1. 试编与零告警编译结果

- 在工作目录中以 `origin/main`（`dd54bef2deb01520609515d5bbfe3bcec53b15b4`）导出独立 `formal_math` 副本，按草稿第三节新增三个模块（不修改主干任何既有文件，不导入 `ChanExplore` 或研究命名空间）：
  1. `Chan/Defs/Level/SameLevelSearchLead.lean`（定义 `Chan.Defs.Level.sameLevelSearchLeadRule`，仅导入 `Chan.Defs.Level.CarryNine`，不依赖 `ChanExplore` 或 `Chan/Proofs`）；
  2. `Chan/Proofs/SameLevelSearchLead.lean`（全部结构性质、规范塔存在唯一、非空充要条件、与 `sameLevelRule` 一致域充要定理及长度下界、两条 `Zigzag` 前导长度定理）；
  3. `ChanTest/SameLevelSearchLeadWitnesses.lean`（票例 `1,0,3,2,3` 分歧见证及 `Zigzag` 去共端、去交替反例）。
- 严格编译结果：41 个模块（全部受锁模块、`ChanTest.Probe` 及上述 3 个新增模块）在 Lean `v4.36.0` 下以 `-D autoImplicit=false -D relaxedAutoImplicit=false -D linter.unusedVariables=true -D warningAsError=true` 全部退出码 0，**零告警、零错误**。

### 2. `fm_audit` 四步实跑结果与语句锁差分

以主干 `dd54bef2de` 自带的 `formal_math/verification/auditor` 在独立副本内编译出 `fm_audit` 并实跑全部四步：

- `fm_audit headers`（全包 80 个内容文件，含 3 个新增文件）：`rc = 0`，`findings = 0`，结果 `["result","headers","green",80]`。
- `fm_audit shape-plan`（80 个内容文件）：`rc = 0`，`findings = 0`，分 21 组、21 个外部库模块，结果 `["result","shape-plan","green",80]`。
- `fm_audit shape`（先跑 `shape-closure` 核验 3,422 个外部闭包模块，再逐组实跑全部 21 组 80 个文件）：`groups_green = 21/21`，`findings = 0`，`derives = 115`；三份新文件均绿（`SameLevelSearchLead.lean` 6 条命令，`Proofs/SameLevelSearchLead.lean` 60 条命令，`SameLevelSearchLeadWitnesses.lean` 16 条命令）。
- `fm_audit env --derived derived.json`（全部 41 个已编译模块，含 `ChanTest.Probe`、全部受锁模块及 3 个新模块）：`rc = 0`，`findings = 0`（门 3 环境公理/安全/部分定义、门 6a 声明锁与未锁依赖、门 15 对外暴露全绿），`locks = 3562`，结果 `["result","env","green",41]`。
- **语句锁差分（`Auditor.EnvGates` 实算，与 `origin/main` 的 `formal_math/statement-lock.json` 比对）**：
  - 原键数：3,560；现键数：3,562；
  - 既有键变化数：**0**（3,560 键逐一完全不变）；删除键数：**0**；
  - 新增键数：**2**（只增不改）：
    1. `Chan.Defs.Level.sameLevelSearchLeadRule`（模块 `Chan.Defs.Level.SameLevelSearchLead`，SHA-256 `33c7b8622551d27112e4cb8f86a34216010c6260089788043bf8d78fd5e91d3b`）
    2. `Chan.Defs.Level.sameLevelSearchLeadRule.match_1`（模块 `Chan.Defs.Level.SameLevelSearchLead`，SHA-256 `a146bb437e0f35b28605f4d9426e759bcdaae802becce4d8adfc28f9ff1f24c6`）

### 3. 预检路径规则判定、两张 PR 文件清单与聚合入口核查

按主干 `formal_math/verification/precheck/precheck.py`（`ROLES` 与 `TRUSTED_FILES`）核对各文件角色归属：

| 文件路径 | 预检角色判定 | 归属 PR |
|---|---|---|
| `formal_math/Chan/Defs/Level/SameLevelSearchLead.lean` | `decl` | PR 1（`decl`） |
| `formal_math/statement-lock.json` | `decl` | PR 1（`decl`） |
| `formal_math/formalization.yaml` | `decl` | PR 1（`decl`） |
| `formal_math/HISTORY.md` | `decl` | PR 1（`decl`） |
| `.github/devskim-reviewed-1488.json` | `precheck` 范围外（刷新 `statement-lock.json` 摘要，沿 `#2528` 先例） | PR 1（`decl`） |
| `formal_math/Chan/Proofs/SameLevelSearchLead.lean` | `proof` | PR 2（`proof`） |
| `formal_math/ChanTest/SameLevelSearchLeadWitnesses.lean` | `proof`、`audit` | PR 2（`proof`） |
| `formal_math/Chan.lean` | `proof` | 不改 |
| `formal_math/lakefile.toml` | `infra`（受信文件） | 不改 |
| `formal_math/ChanTest/Probe.lean` | `infra`（受信文件） | 不改 |

- `decl` PR 文件清单：`formal_math/Chan/Defs/Level/SameLevelSearchLead.lean`、`formal_math/statement-lock.json`、`formal_math/formalization.yaml`、`formal_math/HISTORY.md`、`.github/devskim-reviewed-1488.json`（若 `proof` 合入后再回填已入库定理名，可沿 `#2532` 先例再走一条小 `decl` 台账提交）。
- `proof` PR 文件清单：`formal_math/Chan/Proofs/SameLevelSearchLead.lean`、`formal_math/ChanTest/SameLevelSearchLeadWitnesses.lean`。
- 聚合入口核查：`Chan.lean`、`lakefile.toml`、`ChanTest/Probe.lean` **均不需要改**。`lakefile.toml` 已为 `Chan` 配置 `globs = ["Chan.*"]`、为 `ChanTest` 配置 `roots = ["ChanTest.Probe"]` 与 `globs = ["ChanTest.+"]`，新增模块自动纳入构建与审计；`Chan.lean` 仅导入 `Chan.Smoke`（主干既往业务模块如 `CleanSplit` 亦不写入 `Chan.lean`）；`ChanTest/Probe.lean` 是 `infra` 受信探针文件，`decl`/`proof` 不得触碰。

### 4. 试编通过的规则定义（含文档串）

```lean
/-- 带前导搜索的同级别分解块规则实例（B1 型入口），与现行 `sameLevelRule` 并列，不替换现行也不设为默认。

目标层 `atDepth` 从块首 `i` 向右搜索最早三段成核位置 `s = firstSeedFrom xs i`，
将前导段一并吸收并在核末 `s + 3` 收块且立即确认（`rank = some 0`、`confirmed = true`）；
若从 `i` 起找不到成核三段窗口，则不出块。
目标层以下委托调用方指定的子规则 `subRule`，目标层以上不再分解。

与现行 `sameLevelRule`（A 型入口，仅检验 `[i, i + 3)` 成核）的区分对应票 #2487 所裁 A、B 并列幸存；
B 族内选取本实例入库属于结构选择（与 `sameLevelRule` 同为目标深度参数化规则、单合法尾立即确认、
与多候选版在任意交替序列上目标深度 0 规范切点相同，且支持上层一般前导长度）。

[038:18] 显然，一个好的分解，其分解规则下，必须保证分解的唯一性，否则这种分解就绝对不可能是好的分解。
[038:26] 因此，完全合理、不违反任何理论原则的，可以制定出这样的同级别分解规则：在某级别中，不定义中枢延伸，允许该级别上的盘整+盘整连接；与此同时，规定该级别以下的所有级别，都允许中枢延伸，不允许盘整+盘整连接；至于该级别以上级别，根本不考虑，因为所有走势都按该级别给分解了。
[033:24] 例如，对a+A+b+B+c，a完全可以有另一种释义，就是把a看成是围绕A这个中枢的一个波动，虽然A其实是后出现的，但不影响这种看法的意义。
-/
def sameLevelSearchLeadRule (atDepth : Nat := 0) (subRule : BlockRule.{u}) : BlockRule.{u} where
  rank k xs past i j :=
    if k < atDepth then subRule.rank k xs past i j
    else if k == atDepth then
      match firstSeedFrom xs i with
      | some s => if j == s + 3 then some 0 else none
      | none => none
    else none
  confirmed k xs past i j :=
    if k < atDepth then subRule.confirmed k xs past i j
    else if k == atDepth then
      match firstSeedFrom xs i with
      | some s => j == s + 3
      | none => false
    else false
```

### 5. 试编通过的核心定理完整陈述（命名空间 `Chan.Proofs.SameLevelSearchLead`）

1. 五项接口律合取：
```lean
theorem sameLevelSearchLead_interfaceLaws (d : Nat) (sub : BlockRule.{u})
    (hsub : InterfaceLaws sub) :
    InterfaceLaws (sameLevelSearchLeadRule d sub)

theorem sameLevelSearchLead_zero_interfaceLaws (sub : BlockRule.{u}) :
    InterfaceLaws (sameLevelSearchLeadRule 0 sub)
```

2. 规范塔存在且切点唯一：
```lean
theorem localCanonical_sameLevelSearchLead_unique {P : Type u} [LinearOrder P]
    (d : Nat) (sub : BlockRule.{u})
    (hd : DeterministicRule sub) (hm : MinThree sub)
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (sameLevelSearchLeadRule d sub) dir base

theorem localCanonical_sameLevelSearchLead_zero_unique {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P} :
    LocalCanonicalUnique (sameLevelSearchLeadRule 0 sub) dir base
```

3. 非空充要条件：
```lean
theorem sameLevelSearchLead_zero_nonempty_iff {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 sub) dir base) :
    t.val.cuts ≠ [] ↔ (firstSeedFrom base.items 0).isSome = true
```

4. 与 `sameLevelRule` 的一致域充要定理（附长度不超过 3 的下界）：
```lean
theorem sameLevel_eq_searchLead_zero_iff {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P}
    (tA : LocalCanonicalDecomp (sameLevelRule 0 sub) dir base)
    (tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 sub) dir base) :
    tA.val.cuts = tB.val.cuts ↔ firstSeedFrom base.items (sameLevelStop base.items) = none

theorem sameLevel_eq_searchLead_zero_of_len_le_3 {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u})
    {dir : CoarseDirPolicy} {base : AltSeq P}
    (hle : base.items.length ≤ 3)
    (tA : LocalCanonicalDecomp (sameLevelRule 0 sub) dir base)
    (tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 sub) dir base) :
    tA.val.cuts = tB.val.cuts
```

5. 两条 `Zigzag` 前导长度定理：
```lean
theorem zigzag_seed_or_next_seed {P : Type u} [LinearOrder P]
    (z : Zigzag P) {i : Nat} (hi : i + 4 ≤ z.val.items.length) :
    CanSeedCenter z.val.items i = true ∨ CanSeedCenter z.val.items (i + 1) = true

theorem zigzag_firstSeedFrom_le_succ {P : Type u} [LinearOrder P]
    (z : Zigzag P) {i s : Nat}
    (h : firstSeedFrom z.val.items i = some s) : s = i ∨ s = i + 1
```
