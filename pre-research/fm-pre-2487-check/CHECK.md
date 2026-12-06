# 票 #2487 独审补证与结论草稿非作者核对报告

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
