# NEW4 预研：塔顶只查起点 0

**结论：Z1–Z6 均已由 Lean 证明；默认九段、无上限，以及两者作委托规则的任意深度同级别分解，对每个输入都有唯一切点表；三个旧无塔见证的新塔均为零行塔。**

## 新定义只改塔顶末项

[ChanExplore/TopZero.lean:10](NEW4/ChanExplore/TopZero.lean#L10)：

```lean
def IsTopZeroCanonical (t : LevelTower r dir base) : Bool :=
  match t.stages? with
  | none => false
  | some (levels, top) =>
    levels.zipIdx.all (fun entry =>
      DeterministicBlocks r entry.2 entry.1.1.items entry.1.2) &&
      (r.ends levels.length top.items [] 0).isEmpty
```

| 检查 | 原规范 | 新规范 |
|---|---|---|
| `stages?` 还原失败 | `none => false` | 逐字相同 |
| 已完成各层 | `levels.zipIdx.all` 调用原 `DeterministicBlocks` | 逐字相同：零锚定、每边唯一占优、最后切点用该层完整逆序历史查无块尾 |
| 塔顶 | `(List.range top.items.length).all (fun i => (r.ends levels.length top.items [] i).isEmpty)` | `(r.ends levels.length top.items [] 0).isEmpty`；层深与空历史不变，只检查局部下标 0 |

[定义文本对比](DEFINITION.check.log)已核实，除名称和末项外逐字相同。规则本身、`ends`、`preferred`、`confirmed`、验证合法性的 `ValidDecomp` 及粗化策略都不变。空段列时，旧检查因遍历空范围而真，新检查也真：合法尾必须同时大于 0 且不超过段列长度。

## 定理及证明要点

| 编号 | 状态 | 结论与关键依据 |
|---|---|---|
| Z1 `z1` | 已证 | 旧塔仍是新塔。有段时从全称检查取 0；无段时用 `mem_ends` 排除合法尾。 |
| Z2 `z2` | 已证 | 同底层、规则及粗化方向策略，两座新规范塔切点相同。不需 `DeterministicRule`、`InterfaceLaws` 或独立合法性前提。旧 G1 使用的 `Run.top` 本来只读零起点；新规范仍能还原为 `Run`，沿用 `run_unique`。 |
| Z3 `z3` | 已证 | 只用规则级唯一占优和当前价格类型上各层各段列的三段下界。层内沿唯一尾递进；非空层若有 `m` 块、输入有 `n` 段，则 `3m ≤ n`，粗化为 `m < n` 段。零起点无尾直接停，不引入旧 G3 的全起点蕴含，也不加其他前提。 |
| Z4 `z4_*` | 已证 | 三条规则得到替换后的 `CanonicalUniqueSpec`。`*_all` 更直接：不经历史抽取器、不假定 `InterfaceLaws`，对每个 `AltSeq` 得到同一存在与切点唯一结论。 |
| Z5 `z5` | 已证 | 旧规范塔存在时，新旧塔切点相同：Z1 后应用 Z2。 |
| Z6 `z6_*` | 已证并求值 | 三个见证各有一座合法零行塔，而且任何新规范塔均无切点行；不依赖粗化方向策略。 |

Z4 的下界量化任意层深、一般 `List (Seg A)`、历史和候选切点；不要求方向交替、共端或可从底层粗化得到：

- **默认九段**：`carryScore` 有值先要求 `carryClass` 有值。首核位置 `seed ≥ i`，进入任一成功的类别分支前均检查 `j ≥ seed+3`。
- **无上限**：在线事件来自某个前缀扫描；`window?` 取出的中枢起点正是所搜到的 `seed ≥ i`。正式三类事件与扩展旁路两者都要求 `seed+3 ≤ k`，实际尾只可能是 `k` 或 `k+1`。证明覆盖两种回试方向和两种截尾方式。无上限规则在锁定源码中是 `BlockRule.{0}`，因此该实例的价格类型为 `Type`；默认九段与一般同级别定理保留源码的宇宙多态。
- **同级别**：深度低于目标时继承委托规则的三段界；正好到达时仅接受 `j = i+3`；超过时无合法尾。定理量化任意目标深度 `d : Nat`，同时给出两种委托规则的实例。这里的“唯一”按原 `CanonicalUniqueSpec` 定义比较 `sameCuts`，不比较证书。

## 三个见证：旧无塔，新塔都是 `[]`

每对相邻顶点生成一段。下面是 [WITNESSES.log](WITNESSES.log) 的求值字段；使用 `.firstSegment` 求值，Z6 的证明量化所有粗化方向策略。

| 规则 | 顶点价位 | 切点行表 | 合法 | 旧规范 | 新规范 | 塔顶 `ends(0)` | 塔顶 `ends(1)` |
|---|---|---|---|---|---|---|---|
| 默认九段 | `0,2,0,3,2,3,0,1` | `[]` | `true` | `false` | `true` | `[]` | `[(6, 0)]` |
| 无上限 | `0,1,0,3,2,3,0,1` | `[]` | `true` | `false` | `true` | `[]` | `[(6, 0)]` |
| 同级别目标深度 0（两种委托均同） | `1,0,3,2,3` | `[]` | `true` | `false` | `true` | `[]` | `[(4, 0)]` |

`[]` 表示塔没有已完成的行，不是 `[[0]]`；此时原始底层就是深度 0 的塔顶。非零起点的合法边仍然存在。

## 下游清点：`Chan/` 内没有定理实际消费全起点条款

对 `Chan/` 下全部 36 个 Lean 模块载入私有及公开声明，用声明类型和证明／定义体的常量引用取反向传递闭包（[脚本](AuditDeps.lean)、[输出](DEPENDENCIES.log)：共 3,632 个常量）。再查源码中的相关名字，包括别名与非声明引用；以 [单差异草稿](SWAP.diff) 在独立 `scratch-swap/` 编译。模块导入本身不算声明依赖。

| 声明 | 原位置 | 是否用到塔顶全起点 | 换成新规范后 |
|---|---|---|---|
| `IsLocalCanonical`（根） | [Canonical.lean:33](NEW4/Chan/Defs/Level/Canonical.lean#L33) | **是**，它定义这项检查 | 编译通过；布尔含义改变，接受三例旧规范拒绝的空塔 |
| `isLocalCanonical_eq_of_sameCuts`（直接） | [Canonical.lean:43](NEW4/Chan/Defs/Level/Canonical.lean#L43) | 否；展开规范后只用切点相同改写 `stages?` | 原证明通过，无须调整 |
| `IsCanonical`（直接） | [Canonical.lean:54](NEW4/Chan/Defs/Level/Canonical.lean#L54) | 否；仅别名 | 通过；传递新的布尔含义 |
| `LocalCanonicalDecomp`（间接） | [Canonical.lean:100](NEW4/Chan/Defs/Level/Canonical.lean#L100) | 否；将别名作为参数传给 `CanonicalDecomp` | 通过；合法性不变，允许的子类型元素增多 |
| `CanonicalUniqueSpec`（另一根；无引用者） | [Liveness.lean:51](NEW4/Chan/Defs/Limits/Liveness.lean#L51) | 否；它不引用旧规范，对调用方提供的谓词量化 | 不改声明；可直接传入新谓词，Z4 即为其定理 |

`CanonicalDecomp` 是上游通用子类型，不读取任一具体局部规范。其他 `Chan/` 模块没有引用者；`Audit/Literal` 也没有。实际目录中没有 `Chan/Spec` 或 `Chan/Test`；同级的 `ChanTest`、`ChanDyn`、`ChanChallenge` 在草稿替换后也实际编过。

**范围外的探索证明确实受影响。** 在相同草稿运行 `lake build ChanExplore.Greedy` 实际失败（[日志](SWAP.greedy.log)）：

- `run_of_canonical`（[Greedy.lean:194](NEW4/ChanExplore/Greedy.lean#L194)）仍把顶层合取交给全起点版 `run_of_realize`；该处类型不合，传递到 `sameCuts_of_local`。结论仍真，由 Z2 验证。
- `g3`（[Greedy.lean:396](NEW4/ChanExplore/Greedy.lean#L396)）把旧的带域全称项直接当作零起点等式；编译不接受。这是证明形状的变化，存在性由更弱的 Z3 验证。`localSpec` 只传递 `g3`。
- `g2`（[Greedy.lean:463、474](NEW4/ChanExplore/Greedy.lean#L463)）双向都是两种顶层条件的类型不合。若左边换新规范而右边仍用全起点 `Trace`，双向等价本身也不成立：Z6 三例的空塔满足左边，但旧 `Trace.top` 被 `ends(1)` 排除。
- `badTop_empty` 及 `missing_S/C/N`（[Rules.lean:81、272–277](NEW4/ChanExplore/Rules.lean#L81)）只对旧规范成立；直接换成新规范，Z6 就给出反例。草稿中没有越过 `Greedy` 的错误继续编译 `Rules`；这里是对命题的判断，不是独立编译读数。

## 构建、内核公理与受锁文件

| 目录 | 实际命令 | 结果 |
|---|---|---|
| `NEW4/`，加入原型前 | `lake build` | 成功，3,636 jobs；[基线日志](BUILD.baseline.log) |
| `NEW4/`，加入原型后 | `lake build` | 成功，3,638 jobs；[日志](BUILD.log) |
| `NEW4/` | `lake build --wfail` | 成功，3,638 jobs；零警告，[日志](BUILD.wfail.log) |
| `NEW4/` | `lake env lean ChanExplore/TopZero.lean` | 成功；[完整检查与求值](TOPZERO.check.log) |
| `NEW4/` | `lake env lean --run ../AuditDeps.lean <Chan 下全部模块>` | 成功；[引用及内核依赖扫描](DEPENDENCIES.log) |
| `scratch-swap/` | `lake build Chan ChanTest ChanDyn ChanChallenge` | 成功，3,623 jobs；[日志](SWAP.build.log) |
| `scratch-swap/` | `lake build ChanExplore.Greedy` | 预期失败，四处上述类型不合；[日志](SWAP.greedy.log) |

[AXIOMS.log](AXIOMS.log) 收录 28 条显式新定理逐条运行的 `#print axioms`：只有 `propext`、`Classical.choice`、`Quot.sound`。另在 Lean 环境中遍历该模块的 59 个定理常量（含生成项）：3,517 个传递依赖中未发现 `partial`、`unsafe` 或白名单外公理。见证证明用内核 `decide`，另列 `#eval` 的运行读数。交付源码无 `sorry`、自定义公理、`native_decide`。

交付树 `NEW4/Chan/Defs` 的 27 个文件与 `/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Defs` 原件的 SHA-256 清单逐项相同：[原件](defs-original.sha256)、[交付树](defs-work.sha256)、[空 diff](DEFS.diff)。草稿树另放，只有其 `Canonical.lean` 的顶层末项被替换。

开工前卷可用 16 GiB；依赖用同卷 `cp -cR` 克隆，草稿链接到此次克隆的依赖。收尾检查卷可用 15 GiB；目录除克隆依赖的逻辑计量外新增约 90 MiB（`du -sk -I packages .`，含草稿、两份构建产物与日志）。

**未完成事项：** Z1–Z6 和要求的清点均完成。完整的五项 `InterfaceLaws` 实例不在本项证明中；`*_all` 的存在性和唯一性已不依赖它。未改变旧规范或旧探索证明。

## Lean 定理陈述原文

以下按源文件顺序列出所有显式新定理，状态均为**已证**。变量上下文见同一 Lean 文件开头；`TopZeroDecomp`、`MinThree` 和 `TopZeroUnique` 的定义一并摘录。

```lean
abbrev TopZeroDecomp (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :=
  CanonicalDecomp r dir base (fun t => IsTopZeroCanonical t = true)

def MinThree (r : BlockRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (past : List Nat)
    (i j sc : Nat), r.rank k xs past i j = some sc → i+3 ≤ j

abbrev TopZeroUnique (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :=
  ∃ a : TopZeroDecomp r dir base, ∀ b : TopZeroDecomp r dir base, a.val.sameCuts b.val

theorem z1 (t : LevelTower r dir base) (h : IsLocalCanonical t = true) :
    IsTopZeroCanonical t = true

private theorem run_of_realize_zero {k : Nat} {s top : Stage P}
    {rows : List (List Nat)} {lv : List (Stage P × List Nat)}
    (hr : realize dir s rows = some (lv,top))
    (hrows : (lv.zipIdx k).all (okR r) = true)
    (htop : r.ends (k+lv.length) top.items [] 0 = []) :
    Run r dir k s rows

private theorem run_of_topZero (t : LevelTower r dir base) (hc : IsTopZeroCanonical t = true) :
    Run r dir 0 (Stage.bottom base) t.cuts

theorem z2 (a b : LevelTower r dir base)
    (ha : IsTopZeroCanonical a = true) (hb : IsTopZeroCanonical b = true) :
    a.sameCuts b

private theorem construct_zero {n : Nat} (s : Stage P) (k : Nat) (g : Good n s)
    (hd : DeterministicRule r)
    (hmin : ∀ (k : Nat) (xs : List (Seg P)) p i j sc, r.rank k xs p i j = some sc → i+3 ≤ j) :
    ∃ (rows : List (CutChain n)) (lv : List (Stage P × List Nat)) (top : Stage P),
      Fit s.raw rows ∧ realize dir s (rows.map CutChain.marks) = some (lv,top) ∧
      (lv.zipIdx k).all (okR r) = true ∧ (lv.zipIdx k).all (okV r) = true ∧
      r.ends (k+lv.length) top.items [] 0 = []

theorem z3 (hd : DeterministicRule r)
    (hmin : ∀ (k : Nat) (xs : List (Seg P)) p i j sc, r.rank k xs p i j = some sc → i+3 ≤ j) :
    ∃ a : TopZeroDecomp r dir base, ∀ b : TopZeroDecomp r dir base, a.val.sameCuts b.val

private theorem firstSeed_ge {xs : List (Seg P)} {i seed : Nat}
    (h : firstSeedFrom xs i = some seed) : i ≤ seed

theorem carry_minThree : MinThree (carryNineRule CarryNineParams.default)

private theorem window_start {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (h : Center.window? xs i j = some z) : z.start = i

private theorem scan_minThree {A : Type} [LinearOrder A] {xs : List (Seg A)} {seed : Nat} {requireThird : Bool}
    {j : Nat} {tag : Bool} (h : firstBreakOrExpand? xs seed requireThird = some (j,tag)) :
    seed+3 ≤ j

theorem nocap_minThree : MinThree noCapRule

theorem sameLevel_minThree (d : Nat) (sub : BlockRule.{u}) (hs : MinThree sub) :
    MinThree (sameLevelRule d sub)

theorem z4_carry_all : TopZeroUnique (carryNineRule CarryNineParams.default) dir base

theorem z4_nocap_all {A : Type} [LinearOrder A] {b : AltSeq A} :
    TopZeroUnique noCapRule dir b

theorem z4_sameLevel_carry_all (d : Nat) :
    TopZeroUnique (sameLevelRule d (carryNineRule CarryNineParams.default)) dir base

theorem z4_sameLevel_nocap_all {A : Type} [LinearOrder A] {b : AltSeq A} (d : Nat) :
    TopZeroUnique (sameLevelRule d noCapRule) dir b

theorem spec_topZero (extract : History P → AltSeq P)
    (hd : DeterministicRule r) (hm : MinThree r) :
    CanonicalUniqueSpec r dir extract (fun _ t => IsTopZeroCanonical t = true)

theorem z4_carry (extract : History P → AltSeq P) :
    CanonicalUniqueSpec (carryNineRule CarryNineParams.default) dir extract
      (fun _ t => IsTopZeroCanonical t = true)

theorem z4_nocap {A : Type} [LinearOrder A] (extract : History A → AltSeq A) :
    CanonicalUniqueSpec noCapRule dir extract (fun _ t => IsTopZeroCanonical t = true)

theorem z4_sameLevel (extract : History P → AltSeq P) (d : Nat) (sub : BlockRule.{u})
    (hd : DeterministicRule sub) (hm : MinThree sub) :
    CanonicalUniqueSpec (sameLevelRule d sub) dir extract (fun _ t => IsTopZeroCanonical t = true)

theorem z4_sameLevel_carry (extract : History P → AltSeq P) (d : Nat) :
    CanonicalUniqueSpec (sameLevelRule d (carryNineRule CarryNineParams.default)) dir extract
      (fun _ t => IsTopZeroCanonical t = true)

theorem z4_sameLevel_nocap {A : Type} [LinearOrder A] (extract : History A → AltSeq A) (d : Nat) :
    CanonicalUniqueSpec (sameLevelRule d noCapRule) dir extract (fun _ t => IsTopZeroCanonical t = true)

theorem z5 (old new : LevelTower r dir base)
    (ho : IsLocalCanonical old = true) (hn : IsTopZeroCanonical new = true) :
    old.sameCuts new

private theorem emptyTower_checks (h : r.ends 0 base.items [] 0 = []) :
    ValidDecomp (emptyTower r dir base) = true ∧ IsTopZeroCanonical (emptyTower r dir base) = true

private theorem emptyTower_unique (h : r.ends 0 base.items [] 0 = []) :
    ∃ a : TopZeroDecomp r dir base, a.val.cuts = [] ∧ ∀ b : TopZeroDecomp r dir base, b.val.cuts = []

theorem z6_carry (dir : CoarseDirPolicy) :
    ∃ a : TopZeroDecomp (carryNineRule CarryNineParams.default) dir bC, a.val.cuts = [] ∧
      ∀ b : TopZeroDecomp (carryNineRule CarryNineParams.default) dir bC, b.val.cuts = []

theorem z6_nocap (dir : CoarseDirPolicy) :
    ∃ a : TopZeroDecomp noCapRule dir bN, a.val.cuts = [] ∧
      ∀ b : TopZeroDecomp noCapRule dir bN, b.val.cuts = []

theorem z6_sameLevel (dir : CoarseDirPolicy) (sub : BlockRule.{0}) :
    ∃ a : TopZeroDecomp (sameLevelRule 0 sub) dir bS, a.val.cuts = [] ∧
      ∀ b : TopZeroDecomp (sameLevelRule 0 sub) dir bS, b.val.cuts = []
```

**收尾时刻（`date -u`）：** Thu Dec  3 16:15:14 UTC 2026；收尾验证自 Thu Dec  3 16:07:59 UTC 2026 开始，早于 16:35 UTC。
