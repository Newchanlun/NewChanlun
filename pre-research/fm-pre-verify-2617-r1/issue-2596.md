评论 7483369313
## 第一组立项草稿：笔的四种状态及转移的 Lean 陈述（未冻结）

主控（Claude Fable 5.2）写的陈述草稿，12 条 `theorem`，证明体都是 `sorry` 占位。文件 `Fm2596PenStmts.lean`，4509 字节，SHA-256 `db5bae639b53cf58af0a8ed4a22236b79299b484d2d46bd711bbcb4ebc36bcdd`。

- 已做：在主干 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4` 的 `formal_math` 源码上，本机断网用 `lake env lean` 过了类型检查（Lean 4.36.0，只读包缓存），除 `sorry` 警告外没有其他输出。
- 未做：非作者的反例先行与平凡战术探针。
- `transition_allowed091` 与四条 `transition_from_*` 是 `091:34` 连接表在主干 `penOnlineState` 上的字面读法，写出来是为了让反例先行去判真假，不是主控已相信它们成立。被判假的，反例入 `ChanTest/`，并把带前提的修正版或否定版换进冻结清单。

```lean
module

public import Chan.Defs.Base.Pen

@[expose] public section

namespace Chan.Proofs.PenStateMachine

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

variable {P : Type _} [LinearOrder P]

/-! ## 辅助定义 -/

/-- `091:34` 的连接表，另加「状态不变」：`(1,1)` 只接 `(1,0)`；`(-1,1)` 只接 `(-1,0)`；
`(1,0)` 接 `(1,1)` 或 `(-1,1)`；`(-1,0)` 接 `(-1,1)` 或 `(1,1)`。 -/
def allowed091 : PenOnlineState → PenOnlineState → Bool
  | ⟨.up, .extending⟩, ⟨.up, _⟩ => true
  | ⟨.down, .extending⟩, ⟨.down, _⟩ => true
  | ⟨.up, .forming⟩, ⟨.up, _⟩ => true
  | ⟨.up, .forming⟩, ⟨.down, .extending⟩ => true
  | ⟨.down, .forming⟩, ⟨.down, _⟩ => true
  | ⟨.down, .forming⟩, ⟨.up, .extending⟩ => true
  | _, _ => false

/-! ## 四种状态与编码 -/

theorem code_injective : Function.Injective PenOnlineState.code := by sorry

theorem code_mem (s : PenOnlineState) :
    s.code ∈ [((1 : Int), (0 : Nat)), (1, 1), (-1, 0), (-1, 1)] := by sorry

theorem code_surjective_on :
    ∀ c ∈ [((1 : Int), (0 : Nat)), (1, 1), (-1, 0), (-1, 1)],
      ∃ s : PenOnlineState, s.code = c := by sorry

theorem state_cases (s : PenOnlineState) :
    s = ⟨.up, .forming⟩ ∨ s = ⟨.up, .extending⟩ ∨
      s = ⟨.down, .forming⟩ ∨ s = ⟨.down, .extending⟩ := by sorry

/-- 四种状态都可达：各有一条无包含的合并 K 线列在老笔规则下落在该状态。 -/
theorem state_reachable (s : PenOnlineState) :
    ∃ bars : List (MergedBar Nat), IsInclusionFree bars ∧
      penOnlineState oldPenRule bars = some s := by sorry

/-! ## 追加一根合并 K 线时的转移 -/

/-- 有状态之后再追加一根，状态不会消失。 -/
theorem state_persists (r : PenRule) (tie : PenTiePolicy) (bars : List (MergedBar P))
    (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    (h : (penOnlineState r bars tie).isSome) :
    (penOnlineState r (bars ++ [b]) tie).isSome := by sorry

/-- `091:34` 整张连接表的字面读法：追加一根无包含的合并 K 线，前后状态落在连接表内。 -/
theorem transition_allowed091 (r : PenRule) (tie : PenTiePolicy) (bars : List (MergedBar P))
    (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b])) {s t : PenOnlineState}
    (hs : penOnlineState r bars tie = some s)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : allowed091 s t = true := by sorry

/-- `091:34` 第一句：`(1,1)` 之后不接 `(-1,1)` 或 `(-1,0)`。 -/
theorem transition_from_up_extending (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t.dir = .up := by sorry

/-- `091:34` 第二句：`(-1,1)` 之后只接 `(-1,0)`（或保持）。 -/
theorem transition_from_down_extending (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t.dir = .down := by sorry

/-- `091:34` 第三句：`(1,0)` 之后不接 `(-1,0)`。 -/
theorem transition_from_up_forming (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by sorry

/-- `091:34` 第四句：`(-1,0)` 之后不接 `(1,0)`。 -/
theorem transition_from_down_forming (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by sorry

/-- 连接表里的每一种连接（含保持）都有实例：老笔规则、自然数价格上各给一条见证。 -/
theorem transition_realized (s t : PenOnlineState) (hst : allowed091 s t = true) :
    ∃ (bars : List (MergedBar Nat)) (b : MergedBar Nat), IsInclusionFree (bars ++ [b]) ∧
      penOnlineState oldPenRule bars = some s ∧
      penOnlineState oldPenRule (bars ++ [b]) = some t := by sorry

end Chan.Proofs.PenStateMachine
```

评论 7483561005
## 第二、三组：引文包与盲写封存记录（甲方已封存）

记录人：W3 主控（Claude Fable 5.2）。只记哈希与流程，不含任何定义内容。

**引文包**：孤立分支 `pack/w3-sm`，提交 `33beaa8cff286eb555e4b0421f9ed602b04b5098`，文件 `pack/w3-sm/PACK.md`（SHA-256 `cc3f573219b034c28d27f74aba72ef8399053f1498583e815c02f8a2d83332ca`）。内容四项：非形式陈述、逐字引文与课行号、相关裁定、接口约束页；不含 Lean 签名。接口约束页定的文件是 `formal_math/Chan/Defs/Signal/Rhythm.lean`，公开定义名五个：`ConstructionOutcome`、`constructionOutcome?`、`inConstruction`、`Rhythm`、`rhythmAt?`。阶段类型不叫 `Stage`，因为主干 `Chan.Defs.Level.Stage` 已占用这个名字。

**甲方**（主控，SafeCode 本机）：本地分支 `blind/w3-sm-f`，头 `89db04794a54b70eb5aa702c689c63664f97c7dd`，父提交是主干 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4`，差分是新增 `formal_math/Chan/Defs/Signal/Rhythm.lean` 一个文件（73 行，6883 字节，SHA-256 `d6d48f225d2a0bf4e12d479a9bfbb01c22c998c7875449fb6c475bd09034a3a6`）。本机断网 `lake build --wfail Chan.Defs.Signal.Rhythm` 退出 0。分支未推送。写这份稿时乙方任务还在运行，主控没有读过乙方的任何产物。

**乙方**（Mac，`gemini-4-neon`，`thought_level` 取 `high`）：任务线程 `t3-thread://v2/7c88ea6d-c025-443f-87a2-64a29f187069/mcp:launch:fbee1494a7b99ff9c4c0a88268e34b0c71f0958e3e221baf27ce06f23329e213`，2026-12-07 13:27 UTC 派出。简报由总计划第 3.4 节的固定模板填四项生成：

```text
目标：为声明包 w3-sm 写出 Lean 定义草稿，供对撞使用。本任务只写定义，不写定理证明。
输入：只读分支 pack/w3-sm 在提交 33beaa8cff286eb555e4b0421f9ed602b04b5098 上的引文包（仓库 Newchanlun/NewChanlun，文件 pack/w3-sm/PACK.md，SHA-256 为 cc3f573219b034c28d27f74aba72ef8399053f1498583e815c02f8a2d83332ca）。不读其他分支，不读其他线程，不读 formal/ 与 .chanlun/definitions/。
产出：在分支 blind/w3-sm-n 上提交 formal_math/Chan/Defs 下接口约束页列出的文件。每个定义的文档串带引文包里的课行号与逐字引文。
验收：lake build --wfail 退出码 0。每个定义可判定或给出可判定实例。不出现禁用构造。
不要推送分支。完成后只回报 head SHA 与构建退出码。
固定约束：手册 3.9 的十四条，原样附后。
```

其后原样附了第 3.9 节的十四条。与模板「不加别的内容」的出入有两处，照实记录：(1) 明文解除第 5 条中对 `Chan/Defs` 的限制，范围限于新增 `Rhythm.lean` 一个文件；(2) 加了一页环境附页，只讲 Mac 上的只读路径、任务目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-w3-sm-blind-n`、基线源码与引文包的取法、在任务目录的本地仓库里提交、依赖副本的准备、不运行镜像同步、回复只含哈希与退出码。附页不含定义内容。简报全文是该任务线程的第一条消息。乙方分支名用 `blind/w3-sm-n`（模板原文的后缀 `a` 指 Astra，这里乙方是 Neon）。

**下一步**：乙方报完成后，把乙方的头与文件哈希补记在这里（封存），然后两份稿同步到远端（揭示），派非作者（`gpt-6.2-astra`）对撞。

评论 7483823169
## 第一组冻结陈述清单（笔的四种状态及转移）

非作者反例先行（Mac，`gpt-6.2-astra`，`xhigh`）的结论：草稿 12 条可冻结 9 条，须改 3 条，须删 0 条。报告：https://github.com/Newchanlun/NewChanlun/blob/b882b3f3f834abfa75ef53857741edf27a4d8c99/pre-research/fm-pre-w3-cex-penstate/REPORT.md 。

**`091:34` 连接表的字面读法在主干 `penOnlineState` 上不成立。** 核验者在自然数价格 0 至 4、前缀长度 0 至 7 的界内穷举，实际出现的（前状态，后状态）对比连接表多出两格：`(1,1)` 追加一根后直接到 `(-1,1)`，`(-1,1)` 追加一根后直接到 `(1,1)`。最短反例是点价 `[2,1,2]` 追加 `0` 与 `[0,1,0]` 追加 `2`。主控在本机用 `decide` 复核了下面第二个文件里的三条见证（Lean 4.36.0，主干 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4` 的源码），三条都通过。核验者的判断是：`allowed091` 对连接表的转写没有错，出入在于追加一根合并 K 线不等于只走连接表的一步。

**冻结的处理**

- 原 9 条不变。
- 三条字面读法（`transition_allowed091`、`transition_from_up_extending`、`transition_from_down_extending`）改为带前提 `oneEvent091` 的版本。前提与三条替换陈述出自核验者；主控把绑定元写成显式形式。核验者报告带前提复验在界内没有反例。
- 主控新增两条不带额外前提的陈述：`(1,1)` 之后不落到 `(-1,0)`，`(-1,1)` 之后不落到 `(1,0)`。依据是核验者实际转移表里这两格在界内的计数为 0；这两条的签名本身没有单独过一轮非作者核验。
- 三条反例与边界见证入 `formal_math/ChanTest/`：两条是上面的最短反例；第三条是点价 `[1,0,1,2,3,4]` 追加 `3`，新根没有跌破旧底，状态仍由 `(1,1)` 直接到 `(-1,1)`。

文件在孤立分支 `pack/w3-stmts` 的提交 ``dad39b54fd4773513301ef8cfd8e95a46c659217``，目录 `pack/w3-stmts/`。

### `Fm2596PenFrozen.lean`

14 条 `theorem`，6543 字节，SHA-256 `09fd1176fefd6410dc880140078fe4c7c8160ef44c4585a4736b2b2e9574dec6`。

```lean
module

public import Chan.Defs.Base.Pen

@[expose] public section

namespace Chan.Proofs.PenStateMachine

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

variable {P : Type _} [LinearOrder P]

/-! ## 辅助定义 -/

/-- `091:34` 的连接表，另加「状态不变」：`(1,1)` 只接 `(1,0)`；`(-1,1)` 只接 `(-1,0)`；
`(1,0)` 接 `(1,1)` 或 `(-1,1)`；`(-1,0)` 接 `(-1,1)` 或 `(1,1)`。 -/
def allowed091 : PenOnlineState → PenOnlineState → Bool
  | ⟨.up, .extending⟩, ⟨.up, _⟩ => true
  | ⟨.down, .extending⟩, ⟨.down, _⟩ => true
  | ⟨.up, .forming⟩, ⟨.up, _⟩ => true
  | ⟨.up, .forming⟩, ⟨.down, .extending⟩ => true
  | ⟨.down, .forming⟩, ⟨.down, _⟩ => true
  | ⟨.down, .forming⟩, ⟨.up, .extending⟩ => true
  | _, _ => false

/-- 追加一根合并 K 线只走连接表一步的结构条件，读追加前后的保留分型与新根的价格，不读追加后的状态。
延伸阶段：尾端分型的中心不变；若方向仍沿旧底向上或沿旧顶向下，新根不得严格突破该底或顶。
构造阶段：尾端分型的中心不变，或者新尾端分型的中心恰是追加前的末根。 -/
def oneEvent091 (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (s : PenOnlineState) : Bool :=
  match (penPivots r bars tie).getLast?, (penPivots r (bars ++ [b]) tie).getLast? with
  | some f, some g =>
    let within := match s.dir, f.kind with
      | .up, .bottom => decide (f.extreme ≤ b.range.lo)
      | .down, .top => decide (b.range.hi ≤ f.extreme)
      | _, _ => true
    (f.center == g.center && (s.phase == .forming || within)) ||
      (s.phase == .forming && g.center + 1 == bars.length)
  | _, _ => false

/-! ## 四种状态与编码 -/

theorem code_injective : Function.Injective PenOnlineState.code := by sorry

theorem code_mem (s : PenOnlineState) :
    s.code ∈ [((1 : Int), (0 : Nat)), (1, 1), (-1, 0), (-1, 1)] := by sorry

theorem code_surjective_on :
    ∀ c ∈ [((1 : Int), (0 : Nat)), (1, 1), (-1, 0), (-1, 1)],
      ∃ s : PenOnlineState, s.code = c := by sorry

theorem state_cases (s : PenOnlineState) :
    s = ⟨.up, .forming⟩ ∨ s = ⟨.up, .extending⟩ ∨
      s = ⟨.down, .forming⟩ ∨ s = ⟨.down, .extending⟩ := by sorry

/-- 四种状态都可达：各有一条无包含的合并 K 线列在老笔规则下落在该状态。 -/
theorem state_reachable (s : PenOnlineState) :
    ∃ bars : List (MergedBar Nat), IsInclusionFree bars ∧
      penOnlineState oldPenRule bars = some s := by sorry

/-! ## 追加一根合并 K 线时的转移 -/

/-- 有状态之后再追加一根，状态不会消失。 -/
theorem state_persists (r : PenRule) (tie : PenTiePolicy) (bars : List (MergedBar P))
    (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    (h : (penOnlineState r bars tie).isSome) :
    (penOnlineState r (bars ++ [b]) tie).isSome := by sorry

/-- 带 `oneEvent091` 前提的连接表：追加一根无包含的合并 K 线且满足该前提时，前后状态落在连接表内。 -/
theorem transition_allowed091 (r : PenRule) (tie : PenTiePolicy) (bars : List (MergedBar P))
    (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b])) {s t : PenOnlineState}
    (hs : penOnlineState r bars tie = some s)
    (ht : penOnlineState r (bars ++ [b]) tie = some t)
    (hstep : oneEvent091 r tie bars b s = true) : allowed091 s t = true := by sorry

/-- 带 `oneEvent091` 前提时，`(1,1)` 之后方向仍向上。 -/
theorem transition_from_up_extending (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t)
    (hstep : oneEvent091 r tie bars b ⟨.up, .extending⟩ = true) : t.dir = .up := by sorry

/-- 带 `oneEvent091` 前提时，`(-1,1)` 之后方向仍向下。 -/
theorem transition_from_down_extending (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t)
    (hstep : oneEvent091 r tie bars b ⟨.down, .extending⟩ = true) : t.dir = .down := by sorry

/-- 不带额外前提：`(1,1)` 之后追加一根，不会落到 `(-1,0)`。 -/
theorem transition_from_up_extending_not_down_forming (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by sorry

/-- 不带额外前提：`(-1,1)` 之后追加一根，不会落到 `(1,0)`。 -/
theorem transition_from_down_extending_not_up_forming (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by sorry

/-- `091:34` 第三句：`(1,0)` 之后不接 `(-1,0)`。 -/
theorem transition_from_up_forming (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by sorry

/-- `091:34` 第四句：`(-1,0)` 之后不接 `(1,0)`。 -/
theorem transition_from_down_forming (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P) (hfree : IsInclusionFree (bars ++ [b]))
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by sorry

/-- 连接表里的每一种连接（含保持）都有实例：老笔规则、自然数价格上各给一条见证。 -/
theorem transition_realized (s t : PenOnlineState) (hst : allowed091 s t = true) :
    ∃ (bars : List (MergedBar Nat)) (b : MergedBar Nat), IsInclusionFree (bars ++ [b]) ∧
      penOnlineState oldPenRule bars = some s ∧
      penOnlineState oldPenRule (bars ++ [b]) = some t := by sorry

end Chan.Proofs.PenStateMachine
```

### `Fm2596PenWitnesses.lean`

3 条 `theorem`，1501 字节，SHA-256 `1ac728715908f01505fe4cb20beca393a5afd3082320fc609bd745547c940962`。

```lean
module

public import Chan.Defs.Base.Pen

@[expose] public section

namespace ChanTest.PenStateMachineWitnesses

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

/-- 点价合并 K 线列 `ps` 追加点价 `p`：整列无包含，老笔规则、取早破平下追加前状态为 `s`、追加后状态为 `t`。 -/
def jump (ps : List Nat) (p : Nat) (s t : PenOnlineState) : Bool :=
  let bar : Nat → Nat → MergedBar Nat :=
    fun v i => MergedBar.singleton ⟨v, v, Nat.le_refl v⟩ i
  let xs : List (MergedBar Nat) := ps.zipIdx.map fun (v, i) => bar v i
  let ys : List (MergedBar Nat) := xs ++ [bar p ps.length]
  decide (IsInclusionFree ys) &&
    penOnlineState oldPenRule xs .preferEarlier == some s &&
    penOnlineState oldPenRule ys .preferEarlier == some t

/-- `(1,1)` 追加一根后直接到 `(-1,1)`：点价 `[2,1,2]` 追加 `0`。 -/
theorem up_extending_to_down_extending :
    jump [2, 1, 2] 0 ⟨.up, .extending⟩ ⟨.down, .extending⟩ = true := by sorry

/-- `(-1,1)` 追加一根后直接到 `(1,1)`：点价 `[0,1,0]` 追加 `2`。 -/
theorem down_extending_to_up_extending :
    jump [0, 1, 0] 2 ⟨.down, .extending⟩ ⟨.up, .extending⟩ = true := by sorry

/-- 新根没有跌破旧底 `0`，状态仍由 `(1,1)` 直接到 `(-1,1)`：点价 `[1,0,1,2,3,4]` 追加 `3`。 -/
theorem up_extending_to_down_extending_without_break :
    jump [1, 0, 1, 2, 3, 4] 3 ⟨.up, .extending⟩ ⟨.down, .extending⟩ = true := by sorry

end ChanTest.PenStateMachineWitnesses
```

冻结之后：入库定理的名字、绑定元与类型须与上面逐条一致，只把 `by sorry` 换成证明；可以加 `private` 辅助引理。证不出不改陈述，交不可证报告。

评论 7483859928
## 第二、三组：乙方封存与揭示记录

记录人：W3 主控（Claude Fable 5.2）。

**乙方封存**（Mac，请求的模型是 `gemini-4-neon`，提供方回报实际运行的是 `gemini-4-neon-high`）：本地分支 `blind/w3-sm-n`，头 `95c1ce9d68fa92c10d63bcd1d1210a1b16d82934`，新文件 `formal_math/Chan/Defs/Signal/Rhythm.lean` 7643 字节，SHA-256 `961c93e817b4d10674fc19f4c5329f12cd2c351589e9d08030bc3d245f039ade`。乙方回报 `lake build --wfail Chan.Defs.Signal.Rhythm` 与全包 `lake build --wfail` 退出码都是 0；依赖用的是只读金源只读挂载（macOS 根卷可用空间不足 12 GiB，没有拷独占副本）。乙方的回复只有这一行结果，没有文件内容。

**甲方封存**见上一条记录（https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7483561005 ）：头 `89db04794a54b70eb5aa702c689c63664f97c7dd`，文件 SHA-256 `d6d48f225d2a0bf4e12d479a9bfbb01c22c998c7875449fb6c475bd09034a3a6`。甲方封存评论发布在乙方报完成之前；到写这条记录为止，主控没有读过乙方的文件。

**揭示**：甲方分支随本条记录推到 `origin/blind/w3-sm-f`（头不变）。乙方的任务目录 `fm-pre-w3-sm-blind-n` 由对撞任务同步到 `wip/fm-pre-research-mirror`。

**对撞**：派 Mac 上的 `gpt-6.2-astra`（`xhigh`），它不是两份稿任何一份的作者。

评论 7484765227
## 第一组：第一级证明的结果、四条陈述被否定、第二轮草稿

**阶梯读数（第一组，冻结 17 条：14 条定理加 3 条见证）**：第一级（Mac，请求的模型是 `gemini-4-neon`，`thought_level` 取 `high`；提供方回报实际运行的是 `gemini-4-neon-high`）证出 13 条，未证出 4 条。未证出的 4 条不是证明难度问题：证明工位对每一条都给了内核反例，陈述按冻结的写法为假。这 4 条不升第二级，退回立项。

**被否定的四条**：`transition_from_up_forming`、`transition_from_down_forming`、`transition_from_up_extending_not_down_forming`、`transition_from_down_extending_not_up_forming`。它们对任意 `MergedBar` 列全称，只带无包含前提。证明工位的反例（镜像提交 `9a8613bbd9d509a588640030856d8b399e53cabf` 的 `pre-research/fm-pre-w3-l0-penstate/verify_all4_cex.lean`）用的合并 K 线，来源跨度都填 `[0,0]`，`lowAt`、`highAt` 取与位置无关的数（如 100），借成笔条件里对极值原始下标的间隔要求挡掉某些连边，使追加一根后尾端保留分型跳到一个旧分型上。主控在本机用 `lake env lean` 编译了这个文件（Lean 4.36.0，主干 `4f151271be6c716cac7cea797d02f02b5a54b4cd` 的 `Pen.lean`），四条 `cex_*` 与四条 `disproof_*` 都通过，没有错误输出。

**与反例先行的关系**：反例先行那一轮的穷举域是点价、来源跨度 `[i,i]` 的合并 K 线（长度到 8），在那个域里这四格的计数是 0。两条 `transition_from_*_forming` 当时被判为可冻结；另两条是主控依据同一张转移表新增的，没有单独过非作者核验。穷举域没有覆盖 `lowAt`、`highAt` 与位置不一致的输入，所以没有发现这些反例。

**证明出的 13 条**在分支 `proof/fm-w3-pen-state-machine`，头 `bb6892e259524f9fe5756dbc6ebe4738b96a4058`，基线 `4f151271be6c716cac7cea797d02f02b5a54b4cd`，一个提交，新增 `formal_math/Chan/Proofs/PenStateMachine.lean`（457 行）与 `formal_math/ChanTest/PenStateMachineWitnesses.lean`（42 行）。主控在本机核对：脚本逐条比对，入库的 10 条定理与 3 条见证的签名、3 个辅助定义的全文与冻结文件相同（冻结文件里另外 4 条不在分支里），没有冻结清单以外的公开声明；`lake build --wfail Chan.Proofs.PenStateMachine ChanTest.PenStateMachineWitnesses` 退出 0；13 条逐条 `#print axioms` 只出现 `propext`、`Classical.choice`、`Quot.sound`；禁用构造检索没有命中。带 `oneEvent091` 前提的连接表定理 `transition_allowed091` 在其中，已证出。

**第二轮草稿（未冻结）**：四条陈述加上前提「整列是某条原始 K 线列经 `klineNormalize` 的输出」。这是主控的修法，是否成立由下一轮反例先行判；若在规范化输入上仍有反例，就按反例收口，把否定入库。四条被否定的原陈述连同反例，作为见证进 `formal_math/ChanTest/`。

文件 `Fm2596PenR2Stmts.lean`，4 条 `theorem`，2355 字节，SHA-256 `29b3a7cec613dff7cc9d1c0fcbf60db293d488b532b5a30903149c77dcf71630`，本机过了类型检查。

```lean
module

public import Chan.Defs.Base.Pen

public section

namespace Chan.Proofs.PenStateMachine

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

variable {P : Type _} [LinearOrder P]

/-! ## 输入来自包含规范化时的四条转移（第二轮草稿）

第一轮冻结的四条不带额外前提的转移陈述，在任意 `MergedBar` 输入上为假：反例用的合并 K 线，
其 `lowAt`、`highAt` 与来源跨度不是任何原始 K 线列规范化的结果。这里加上「整列是某条原始 K 线列的
规范化输出」这一前提。 -/

theorem transition_from_up_forming_normalized (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by sorry

theorem transition_from_down_forming_normalized (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by sorry

theorem transition_from_up_extending_not_down_forming_normalized (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by sorry

theorem transition_from_down_extending_not_up_forming_normalized (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by sorry

end Chan.Proofs.PenStateMachine
```

评论 7484788689
## 第二、三组：对撞结论、取稿与融合稿、拟证陈述草稿

记录人：W3 主控（Claude Fable 5.2）。

**对撞结论**（Mac，`gpt-6.2-astra`，`xhigh`，不是两份稿的作者）：五对定义的结论都是等价，对撞工位报告每一对都在 Lean 里证出逐点等价，没有分离路径。报告：https://github.com/Newchanlun/NewChanlun/blob/08fa3fb38b3855a3a931156498f6269c9006f0db/pre-research/fm-pre-w3-sm-collide/REPORT.md ；证明文件：同一提交的 `pre-research/fm-pre-w3-sm-collide/formal_math/Collide.lean`。乙方稿的揭示镜像提交是 `b93094c1921554685cce704b1c513709d7584590`。主控没有复核这些等价证明。

对撞工位报告的要点：

- 引文包列的五个原文未说之点，两份稿各自取了相同的读法：所引发的中枢取观察起点以来的首个同级枢；构造过程左闭右开，首个第三类买卖点出现的切点已有结局；深度零读类第三类买卖点；观察起点不是任何一侧的第一类买卖点时无阶段；构造结束之后是中间。
- 搜索域里一类买卖点为真的分解有 5 份（三个一买、两个一卖），都来自补充的手工构造与一座 79 段塔；三条规则的小折线域（15,448 份层账本）里一类买卖点为真的是 0 份。所以这次比较的力量主要来自 Lean 里的一般等价证明，不来自有限搜索。
- 两份稿共同的边界：`rhythmAt?` 只读以分解的观察起点开启的那一次构造，不在段表里寻找别的第一类买卖点；要读另一次构造，得换观察起点。

**取稿**：按总计划第 3.4 节「结构递归、可判定、垃圾值暴露点少」取一份进 `Chan/Defs`。取乙方稿。理由：乙方稿恰好只有接口约束页列的五个公开定义；甲方稿多公开了两个辅助定义 `Decomposition.inducedCenter?` 与 `inducedThird`，对撞工位指出前者不接观察切点，直接调用可以读到当刻尚未确立的枢。甲方稿连同等价证明进 `Chan/Proofs`。甲方稿的作者是主控本人。

**融合稿**：乙方稿加两处文档串订正（对撞工位指出 `rhythmAt?` 文档串里「尚未出现第一类买卖点」「下一次第一类买卖点之前」按整段历史理解时比代码检查的范围宽）。定义体与封存的乙方稿相同。按第 3.4 节，封存之后的改动算新一轮，原稿保留在镜像。融合稿 `RhythmFused.lean` 的 SHA-256 为 `01ef261581dbf6b867f1e60018bf4dfe620107f680da1117056b6c5c4724adb5`，本机断网 `lake build --wfail Chan.Defs.Signal.Rhythm` 退出 0。与乙方稿的差分：

```diff
71c71
< 1. 观察切点越界，或观察起点 `d.origin` 既不是第一类买点也不是第一类卖点（尚未出现第一类买卖点）时，返回 `none`（无阶段）。
---
> 1. 观察切点越界，或观察起点 `d.origin` 既不是第一类买点也不是第一类卖点时，返回 `none`（无阶段）。本函数只读以 `d.origin` 为起点的那一次构造，不在段表里寻找别的第一类买卖点。
73c73,74
< 3. 任一侧的构造已经完成（`some .completed`）或已经失败（`some .failed`）后，在观察到下一次第一类买卖点之前的切点均返回 `some .middle`。
---
> 3. 恰有一侧有值且该侧的构造已经完成（`some .completed`）或已经失败（`some .failed`）时返回 `some .middle`。要读之后的另一次构造，由调用方传入以那次构造的第一类买卖点为观察起点的分解。
> 4. 两侧同时有值时返回 `none`。
```

**拟证陈述草稿（未冻结）**：`Fm2596RhythmStmts.lean`，17 条 `theorem` 加两个辅助定义，SHA-256 `91aaaf80718d126a0284add7d72f5789d079a927e61caf3d39ae652e2ab6cd43`，在融合稿上过了类型检查。内容：结局无值的充要条件、起点处在构造中、结局确定后不再变、在构造中向起点方向封闭、完成与失败各对应一个第三类买卖点、两侧不同时有值、三阶段各自的充要条件、阶段沿切点前进的状态机（底或顶只能保持或转入中间，中间只能保持）。

三个文件在孤立分支 `pack/w3-stmts` 的提交 `a1a3f76d8e81aa976000fbabbbcd142c3aaf92b3`，目录 `pack/w3-stmts/draft/`（同目录还有第一组第二轮草稿 `Fm2596PenR2Stmts.lean`）。

**下一步**：融合稿送独审封闸，拟证陈述送反例先行（同一个非作者任务）；通过后在 #2296 留评论，再开 `decl` PR 入锁。

评论 7485156251
## 第二、三组：封闸第一轮 BLOCK（一句文档串）与订正；17 条拟证陈述冻结

记录人：W3 主控（Claude Fable 5.2）。

**封闸第一轮**（Mac，`gpt-6.2-astra`，`xhigh`）：`BLOCK`，绑定 `RhythmFused.lean` 的 SHA-256 `01ef261581dbf6b867f1e60018bf4dfe620107f680da1117056b6c5c4724adb5`。八项清单里七项通过，第 3 项（文档串与定义体）有一处：`inConstruction` 文档串第 56 行写「起点 `d.origin` 落在构造过程之内」，没有带「起点是该侧第一类买卖点」的前提；独审给了持证分解上的 `decide` 反例（对一买起点问卖侧，返回 `false`）。独审写明不需要改定义体、公开签名或主干受锁声明。报告：https://github.com/Newchanlun/NewChanlun/blob/7cd9d1d8d36ebdef53d23a55e5c401e7472e4641/pre-research/fm-pre-w3-sm-seal/REPORT.md 。

**订正**：照独审给的替换句替换第 56 行整句，其余字节不动。第二版 `RhythmFused2.lean` 的 SHA-256 为 `375af84a0ecdcc0e62294e8e2f91cb08e6a7e39438ac1c1f01535bdd679d3c5c`，本机断网 `lake build --wfail Chan.Defs.Signal.Rhythm` 退出 0。差分：

```diff
56c56
< 按左闭右开口径：起点 `d.origin` 落在构造过程之内，引发中枢首次出现第三类买卖点的切点本身及之后不再落在构造过程之内，等价于 `constructionOutcome? d judge side cut = some .forming`。
---
> `inConstruction d judge side cut = true` 当且仅当 `constructionOutcome? d judge side cut = some .forming`。若 `d.origin` 是该侧第一类买卖点，则起点本身在构造过程中，所引发中枢首次出现第三类买卖点的切点及其后不在其中；若起点不是该侧第一类买卖点，则对所有切点均返回 `false`。
```

这是这道闸的第一次 `BLOCK`。第二版送第二轮封闸。

**17 条拟证陈述冻结**：同一个任务的反例先行结论是 17 条可冻结 17 条，须改 0 条。独审报告检查了 1,750 份含起点的持证分解，其中一类买卖点为真的 109 份（55 份一买、54 份一卖），18 份走到失败、18 份走到完成；102 次单战术探针没有一条被一步证完；`rhythmStep` 的五条允许的边都实际走到。独审指出 `constructionOutcome?_sides_exclusive` 所依赖的主干互斥定理是 `Chan.Proofs.DirectionReadersCoupling.firstPoint_buy_sell_disjoint`（经 `Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq` 改写到现行 `firstPoint`）。冻结文件 `pack/w3-stmts/Fm2596RhythmFrozen.lean`（与草稿逐字节相同，SHA-256 `91aaaf80718d126a0284add7d72f5789d079a927e61caf3d39ae652e2ab6cd43`），在孤立分支 `pack/w3-stmts` 的提交 `ba17b8449a677874ef511bc28338af17a7b13f02`。证明要等定义入锁之后才能入库。

**独审的观察（不阻断，登记为待办）**：固定观察起点的读取器不足以表达 `108:36` 说的整段走势的节奏。同一条路径、同一观察切点，起点取 0 时读无值，取 8 时读底；一次构造结束后不换起点就一直读中间。要表达整段划分，需要新增一个沿切点重设候选起点的读取器，并定清两件原文没说的事：首个起点之前的时刻怎么归属；旧构造没结束又遇到新起点时怎么归属。这是新的定义，要另走一遍八步；覆盖范围、阶段唯一性、与固定起点读数的一致性是它上面的定理。独审另建议补四条陈述（价格对偶下底顶互换、结局已定的充要刻画、后继阶段存在唯一、全段读取器与固定起点读数一致）。

评论 7485492933
## 第二、三组：封闸第二轮 PASS

封闸第二轮（Mac，`gpt-6.2-astra`，`xhigh`）：`PASS`，绑定 `RhythmFused2.lean` 的 SHA-256 `375af84a0ecdcc0e62294e8e2f91cb08e6a7e39438ac1c1f01535bdd679d3c5c`。独审报告：两版各 86 行，差异只在第 56 行，新句与第一轮指定的替换句逐字节相同；八项清单都通过；把第二版放到 `formal_math/Chan/Defs/Signal/Rhythm.lean` 后 `lake build --wfail Chan.Defs.Signal.Rhythm` 退出 0。报告：https://github.com/Newchanlun/NewChanlun/blob/5ed2d03b664a61461509bb1a1a61ee0e374e546f/pre-research/fm-pre-w3-sm-seal-r2/REPORT.md 。

已在 #2296 留评论（https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7485341681 ）。下一步是 `decl` 角色的入锁 PR：新增 `formal_math/Chan/Defs/Signal/Rhythm.lean`（字节取 `RhythmFused2.lean`），更新声明锁与 DevSkim 复核清单，在台账 B-27 登记。

评论 7485586502
## 第一组第二轮：反例先行的结论与冻结

记录人：W3 主控（Claude Fable 5.2）。

**反例先行第二轮**（Mac，`gpt-6.2-astra`，`xhigh`）：四条带规范化前提的陈述可冻结 4 条，签名不改。报告：https://github.com/Newchanlun/NewChanlun/tree/372494ea1be438431ba2158a68971ed1504026bd/pre-research/fm-pre-w3-cex-penstate-r2 。核验者报告的要点：

- 直接穷举（四种原始区间，其中两种有包含关系；原始长度 1 至 10 的 1,398,100 条原始列，两种初始包含方向、三种笔规则、两种破平）16,777,200 次前后比较，四个禁格的计数是 0。针对第一级反例机制的长列搜索（原始长度 7 至 72，合并长度到 64，另加五种笔规则变体）23,680,000 次比较，计数也是 0。长列搜索用的是 C 转写，核验者取同种子的前 1,024 条在基线 Lean 上回放核对过。
- 前提 `hnorm` 的含义：`bars ++ [b]` 是某条原始列的规范化输出时，`bars` 是同一条原始列某个前缀的规范化输出，但那个前缀不一定是「去掉最后一根原始 K 线」。所以这四条说的是合并 K 线列的相邻两个前缀，不是相邻两个原始输入时刻。
- **换成「追加一根原始 K 线」的时钟，两条从延伸状态出发的陈述为假。** 七根原始历史加一根新输入，合并根数不变（末根由 `[1,5]` 并成 `[1,6]`），保留分型从两个退到一个，状态由 `(1,1)` 直接变为 `(-1,0)`；价格对偶给出另一条。规则是 `disjointFractalPenRule newPenRule`。
- 四条一般陈述尚未证出。核验者在任务草稿里证了三件可供证明用的事：规范化输出无包含；每根输出的极值下标落在自己的来源跨度内、相邻跨度首尾相接；前后尾端是同一分型或后尾端恰是新确认的分型时，后状态若是构造状态就与前状态同方向。余下的缺口是：追加之后尾端保留分型会不会改指另一个旧分型。

**主控在本机复核的事项**：下面第二个文件里的六条见证（四条对第一轮原陈述的否定，数据比第一级给的短：构造状态 11 加 1 根，延伸状态 20 加 1 根；两条原始时钟的反例）在主干 `4f151271be6c716cac7cea797d02f02b5a54b4cd` 的 `Pen.lean` 上用 `lake env lean` 编译，退出 0；把其中一条的结论改错再编译，`decide` 报假，退出 1。

**冻结**（孤立分支 `pack/w3-stmts` 提交 `92650ad1a4c2f42549794f1c8fc0cb3d7dd2f739`，目录 `pack/w3-stmts/`）：

- `Fm2596PenR2Frozen.lean`：4 条 `theorem`，与第二轮草稿逐字节相同，SHA-256 `29b3a7cec613dff7cc9d1c0fcbf60db293d488b532b5a30903149c77dcf71630`。
- `Fm2596PenR2Witnesses.lean`：6 条见证 `theorem`（带证明）与辅助定义，SHA-256 `394c8704773dba46391c16ae16005267c0b955815e21c3a30ce0f28df4389ec9`。四条否定出自核验者；两条原始时钟反例也出自核验者，主控补了文档串。

**登记待办**：原始 K 线时钟下的转移表是另一个问题（并入末根的更新会让保留分型后退）。`091:34` 说的「当下」更接近原始时钟。这一点与 `091:28` 字面读法已被否定同属一类，收尾时登记到台账 B-7。

评论 7486422239
## 第二、三组：入锁分支已备好（未开 PR）

入锁工位（Mac，请求的模型是 `gemini-4-neon`，`thought_level` 取 `high`；提供方回报实际运行的是 `gemini-4-neon-high`）交付了分支 `decl/fm-w3-rhythm`，头 `077bc075046cd6fdb54267dd9ef9cded3b31e7ea`，基线 `5a6ab76810cb223acaecc37c12d44b7bb241a74c`，一个提交。

**主控在本机核对的事项**：

- `git diff --numstat 5a6ab76810cb223acaecc37c12d44b7bb241a74c 077bc075046cd6fdb54267dd9ef9cded3b31e7ea` 是五个文件：`.github/devskim-reviewed-1488.json` 1 增 1 删，`formal_math/Chan/Defs/Signal/Rhythm.lean` 86 增，`formal_math/HISTORY.md` 1 增 1 删，`formal_math/formalization.yaml` 2 增 1 删，`formal_math/statement-lock.json` 64 增。
- 分支头上 `formal_math/Chan/Defs/Signal/Rhythm.lean` 的 SHA-256 是 `375af84a0ecdcc0e62294e8e2f91cb08e6a7e39438ac1c1f01535bdd679d3c5c`，与过了封闸的 `RhythmFused2.lean` 相同。
- 声明锁由 3564 条变为 3628 条：旧条目删除 0 条、改值 0 条，新增 64 条；新增条目的键都以 `Chan.Defs.Signal.ConstructionOutcome`、`Chan.Defs.Signal.Rhythm`、`Chan.Defs.Signal.constructionOutcome?`、`Chan.Defs.Signal.inConstruction`、`Chan.Defs.Signal.instDecidableEqConstructionOutcome`、`Chan.Defs.Signal.instDecidableEqRhythm`、`Chan.Defs.Signal.rhythmAt?` 之一开头。
- 与主干 `a4984f9c1204ea7bc6bc12c4c78be0175323e3f0` 试合并（`git merge-tree --write-tree`）没有冲突。

**工位回报、主控没有复核的事项**：预检 `PRECHECK GREEN OK 077bc075046cd6fdb54267dd9ef9cded3b31e7ea role=decl`；七步闸门在该提交上七步全绿（第 7 步 `128 个模块，3628 条锁行`）；DevSkim 扫描门复跑新增 0；七个声明名的 `#check` 都通过；台账 B-27 两处的文字照任务书给的原文；门禁没有要求补 `citations`，所以没有动。镜像提交 `bd2ff000147809ec4f0b3db5df0dce7e3368fc4c`。

**顺序**：PR #2600 先合入。之后本分支追平主干，开 PR，送非作者独立核验。两张 PR 都改 `formal_math/`，先后合入时后一张要重新核验，所以不并行送审。

评论 7489350250
## 第一组第二轮：第一级证明的结果与主控的证明后核对

**阶梯读数（第一组第二轮，冻结 4 条定理加 6 条已带证明的见证）**：第一级（Mac，请求的模型是 `gemini-4-neon`，`thought_level` 取 `high`；提供方回报实际运行的是 `gemini-4-neon-high`）4 条定理证出 4 条，按作者的逐条表都在第一轮；6 条见证照冻结文件原样入库，不计读数。没有定理升到第二级。

**分支**：`proof/fm-w3-pen-state-machine`，头 `1fa5d67b0600deba03d70e10d06611177896d3ac`，基线是主干 `4f151271be6c716cac7cea797d02f02b5a54b4cd`，九个提交（含第一轮的一个）。`git diff --numstat 4f151271be6c716cac7cea797d02f02b5a54b4cd 1fa5d67b0600deba03d70e10d06611177896d3ac` 是三个新增文件：`formal_math/Chan/Proofs/PenStateMachine.lean` 8366 行，`formal_math/ChanTest/PenStateMachineWitnesses.lean` 42 行，`formal_math/ChanTest/PenTransitionCounterexamples.lean` 92 行。未开 PR。

**主控在本机核对的事项**（主控起草并冻结了陈述，没有编写入库证明）：

- `PenStateMachine.lean` 的公开声明是 2 个辅助定义（`allowed091`、`oneEvent091`）与 14 条定理：第一轮冻结文件 `Fm2596PenFrozen.lean` 里除被否定的 4 条之外的 10 条，加第二轮冻结文件 `Fm2596PenR2Frozen.lean`（SHA-256 `29b3a7cec613dff7cc9d1c0fcbf60db293d488b532b5a30903149c77dcf71630`）的 4 条。用脚本逐条比对：去掉注释、规范化空白后，这 14 条的签名（名字到 `:=` 之前）与 2 个辅助定义的全文和冻结文件相同；没有冻结清单以外的公开声明。文件另有 124 条 `private theorem` 与 24 个 `private def` 或 `private abbrev`。
- `PenTransitionCounterexamples.lean` 的 SHA-256 是 `394c8704773dba46391c16ae16005267c0b955815e21c3a30ce0f28df4389ec9`，与冻结的见证文件相同；`PenStateMachineWitnesses.lean` 的 3 条见证与第一轮冻结文件比对相同。
- 在分支头的 `formal_math` 源码上，本机断网 `LEAN_NUM_THREADS=4 lake build --wfail Chan.Proofs.PenStateMachine ChanTest.PenStateMachineWitnesses ChanTest.PenTransitionCounterexamples` 退出 0（Lean 4.36.0，只读包缓存）。
- 对三个文件里的 23 条公开定理逐条 `#print axioms`：出现的公理只有 `propext`、`Classical.choice`、`Quot.sound`。
- 在 `PenStateMachine.lean` 里检索 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`partial`、`extern`、`set_option`、`#eval`，没有命中。

**作者回报、主控没有复核的事项**：全包 `lake build --wfail` 退出 0（`LEAN_NUM_THREADS=4`）；20 项 `private` 声明移植自非作者核验工位在反例先行第二轮写的草稿（镜像提交 `372494ea1be438431ba2158a68971ed1504026bd` 的 `pre-research/fm-pre-w3-cex-penstate-r2/`：规范化输出无包含、极值下标落在来源跨度内、尾端局部性三组），其余 `private` 引理是本轮新写的；证明的主线是「追加一根之后，饱和修补得到的末端点留在折栈顶簇里」，对两种破平策略分别证出再合流；依赖用只读金源的只读绑定；任务目录镜像提交 `c3c8853ba3eb8925bf096188a5a6e72f8cc6c59c`。

**第一组到此的结论**：

- 四种状态与编码、可达性、状态不消失、带 `oneEvent091` 前提的连接表、连接表各格可实现：已证（第一轮 10 条）。
- `091:34` 连接表的字面读法：被否定，三条见证（第一轮）。
- 「追加一根后不落到反向的构造状态」：对任意无包含的合并 K 线列为假（四条否定见证）；对规范化输出成立（第二轮 4 条已证）；以原始 K 线为时钟时，两条从延伸状态出发的为假（两条见证）。

**下一步**：与 #2593 乙组的证明分支合成 W3 的第二张证明 PR，排在入锁 PR #2607 之后送核验。`PenStateMachine.lean` 有 8366 行，送核验前先看七步闸门对单文件体量有没有限制，再决定要不要拆模块。

评论 7493451269
## PR #2607 已合入：五个声明入锁

- 合入提交（squash）：`47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295`，已在 `origin/main` 的历史里；PR 读回 `state=MERGED`、`mergedAt=2026-12-07T19:19:42Z`、`baseRefName=main`。合入命令带 `--match-head-commit 8bfeeb08a0b96067c04dc83c29af15e3fc4bd181`。
- 合入所依据的非作者独立核验：https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7493421697 （第八轮，`PASS`，绑定头 `8bfeeb08a0b96067c04dc83c29af15e3fc4bd181`、基线 `0ed6ceb76e670fbc8f548e1d94d50735ed84adad`、`patch-id` `bc53f3bb41605149674d9f6c954654bf0177e38d`；七步闸门的证据取自托管 CI 的 `formal-math-pr` 作业）。合入时远端主干仍是该基线；该头上 `ci-ok`（check-run `146896566310`）与 `DevSkim`（check-run `146896167217`）都由 App `15368` 给出 `completed/success`。
- 合入提交的 `formal_math` 子树的树对象与核验过的头相同（`9da1ebcb166c3ce6117b91d502442b256af03d39`）。主干的 `formal_math/statement-lock.json` 现有 3628 条。
- 这张 PR 先后派了八轮核验：第一轮 `BLOCK`（台账 B-27 一句），第二轮 `PASS`（随后与主干冲突），第三轮 `INFRA`（Mac 上闸门被别的任务抢占），第四轮 `PASS`，第五轮 `BLOCK`（正文半句，发出时该任务已被主控取消），第六、七、八轮 `PASS`。第四、六、七轮的 `PASS` 都因主干在合入前前进而没有用上；其间主控追平七次，其中一次有手工冲突消解（`.github/devskim-reviewed-1488.json`），一次走了机械重绑定记录（https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7491770382 ，也没有用上）。

**下一步**：三阶段的 17 条冻结陈述（`pack/w3-stmts/Fm2596RhythmFrozen.lean`）可以起证明分支了；甲方稿连同对撞工位的等价证明、手工见证一并入 `Chan/Proofs` 与 `ChanTest`。

评论 7494184486
## 第二、三组：第一级证明的结果与主控的证明后核对

记录人：W3 主控（Claude Fable 5.2）。

**阶梯读数（第二、三组，冻结 17 条）**：第一级（Mac，请求的模型是 `gemini-4-neon`，`thought_level` 取 `high`；提供方回报实际运行的是 `gemini-4-neon-high`）证出 17 条，未证出 0 条，按作者的逐条表都在第一轮。没有定理升到第二级。甲方稿等价与手工见证两项是移植，不计读数。

**分支**：`proof/fm-w3-rhythm-basics`，头 `fac504ae43bd7b9a6fbcc3626af408057060800e`，基线是主干 `47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295`，一个提交，差分是三个新增文件：`formal_math/Chan/Proofs/RhythmBasics.lean` 608 行，`formal_math/Chan/Proofs/RhythmBlindDraft.lean` 274 行，`formal_math/ChanTest/RhythmWitnesses.lean` 113 行。

**主控在本机核对的事项**（主控起草并冻结了 17 条陈述，没有编写入库证明）：

- 用脚本把 `RhythmBasics.lean` 与冻结文件 `Fm2596RhythmFrozen.lean`（SHA-256 `91aaaf80718d126a0284add7d72f5789d079a927e61caf3d39ae652e2ab6cd43`）逐条比对：去掉注释、规范化空白后，17 条 `theorem` 的签名（名字到 `:=` 之前）与辅助定义 `rhythmStep`、`thirdOn` 的全文相同；没有冻结清单以外的公开声明。文件另有 7 条 `private theorem` 与 1 个 `private def`。
- 在分支头的 `formal_math` 源码上，本机断网 `lake build --wfail Chan.Proofs.RhythmBasics Chan.Proofs.RhythmBlindDraft ChanTest.RhythmWitnesses` 退出 0（Lean 4.36.0，只读包缓存）。
- 对三个文件里的 28 条公开定理逐条 `#print axioms`：4 条不依赖任何公理，其余出现的公理只有 `propext`、`Classical.choice`、`Quot.sound`。
- 在三个文件里检索 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`partial`、`extern`、`set_option`、`#eval`：只命中 `RhythmWitnesses.lean` 第 11 行的 `set_option maxRecDepth 16384`（主干 `formal_math/ChanTest/` 下已有同类设置）。

**作者回报、主控没有复核的事项**：全包 `lake build --wfail` 退出 0（`LEAN_NUM_THREADS=4`，3838 个作业）；`RhythmBlindDraft.lean` 的 18 项公开声明（甲方稿 7 项、两套枚举之间来回的函数 4 项、等价定理 7 项）移植自对撞工位（`gpt-6.2-astra`）的 `Collide.lean`（镜像提交 `08fa3fb38b3855a3a931156498f6269c9006f0db` 的 `pre-research/fm-pre-w3-sm-collide/formal_math/`），等价定理直接对主干 `Chan.Defs.Signal` 的声明陈述，`outcomeEq` 的证明体为跨模块展开改了两处改写；`RhythmWitnesses.lean` 的 17 项公开声明（13 个定义与数据、4 条见证）移植自独审工位（`gpt-6.2-astra`）的 `Hands.lean`（镜像提交 `7cd9d1d8d36ebdef53d23a55e5c401e7472e4641` 的 `pre-research/fm-pre-w3-sm-seal/formal_math/`），证明工位给四条见证补了文档串；依赖用只读金源的只读挂载；任务目录镜像提交 `52202f7a2c98b13f182d24d3091e69e7b93020bd`。主控没有把这两个移植文件与镜像里的来源逐字比对，已请 PR 的核验者比。

**合成 PR**：本分支与 `proof/fm15-alt-basics`（#2593 乙组）、`proof/fm14-small-model-segs`（#2592 乙组）、`proof/fm-w3-pen-state-machine`（本票第一组）合成 PR #2617（分支 `proof/fm-w3-foundation-batch2`，头 `7171ee197302ab0a101903ffd29b2ff4ec73a53e`，基线 `47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295`），已送非作者独立核验。合成时主控把 `AltBasics.lean` 里与主干同题的 `dir_flip_flip` 改成了 `private theorem`，是否要改成引用主干定理由核验者判。

**本票到此的状态**：三组的陈述都已冻结并在第一级证完（第一组有 4 条被内核反例否定后换成带规范化前提的版本）。待办：PR #2617 合入；台账登记（含 `091:34` 字面读法被否定、原始 K 线时钟下的反例）；沿切点换起点的全段节奏读取器（新定义，另走八步）；W3 五张票的阶梯读数汇总。

