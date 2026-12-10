module

public import Chan.Defs.Signal.Points
public import Chan.Defs.Level.CarryNine
public import ChanLab.Proved.Signal.Certifier

/-!
# #2755 中枢极大性：候选账本 A、B（析取式与强制式）、C 的定义

本模块逐字搬运 W5 主控草稿中的候选账本判据，只引用主线与已合入研究库常量，不改写语义。

| 定义 | 草稿出处 | 草稿 SHA-256 前 16 位 |
| :--- | :--- | :--- |
| `canExtA`、`ledgerBound`、`maximalA`、`finMaximalA` | `Scratch/WF2VcandA_kernel.lean` 命名空间 `WF2VcandA` | `fc22d4d6d8f74e95` |
| `canExtendAt`、`departsAt`、`legalA`、`legalB`、`endsWithDeparture`、`legalBx` | `Scratch/WF2V_candB_leave.lean` 命名空间 `WF2VcandB` | `10d446ed2d240b5c` |
| C 账本中枢列 | `Scratch/WF2V_candC_depth1.lean` 命名空间 `WF2VCandC` 的 `greedyMax` | `c2f0278f7e4f0b6d` |

草稿路径前缀为 W5 本机草稿目录 `src/formal_math/`。草稿中的 `greedyMax` 是研究库
`ChanLab.Signal.greedyCenters .maxExt` 的燃料版重写（草稿文档串原话），本模块直接用后者。

草稿只给出单枢判据（带块界参数 `bound`）。账本层读数有两种：
- 账本读法：对 `StageLedger.centers` 中每个中枢，块界取 `ledgerBound`（首个不早于 `z.stop` 的切点，没有则取段数）。
  这是草稿 A 的 `maximalA`；本模块对 B 照此补出 `maximalBx`。
- 完成块读法：对每个完成块 `b` 的中枢，块界取 `b.stop`。这是草稿 A 的 `finMaximalA`；本模块对 B 照此补出 `finMaximalBx`。
完成块读法不约束尾部中枢，账本读法约束全部中枢。两种读法在后续命题中分别陈述。

C 账本的判据：每个完成块的中枢列恰为块内贪心最大延伸列 `greedyCenters .maxExt xs b.first b.stop`
（`isLedgerC`）。研究库认证器 `certifyStage .maxExt` 产出的账本满足它。
-/

namespace ChanLab.Maximality

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal

universe u

@[expose] public section

/-! ### 候选 A（草稿 `WF2VcandA_kernel.lean`） -/

/-- 候选 A：`z` 在块界 `bound` 内还能吸收下一段（为真即违反 A）。照草稿 `WF2VcandA.canExtA`。 -/
def canExtA {P : Type u} [LinearOrder P] (xs : List (Seg P)) (bound : Nat) (z : Center P) : Bool :=
  decide (z.stop < bound) && (xs[z.stop]?.any fun s => decide (z.extendsWith s))

/-- 账本中枢的块界：首个不早于 `z.stop` 的切点，没有则取 `n`。照草稿 `WF2VcandA.ledgerBound`。 -/
def ledgerBound {P : Type u} [LinearOrder P] (marks : List Nat) (n : Nat) (z : Center P) : Nat :=
  (marks.find? (fun j => decide (z.stop ≤ j))).getD n

/-- 账本读法的候选 A。照草稿 `WF2VcandA.maximalA`。 -/
def maximalA {P : Type u} [LinearOrder P] (d : Decomposition P) : Bool :=
  d.ledger.centers.all fun z => !canExtA d.steps (ledgerBound d.marks d.steps.length z) z

/-- 完成块读法的候选 A（块界取 `b.stop`）。照草稿 `WF2VcandA.finMaximalA`。 -/
def finMaximalA {P : Type u} [LinearOrder P] (d : Decomposition P) : Bool :=
  d.ledger.completed.all fun b => b.centers.all fun z => !canExtA d.steps b.stop z

/-! ### 候选 B（草稿 `WF2V_candB_leave.lean`） -/

/-- 草稿 `WF2VcandB.canExtendAt`，与 `canExtA` 逐字相同。 -/
def canExtendAt {P : Type u} [LinearOrder P] (xs : List (Seg P)) (bound : Nat) (z : Center P) : Bool :=
  decide (z.stop < bound) && (xs[z.stop]?.any fun s => decide (z.extendsWith s))

/-- 草稿 `WF2VcandB.departsAt`：中枢后第一段与其后一段在块界内构成三类离开形。 -/
def departsAt {P : Type u} [LinearOrder P] (xs : List (Seg P)) (bound : Nat) (z : Center P) : Bool :=
  decide (z.stop + 1 < bound) &&
  match xs[z.stop]?, xs[z.stop+1]? with
  | some leave, some back =>
      decide (z.thirdBuyEvent leave back) || decide (z.thirdSellEvent leave back)
  | _, _ => false

/-- 草稿 `WF2VcandB.legalA`：候选 A 的单枢判据。 -/
def legalA {P : Type u} [LinearOrder P] (xs : List (Seg P)) (bound : Nat) (z : Center P) : Bool :=
  !canExtendAt xs bound z

/-- 草稿 `WF2VcandB.legalB`：析取式 B。 -/
def legalB {P : Type u} [LinearOrder P] (xs : List (Seg P)) (bound : Nat) (z : Center P) : Bool :=
  !canExtendAt xs bound z || departsAt xs bound z

/-- 草稿 `WF2VcandB.endsWithDeparture`：末覆盖段与其后一段构成三类离开形（离开段至少是成核后第四段）。 -/
def endsWithDeparture {P : Type u} [LinearOrder P] (xs : List (Seg P)) (z : Center P) : Bool :=
  decide (z.start + 3 < z.stop) &&
  match xs[z.stop - 1]?, xs[z.stop]? with
  | some leave, some back =>
      decide (z.thirdBuyEvent leave back) || decide (z.thirdSellEvent leave back)
  | _, _ => false

/-- 草稿 `WF2VcandB.legalBx`：强制式 B，有离开形就必须截在离开段之前。 -/
def legalBx {P : Type u} [LinearOrder P] (xs : List (Seg P)) (bound : Nat) (z : Center P) : Bool :=
  legalB xs bound z && !endsWithDeparture xs z

/-- 账本读法的强制式 B（块界取 `ledgerBound`，与 `maximalA` 同口径）。 -/
def maximalBx {P : Type u} [LinearOrder P] (d : Decomposition P) : Bool :=
  d.ledger.centers.all fun z => legalBx d.steps (ledgerBound d.marks d.steps.length z) z

/-- 完成块读法的强制式 B（块界取 `b.stop`，与 `finMaximalA` 同口径）。 -/
def finMaximalBx {P : Type u} [LinearOrder P] (d : Decomposition P) : Bool :=
  d.ledger.completed.all fun b => b.centers.all fun z => legalBx d.steps b.stop z

/-! ### 候选 C（草稿 `WF2V_candC_depth1.lean`） -/

/-- C 账本：每个完成块的中枢列恰为块内贪心最大延伸列。 -/
def isLedgerC {P : Type u} [LinearOrder P] (d : Decomposition P) : Bool :=
  d.ledger.completed.all fun b =>
    decide (b.centers = ChanLab.Signal.greedyCenters .maxExt d.steps b.first b.stop)

/-! ### 共用记号 -/

/-- 默认九段规则 `R`。 -/
abbrev carryR : BlockRule.{u} := carryNineRule CarryNineParams.default

/-- 常真力度判据：一类点各条件中只剩力度一项可由调用方放松，取常真即得最宽读数。 -/
def trueJudge {P : Type u} [LinearOrder P] : StrengthJudge P := fun _ _ _ _ => true

end

end ChanLab.Maximality
