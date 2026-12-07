module

public import Chan.Defs.Signal.Points
public import Chan.Hypotheses.Dynamics

/-!
# 方向读取候选定义、主干等价与 C8 和 C9 关系（#2555，Refs #2570）

本模块收纳票 #2555 研究稿 `Defs.lean` 与独审补证 `Probe.lean`、`Domain.lean` 中，
被一般性定理陈述直接依赖的带参数方向读取候选定义，以及主干等价和 C9 与 C8 关系定理。
本模块不修改 `Chan/Defs/` 下任何受锁声明；下列候选定义均为 #2555 留档的未落地候选读法，
仅用于研究对照与定理陈述，不构成主干现行定义：

1. 七个单段方向读取器（`Chan.Proofs.DirectionReadersDefs.readOpen`、
   `Chan.Proofs.DirectionReadersDefs.readClose`、
   `Chan.Proofs.DirectionReadersDefs.readPrice`、
   `Chan.Proofs.DirectionReadersDefs.readOpenClose`、
   `Chan.Proofs.DirectionReadersDefs.readOpenPrice`、
   `Chan.Proofs.DirectionReadersDefs.readClosePrice`、
   `Chan.Proofs.DirectionReadersDefs.readAllThree`），
   分别对应 C1 至 C7。
2. 参数化一类买卖点 `Chan.Proofs.DirectionReadersDefs.firstPointWith`、
   连接段不设方向门的 C8（`Chan.Proofs.DirectionReadersDefs.firstPointNoConnDir` 及简写
   `Chan.Proofs.DirectionReadersDefs.firstPoint_noConnDir`）以及连接窗整段净方向门 C9
   （`Chan.Proofs.DirectionReadersDefs.net` 与 `Chan.Proofs.DirectionReadersDefs.c9`）。
   主干现行声明为 `Chan.Defs.Signal.firstPoint`；取所列读取器组合（离开段 `readClose`、连接段
   `readOpen`）时，与主干逐点相等（给出充分条件，不主张唯一性；见 `Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq`）。
3. 参数化中枢震荡买卖点 `Chan.Proofs.DirectionReadersDefs.oscillationPointWith`
   （含简写 `Chan.Proofs.DirectionReadersDefs.oscillationPoint_open` 与
   `Chan.Proofs.DirectionReadersDefs.oscillationPoint_close`）与确认版
   `Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith`、
   `Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith`。
   主干现行声明分别为 `Chan.Defs.Signal.oscillationPoint`、
   `Chan.Defs.Signal.isConfirmedOscillationBuy` 与 `Chan.Defs.Signal.isConfirmedOscillationSell`；
   取所列读取器组合（`readOpen` 或 `(readOpen, readOpen)`）时，与主干逐点相等（给出充分条件，不主张唯一性；见
   `Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq`、
   `Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith_main_eq`、
   `Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith_main_eq`）。
4. 参数化活性假设 `Chan.Proofs.DirectionReadersDefs.LivenessHypWith`。
   主干现行声明为 `Chan.Hypotheses.LivenessHyp`；取所列读取器组合 `(readOpen, true)` 时，与主干逻辑等价
   （给出充分条件，不主张唯一性；见 `Chan.Proofs.DirectionReadersDefs.livenessHypWith_main_iff`）。
5. C9 与 C8 的关系：`Chan.Proofs.DirectionReadersDefs.c9_implies_c8` 证明在 `P : Type` 线性序、任意分解与力度判定下
   C9 为真蕴含 C8 为真；`Chan.Proofs.DirectionReadersDefs.c9_eq_c8` 证明当每个完成块末双枢满足整窗净方向
   与离开段收笔方向一致时，C9 与 C8 同真值。

口径说明（依 #2555 结论）：三个读取点均不改受锁定义。离开段保留收笔是 #2320 裁定四的既有裁定；
连接段（C1 至 C9）与触边段（C1 至 C7）原文未定，并列登记，主干保持现行。
取所列读取器组合时，与主干逐点相等（活性假设为逻辑等价）。五条定理给出充分条件，不主张唯一性。
仅由见证使用的候选简写与平端偏多对照读法置入 `ChanTest.Fm2555StructureWitnesses`。
-/

@[expose] public section

namespace Chan.Proofs.DirectionReadersDefs

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Limits Chan.Hypotheses

universe u

section DirReaders

variable {P : Type u} [LinearOrder P]

/-- #2555 未落地候选读法接口：接口返回 `Option Dir`，具体读取器决定何时返回 `none`，类型本身不约束界外读数。 -/
abbrev DirReader (P : Type u) [LinearOrder P] := Decomposition P → Nat → Option Dir

/-- #2555 未落地候选 C1（起笔方向）：读取粗化段的 `Chan.Defs.Alt.Seg.dir`
（主干 `Chan.Defs.Signal.firstPoint` 连接段、`Chan.Defs.Signal.oscillationPoint` 触边段及确认版后继段的现行读法）。 -/
def readOpen : DirReader P :=
  fun d i => d.steps[i]?.map Seg.dir

/-- #2555 未落地候选 C2（收笔方向）：读取分解的 `Chan.Defs.Signal.Decomposition.closingDir?`
（主干 `Chan.Defs.Signal.firstPoint` 离开段的现行读法，对应 #2320 裁定四既有裁定）。 -/
def readClose : DirReader P :=
  fun d i => d.closingDir? i

/-- #2555 未落地候选 C3（净价格方向）：读取段的 `Chan.Defs.Alt.Seg.priceDir?`（平端为 `none`）。
与现行信号的关系见本模块头五条主干组合定理；此候选本身不据此等同于主干。 -/
def readPrice : DirReader P :=
  fun d i => d.steps[i]?.bind Seg.priceDir?

/-- #2555 未落地候选 C4（起收一致）：起笔方向与收笔方向同向时返回该方向，否则返回 `none`。
与现行信号的关系见本模块头五条主干组合定理；此候选本身不据此等同于主干。 -/
def readOpenClose : DirReader P :=
  fun d i =>
    match readOpen d i, readClose d i with
    | some a, some b => if a == b then some a else none
    | _, _ => none

/-- #2555 未落地候选 C5（起价一致）：起笔方向与净价格方向同向时返回该方向，否则返回 `none`。
与现行信号的关系见本模块头五条主干组合定理；此候选本身不据此等同于主干。 -/
def readOpenPrice : DirReader P :=
  fun d i =>
    match readOpen d i, readPrice d i with
    | some a, some c => if a == c then some a else none
    | _, _ => none

/-- #2555 未落地候选 C6（收价一致）：收笔方向与净价格方向同向时返回该方向，否则返回 `none`。
与现行信号的关系见本模块头五条主干组合定理；此候选本身不据此等同于主干。 -/
def readClosePrice : DirReader P :=
  fun d i =>
    match readClose d i, readPrice d i with
    | some b, some c => if b == c then some b else none
    | _, _ => none

/-- #2555 未落地候选 C7（三者全一致）：起笔、收笔与净价格方向全部同向时返回该方向，否则返回 `none`。
与现行信号的关系见本模块头五条主干组合定理；此候选本身不据此等同于主干。 -/
def readAllThree : DirReader P :=
  fun d i =>
    match readOpen d i, readClose d i, readPrice d i with
    | some a, some b, some c => if a == b && b == c then some a else none
    | _, _, _ => none

end DirReaders

section ParameterizedSignals

variable {P : Type u} [LinearOrder P]

/-- #2555 未落地候选参数化一类买卖点：分别参数化离开段方向读取器 `readLeave` 与连接段方向读取器 `readConn`。
主干现行声明为 `Chan.Defs.Signal.firstPoint`；取所列读取器组合 `(readClose, readOpen)` 时，与主干逐点相等
（给出充分条件，不主张唯一性），见 `Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq`。连接段读法原文未定，并列登记。 -/
def firstPointWith (readLeave readConn : DirReader P)
    (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) : Bool :=
  let trend := match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend
  decide (cut = d.origin ∧ phaseAt d cut = some .transition) &&
    d.ledger.completed.any fun b => decide (b.stop = cut ∧ classifyTrend b = some trend) &&
      match b.centers.reverse, readLeave d (cut - 1), d.prices? (cut - 1) with
      | z :: prev :: _, some closing, some (_, lastPrice) =>
        decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
          firstExit z side.flip lastPrice &&
          (List.range (z.start - prev.stop)).any fun n =>
            let i := prev.stop + n
            (d.steps[i]?).any fun _ =>
              decide (readConn d i = some closing) && judge d z i (cut - 1)
      | _, _, _ => false

/-- #2555 未落地候选 C8（连接段不设方向门）：C8 保留选定的离开读取器，不要求连接段方向，
只要求窗内有实段通过力度判定；离开取收笔时，相对主干只去掉连接方向门。
主干现行声明为 `Chan.Defs.Signal.firstPoint`；连接段方向对象原文未定，并列登记。 -/
def firstPointNoConnDir (readLeave : DirReader P)
    (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) : Bool :=
  let trend := match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend
  decide (cut = d.origin ∧ phaseAt d cut = some .transition) &&
    d.ledger.completed.any fun b => decide (b.stop = cut ∧ classifyTrend b = some trend) &&
      match b.centers.reverse, readLeave d (cut - 1), d.prices? (cut - 1) with
      | z :: prev :: _, some closing, some (_, lastPrice) =>
        decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
          firstExit z side.flip lastPrice &&
          (List.range (z.start - prev.stop)).any fun n =>
            let i := prev.stop + n
            (d.steps[i]?).any fun _ => judge d z i (cut - 1)
      | _, _, _ => false

/-- #2555 未落地候选 C8 离开段取收笔简写：主干现行声明为 `Chan.Defs.Signal.firstPoint`，
与 C9 的关系见 `Chan.Proofs.DirectionReadersDefs.c9_implies_c8` 与 `Chan.Proofs.DirectionReadersDefs.c9_eq_c8`。 -/
abbrev firstPoint_noConnDir (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :=
  firstPointNoConnDir readClose d j s c

/-- 来源研究稿 `Research2555/Defs.lean`（`firstPointWith_main_eq`）。
在给定主干组合 `(readClose, readOpen)` 下，`Chan.Proofs.DirectionReadersDefs.firstPointWith`
与主干 `Chan.Defs.Signal.firstPoint` 逐点相等。 -/
theorem firstPointWith_main_eq (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) :
    firstPointWith readClose readOpen d judge side cut = firstPoint d judge side cut := by
  unfold firstPointWith firstPoint readClose readOpen
  dsimp only
  congr 1
  apply congrArg (List.any d.ledger.completed)
  funext b
  congr 1
  cases b.centers.reverse with
  | nil => rfl
  | cons z rest =>
    cases rest with
    | nil => rfl
    | cons prev rest2 =>
      cases d.closingDir? (cut - 1) with
      | none => rfl
      | some closing =>
        cases d.prices? (cut - 1) with
        | none => rfl
        | some pr =>
          rcases pr with ⟨fst, lastPrice⟩
          dsimp only
          congr 1
          apply congrArg (List.any (List.range (z.start - prev.stop)))
          funext n
          cases hget : d.steps[prev.stop + n]? with
          | none => rfl
          | some conn => simp

/-- #2555 未落地候选参数化中枢震荡买卖点：仅将主干 `Chan.Defs.Signal.oscillationPoint` 对触边段方向的读取
替换为参数 `readTouch`。取 `readTouch = readOpen` 时，与主干逐点相等（给出充分条件，不主张唯一性），
见 `Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq`。触边段读法原文未定，并列登记。 -/
def oscillationPointWith (readTouch : DirReader P)
    (d : Decomposition P) (side : Dir) (cut : Nat) : Bool :=
  decide (0 < cut ∧ phaseAt d cut = some .oscillation) &&
    match d.recent d.origin cut, d.steps[cut - 1]?, d.prices? (cut - 1) with
    | some z, some a, some (_, p) =>
      decide (readTouch d (cut - 1) = some side.flip ∧ z.extendsWith a) &&
        !ahead side p (edge side.flip z.core)
    | _, _, _ => false

/-- 来源研究稿 `Research2555/Defs.lean`（`oscillationPointWith_main_eq`）。
在给定主干读法 `readOpen` 下，`Chan.Proofs.DirectionReadersDefs.oscillationPointWith`
与主干 `Chan.Defs.Signal.oscillationPoint` 逐点相等。 -/
theorem oscillationPointWith_main_eq (d : Decomposition P) (side : Dir) (cut : Nat) :
    oscillationPointWith readOpen d side cut = oscillationPoint d side cut := by
  unfold oscillationPointWith oscillationPoint readOpen
  congr 1
  cases d.recent d.origin cut with
  | none => rfl
  | some z =>
    cases hget : d.steps[cut - 1]? with
    | none => rfl
    | some a =>
      cases d.prices? (cut - 1) with
      | none => rfl
      | some pr => simp

/-- #2555 未落地候选简写（触边段起笔，等价于主干 `Chan.Defs.Signal.oscillationPoint`，
见 `Chan.Proofs.DirectionReadersDefs.oscillationPointWith_main_eq`）。 -/
abbrev oscillationPoint_open (d : Decomposition P) (s : Dir) (c : Nat) :=
  oscillationPointWith readOpen d s c

/-- #2555 未落地候选简写（触边段收笔；主干现行声明为 `Chan.Defs.Signal.oscillationPoint`，
触边段读法原文未定，并列登记）。 -/
abbrev oscillationPoint_close (d : Decomposition P) (s : Dir) (c : Nat) :=
  oscillationPointWith readClose d s c

/-- #2555 未落地候选参数化确认版中枢震荡买点：同时参数化触边段读取器 `readTouch` 与后继段读取器 `readNext`。
主干现行声明为 `Chan.Defs.Signal.isConfirmedOscillationBuy`；取所列读取器组合 `(readOpen, readOpen)` 时，
与主干逐点相等（给出充分条件，不主张唯一性），见 `Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith_main_eq`。 -/
def confirmedOscBuyWith (readTouch readNext : DirReader P)
    (d : Decomposition P) (cut : Nat) : Bool :=
  oscillationPointWith readTouch d .up cut && decide (readNext d cut = some .up)

/-- #2555 未落地候选参数化确认版中枢震荡卖点：同时参数化触边段读取器 `readTouch` 与后继段读取器 `readNext`。
主干现行声明为 `Chan.Defs.Signal.isConfirmedOscillationSell`；取所列读取器组合 `(readOpen, readOpen)` 时，
与主干逐点相等（给出充分条件，不主张唯一性），见 `Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith_main_eq`。 -/
def confirmedOscSellWith (readTouch readNext : DirReader P)
    (d : Decomposition P) (cut : Nat) : Bool :=
  oscillationPointWith readTouch d .down cut && decide (readNext d cut = some .down)

/-- 来源研究稿 `Research2555/Defs.lean`（`confirmedOscBuyWith_main_eq`）。
在给定主干组合 `(readOpen, readOpen)` 下，`Chan.Proofs.DirectionReadersDefs.confirmedOscBuyWith`
与主干 `Chan.Defs.Signal.isConfirmedOscillationBuy` 逐点相等。 -/
theorem confirmedOscBuyWith_main_eq (d : Decomposition P) (cut : Nat) :
    confirmedOscBuyWith readOpen readOpen d cut = isConfirmedOscillationBuy d cut := by
  unfold confirmedOscBuyWith isConfirmedOscillationBuy isOscillationBuy
  rw [oscillationPointWith_main_eq]
  congr 1
  unfold readOpen
  cases d.steps[cut]? with
  | none => rfl
  | some s => cases hs : s.dir <;> simp [hs]

/-- 来源研究稿 `Research2555/Defs.lean`（`confirmedOscSellWith_main_eq`）。
在给定主干组合 `(readOpen, readOpen)` 下，`Chan.Proofs.DirectionReadersDefs.confirmedOscSellWith`
与主干 `Chan.Defs.Signal.isConfirmedOscillationSell` 逐点相等。 -/
theorem confirmedOscSellWith_main_eq (d : Decomposition P) (cut : Nat) :
    confirmedOscSellWith readOpen readOpen d cut = isConfirmedOscillationSell d cut := by
  unfold confirmedOscSellWith isConfirmedOscillationSell isOscillationSell
  rw [oscillationPointWith_main_eq]
  congr 1
  unfold readOpen
  cases d.steps[cut]? with
  | none => rfl
  | some s => cases hs : s.dir <;> simp [hs]

end ParameterizedSignals

section LivenessCandidates

/-- #2555 未落地候选参数化活性假设：将 `Chan.Hypotheses.LivenessHyp` 中的段方向判定替换为
`readDir d i.val = some side`，并以 `requirePathStrict` 控制是否保留原始路径端点的严格不等约束。
取所列读取器组合 `(readOpen, true)` 时，与主干 `Chan.Hypotheses.LivenessHyp` 逻辑等价
（给出充分条件，不主张唯一性），见 `Chan.Proofs.DirectionReadersDefs.livenessHypWith_main_iff`。 -/
def LivenessHypWith (readDir : DirReader Rat) (requirePathStrict : Bool)
    (rule : BlockRule.{0}) (readStage : StageReader Rat rule)
    (depth bound : Nat) (x : InfPath Rat) : Prop :=
  ∀ (since : Nat) (side : Dir), ∃ t, t ≤ since + bound ∧
    let d := (readStage depth (prefixOf x (t + 1))).val
    ∃ (i : Fin d.steps.length),
      let s := d.steps[i.val]
      since ≤ s.source.first ∧ s.source.last ≤ t ∧
      readDir d i.val = some side ∧
      (requirePathStrict = true →
        match side with
        | .up => x s.source.first < x s.source.last
        | .down => x s.source.last < x s.source.first)

/-- 来源研究稿 `Research2555/Defs.lean`（`livenessHypWith_main_iff`）。
在给定主干组合 `(readOpen, true)` 下，`Chan.Proofs.DirectionReadersDefs.LivenessHypWith`
与主干 `Chan.Hypotheses.LivenessHyp` 逻辑等价。 -/
theorem livenessHypWith_main_iff (rule : BlockRule.{0}) (readStage : StageReader Rat rule)
    (depth bound : Nat) (x : InfPath Rat) :
    LivenessHypWith readOpen true rule readStage depth bound x ↔
      LivenessHyp rule readStage depth bound x := by
  constructor
  · intro h since side
    obtain ⟨t, htb, i, h1, h2, hdir, hstrict⟩ := h since side
    refine ⟨t, htb, (readStage depth (prefixOf x (t + 1))).val.steps[i.val],
      List.getElem_mem i.isLt, h1, h2, ?_, hstrict rfl⟩
    unfold readOpen at hdir
    rw [List.getElem?_eq_getElem i.isLt] at hdir
    simp only [Option.map_some, Option.some.injEq] at hdir
    exact hdir
  · intro h since side
    obtain ⟨t, htb, s, hmem, h1, h2, hdir, hstrict⟩ := h since side
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨t, htb, ⟨idx, hidx⟩, hget ▸ h1, hget ▸ h2, ?_, fun _ => hget ▸ hstrict⟩
    unfold readOpen
    rw [List.getElem?_eq_getElem hidx]
    simp [hget, hdir]

end LivenessCandidates

section CandidateC9

variable {P : Type} [LinearOrder P]

/-- #2555 独审补充的未落地候选辅助读数（原名 `Audit2555.net`）：
取区间 `[start, stop)` 首段 `Seg.entry` 与末段 `Seg.exit` 的严格比较净方向，平端或空区间返回 `none`。
供 `Chan.Proofs.DirectionReadersDefs.c9` 读取连接窗整段净方向；不改主干 `Chan.Defs.Signal.firstPoint`。 -/
def net (d : Decomposition P) (start stop : Nat) : Option Dir := do
  guard (start < stop)
  let a ← d.steps[start]?
  let b ← d.steps[stop - 1]?
  if a.entry < b.exit then some .up else if b.exit < a.entry then some .down else none

/-- #2555 独审补充的未落地候选 C9（原名 `Audit2555.c9`）：
在 `Chan.Proofs.DirectionReadersDefs.firstPoint_noConnDir`（C8）的全部条件之上，
额外要求末两枢之间的整段连接窗 `[prev.stop, z.start)` 的净方向 `net d prev.stop z.start`
等于离开段收笔方向 `closing`（平端拒绝）。
主干现行声明为 `Chan.Defs.Signal.firstPoint`；连接段方向对象原文未定，C8 与 C9 并列登记。
与 C8 的蕴含及一致域见 `Chan.Proofs.DirectionReadersDefs.c9_implies_c8` 与
`Chan.Proofs.DirectionReadersDefs.c9_eq_c8`。 -/
def c9 (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) : Bool :=
  let trend := match side with | .up => TrendKind.downtrend | .down => TrendKind.uptrend
  decide (cut = d.origin ∧ phaseAt d cut = some .transition) &&
    d.ledger.completed.any fun b => decide (b.stop = cut ∧ classifyTrend b = some trend) &&
      match b.centers.reverse, readClose d (cut - 1), d.prices? (cut - 1) with
      | z :: prev :: _, some closing, some (_, p) =>
        decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
          firstExit z side.flip p && decide (net d prev.stop z.start = some closing) &&
          (List.range (z.start - prev.stop)).any fun n =>
            let i := prev.stop + n
            (d.steps[i]?).any fun _ => judge d z i (cut - 1)
      | _, _, _ => false

/-- 来源独审补证 `Domain.lean`（`Audit2555.Domain.c9ImpliesC8`）。
对任意 `P : Type` 的线性序、分解 `d`、力度判定 `j`、买卖侧 `s` 与切点 `c`，
`c9 d j s c = true` 蕴含 `firstPoint_noConnDir d j s c = true`（保留同一完成块及力度见证）。 -/
theorem c9_implies_c8 (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat)
    (yes : c9 d j s c = true) : firstPoint_noConnDir d j s c = true := by
  unfold c9 at yes
  unfold firstPoint_noConnDir firstPointNoConnDir
  dsimp only at *
  obtain ⟨hp, hw⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨b, hb, hh⟩ := List.any_eq_true.mp hw
  obtain ⟨hf, ha⟩ := Bool.and_eq_true_iff.mp hh
  refine Bool.and_eq_true_iff.mpr ⟨hp, List.any_eq_true.mpr ⟨b, hb, Bool.and_eq_true_iff.mpr ⟨hf, ?_⟩⟩⟩
  split at ha <;> simp_all [Bool.and_eq_true]

/-- 来源独审补证 `Domain.lean`（`Audit2555.Domain.c9EqC8`）。
若 `d.ledger.completed` 中每个具备末双枢 `z :: p :: rest` 的完成块在 `readClose d (c - 1) = some cl`
时均满足整窗净方向 `net d p.stop z.start = some cl`，则 `c9 d j s c = firstPoint_noConnDir d j s c`。 -/
theorem c9_eq_c8 (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat)
    (align : ∀ b ∈ d.ledger.completed, ∀ z p rest cl,
      b.centers.reverse = z :: p :: rest → readClose d (c - 1) = some cl → net d p.stop z.start = some cl) :
    c9 d j s c = firstPoint_noConnDir d j s c := by
  cases h : firstPoint_noConnDir d j s c with
  | false =>
    cases hx : c9 d j s c with
    | false => rfl
    | true => exact False.elim (by simpa [h] using c9_implies_c8 d j s c hx)
  | true =>
    unfold c9
    unfold firstPoint_noConnDir firstPointNoConnDir at h
    dsimp only at *
    obtain ⟨hp, hw⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨b, hb, hh⟩ := List.any_eq_true.mp hw
    obtain ⟨hf, ha⟩ := Bool.and_eq_true_iff.mp hh
    refine Bool.and_eq_true_iff.mpr ⟨hp, List.any_eq_true.mpr ⟨b, hb, Bool.and_eq_true_iff.mpr ⟨hf, ?_⟩⟩⟩
    split at ha
    · rename_i z prev rest closing _ ex hes hcl hprice
      have hn := align b hb z prev rest closing hes hcl
      simp_all [Bool.and_eq_true]
    · contradiction

end CandidateC9

end Chan.Proofs.DirectionReadersDefs
