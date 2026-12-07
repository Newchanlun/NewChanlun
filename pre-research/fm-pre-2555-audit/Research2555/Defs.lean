import Chan.Defs.Signal.Points
import Chan.Defs.Dynamics.Divergence
import Chan.Hypotheses.Dynamics

namespace Research2555

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Limits Chan.Hypotheses

universe u

section DirReaders

variable {P : Type u} [LinearOrder P]

/-- 方向读取器：在给定分解 `d` 的第 `i` 段位置读取方向（无观测或无向时返回 `none`）。 -/
abbrev DirReader (P : Type u) [LinearOrder P] := Decomposition P → Nat → Option Dir

/-- 候选 1（起笔方向）：读取粗化段的 `Seg.dir`（`CoarseDirPolicy.firstSegment`）。 -/
def readOpen : DirReader P :=
  fun d i => d.steps[i]?.map Seg.dir

/-- 候选 2（收笔方向）：读取分解的 `d.closingDir? i`（塔中对应底层块末段方向）。 -/
def readClose : DirReader P :=
  fun d i => d.closingDir? i

/-- 候选 3（净价格方向）：读取段的 `Seg.priceDir?`（严格升为 `some .up`，严格降为 `some .down`，平端为 `none`）。 -/
def readPrice : DirReader P :=
  fun d i => d.steps[i]?.bind Seg.priceDir?

/-- 候选 4（起收一致）：起笔方向与收笔方向同向时返回该方向，否则返回 `none`。 -/
def readOpenClose : DirReader P :=
  fun d i =>
    match readOpen d i, readClose d i with
    | some a, some b => if a == b then some a else none
    | _, _ => none

/-- 候选 5（起价一致）：起笔方向与净价格方向同向时返回该方向，否则返回 `none`。 -/
def readOpenPrice : DirReader P :=
  fun d i =>
    match readOpen d i, readPrice d i with
    | some a, some c => if a == c then some a else none
    | _, _ => none

/-- 候选 6（收价一致）：收笔方向与净价格方向同向时返回该方向，否则返回 `none`。 -/
def readClosePrice : DirReader P :=
  fun d i =>
    match readClose d i, readPrice d i with
    | some b, some c => if b == c then some b else none
    | _, _ => none

/-- 候选 7（三者全一致）：起笔、收笔、净价格方向三者全部同向时返回该方向，否则返回 `none`。 -/
def readAllThree : DirReader P :=
  fun d i =>
    match readOpen d i, readClose d i, readPrice d i with
    | some a, some b, some c => if a == b && b == c then some a else none
    | _, _, _ => none

/-- 对照候选（平端偏多净价方向）：将 `entry ≤ exit` 统一判为 `.up`、`exit < entry` 判为 `.down`，用于演示不满足镜像等变的反例。 -/
def readPriceBiasUp : DirReader P :=
  fun d i =>
    d.steps[i]?.map fun s => if s.exit < s.entry then .down else .up

end DirReaders

section ParameterizedSignals

variable {P : Type _} [LinearOrder P]

/-- 参数化一类买卖点：分别参数化离开段方向读取器 `readLeave` 与连接段方向读取器 `readConn`。
当 `readLeave = readClose` 且 `readConn = readOpen` 时，与主干 `firstPoint` 逐点相等（`firstPointWith_main_eq`）。 -/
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

/-- 仅参数化连接段方向的一类买卖点（离开段固定沿用主干的收笔方向 `readClose`）。 -/
abbrev firstPointConn (readConn : DirReader P) := firstPointWith readClose readConn

/-- 候选 8（连接段不筛方向，对照 K-4 合窗语义）：两枢之间只要存在任一位置 `i` 使 `judge d z i (cut - 1)` 成立即可，不再对单个连接段 `d.steps[i]` 做方向筛选。 -/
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

/-- 参数化一类买卖点在 `(readClose, readOpen)` 下与主干 `firstPoint` 逐点相等。 -/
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

/-- 参数化连接段的三个核心候选与衍生候选。 -/
abbrev firstPoint_open (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :=
  firstPointConn readOpen d j s c
abbrev firstPoint_close (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :=
  firstPointConn readClose d j s c
abbrev firstPoint_price (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :=
  firstPointConn readPrice d j s c
abbrev firstPoint_openClose (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :=
  firstPointConn readOpenClose d j s c
abbrev firstPoint_openPrice (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :=
  firstPointConn readOpenPrice d j s c
abbrev firstPoint_closePrice (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :=
  firstPointConn readClosePrice d j s c
abbrev firstPoint_allThree (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :=
  firstPointConn readAllThree d j s c
abbrev firstPoint_noConnDir (d : Decomposition P) (j : StrengthJudge P) (s : Dir) (c : Nat) :=
  firstPointNoConnDir readClose d j s c

/-- 参数化中枢震荡买卖点：仅将主干 `oscillationPoint` 对触边段 `a.dir = side.flip` 的读取替换为参数 `readTouch`。 -/
def oscillationPointWith (readTouch : DirReader P)
    (d : Decomposition P) (side : Dir) (cut : Nat) : Bool :=
  decide (0 < cut ∧ phaseAt d cut = some .oscillation) &&
    match d.recent d.origin cut, d.steps[cut - 1]?, d.prices? (cut - 1) with
    | some z, some a, some (_, p) =>
      decide (readTouch d (cut - 1) = some side.flip ∧ z.extendsWith a) &&
        !ahead side p (edge side.flip z.core)
    | _, _, _ => false

/-- 参数化中枢震荡买卖点在 `readOpen` 下与主干 `oscillationPoint` 逐点相等。 -/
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

/-- 参数化触边段的三个核心候选与衍生候选。 -/
abbrev oscillationPoint_open (d : Decomposition P) (s : Dir) (c : Nat) :=
  oscillationPointWith readOpen d s c
abbrev oscillationPoint_close (d : Decomposition P) (s : Dir) (c : Nat) :=
  oscillationPointWith readClose d s c
abbrev oscillationPoint_price (d : Decomposition P) (s : Dir) (c : Nat) :=
  oscillationPointWith readPrice d s c
abbrev oscillationPoint_openClose (d : Decomposition P) (s : Dir) (c : Nat) :=
  oscillationPointWith readOpenClose d s c
abbrev oscillationPoint_openPrice (d : Decomposition P) (s : Dir) (c : Nat) :=
  oscillationPointWith readOpenPrice d s c
abbrev oscillationPoint_closePrice (d : Decomposition P) (s : Dir) (c : Nat) :=
  oscillationPointWith readClosePrice d s c
abbrev oscillationPoint_allThree (d : Decomposition P) (s : Dir) (c : Nat) :=
  oscillationPointWith readAllThree d s c

/-- 参数化确认版中枢震荡买点（同时参数化触边段读取器 `readTouch` 与后继反转段读取器 `readNext`）。 -/
def confirmedOscBuyWith (readTouch readNext : DirReader P)
    (d : Decomposition P) (cut : Nat) : Bool :=
  oscillationPointWith readTouch d .up cut && decide (readNext d cut = some .up)

/-- 参数化确认版中枢震荡卖点。 -/
def confirmedOscSellWith (readTouch readNext : DirReader P)
    (d : Decomposition P) (cut : Nat) : Bool :=
  oscillationPointWith readTouch d .down cut && decide (readNext d cut = some .down)

theorem confirmedOscBuyWith_main_eq (d : Decomposition P) (cut : Nat) :
    confirmedOscBuyWith readOpen readOpen d cut = isConfirmedOscillationBuy d cut := by
  unfold confirmedOscBuyWith isConfirmedOscillationBuy isOscillationBuy
  rw [oscillationPointWith_main_eq]
  congr 1
  unfold readOpen
  cases d.steps[cut]? with
  | none => rfl
  | some s => cases hs : s.dir <;> simp [hs]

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

/-- 参数化 `LivenessHyp`：将段方向判定 `s.dir = side` 替换为参数 `readDir d i = some side`，
同时可选择保留或省略对原始路径端点的严格不等约束 `requirePathStrict`。 -/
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

/-- `LivenessHypWith readOpen true` 与主干 `LivenessHyp` 逻辑等价。 -/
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

/-- `LivenessHyp` 四个主要候选：起笔+路径严不等（主干）、收笔+路径严不等、仅净价（与历史绑定时等价于路径严不等）、三者全一致+路径严不等。 -/
abbrev LivenessHyp_open := LivenessHypWith readOpen true
abbrev LivenessHyp_close := LivenessHypWith readClose true
abbrev LivenessHyp_price := LivenessHypWith readPrice false
abbrev LivenessHyp_allThree := LivenessHypWith readAllThree true

end LivenessCandidates

#print axioms firstPointWith_main_eq
#print axioms oscillationPointWith_main_eq
#print axioms confirmedOscBuyWith_main_eq
#print axioms confirmedOscSellWith_main_eq
#print axioms livenessHypWith_main_iff

end Research2555
