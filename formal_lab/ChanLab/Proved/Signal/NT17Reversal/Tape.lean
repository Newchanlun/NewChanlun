module

public import Chan.Defs.Dynamics.Divergence
public import ChanLab.Proved.Base.ClosedTicks
public import ChanLab.Proved.Signal.Certifier
public import ChanLab.Proved.Tower.Prefix

/-! # NT-17 的报价带与三个时刻（#2763）
先用 `atTime 71`、`atTime 72`、`atTime 142` 分清价格反转、左块封口和右块封口。
`zig` 的每个摆都来自 `tickBase.build`；末段 141→142 仍活动。 -/

@[expose] public section

namespace ChanLab.Signal.NT17Reversal

open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Tower ChanLab.Signal
set_option maxRecDepth 200000
set_option maxHeartbeats 0

-- 返回各拍的到价，不重复前一组的末价。起拍先到 lo（或 hi），共九摆。
def nine (a b e : ℚ) : List ℚ := [a,b,a,b,a,b,a,b,e]

def body : List ℚ :=
  nine 26 40 30 ++ nine 38 28 36 ++ nine 26 40 29 ++
  [30,26,30,4,27,5,8] ++
  nine 5 10 7 ++ nine 12 6 9 ++ nine 5 10 8

def left : List ℚ := [40] ++ body ++ [28,3,6,3,6,3,6,3,6,2]
def right : List ℚ := (body ++ nine 28 7 11).map (fun p => 42 - min p 39)
def history : List ℚ := left ++ right ++ [32]

/-- 143 个合成有理报价；下标就是时标。严格时间序随带保存，前缀沿用原时标。 -/
def tape : (tickBase (P := ℚ)).Input :=
  ⟨history.zipIdx.map (fun (p,i) => ⟨i,p⟩), by decide +kernel⟩

def base : AltSeq ℚ := ChanLab.Base.closedTickBase tape
abbrev rule := carryNineRule.{0} CarryNineParams.default
abbrev coarseDir := CoarseDirPolicy.firstSegment
abbrev centerPolicy := CenterPolicy.maxExt

/-- 截至时标 i，重新从报价前缀建立已封底座。 -/
def prefixBase (i : Nat) : AltSeq ℚ :=
  ChanLab.Base.closedTickBase ⟨tape.val.take (i+1), tape.property.prefix (List.take_prefix _ _)⟩

/-- 已封摆数，及映回底层坐标的深度 1 确认行。 -/
def atTime (i : Nat) : Nat × Option (List Nat) :=
  let b := prefixBase i
  (b.items.length,(confirmedCuts rule coarseDir b)[1]?)

theorem clockRead : atTime 71 = (70,none) ∧ atTime 72 = (71,some [0,71]) ∧
    atTime 141 = (140,some [0,71]) ∧ atTime 142 = (141,some [0,71,141]) := by decide +kernel

theorem tickRead :
    tape.val.length = 143 ∧ tape.val.map Tick.time = List.range 143 ∧ tape.val.map Tick.price = history ∧
    (∀ q ∈ tape.val, 0 < q.price ∧ (q.time ≠ 71 → 2 < q.price)) ∧
    tape.val.extract 70 73 = [⟨70,6⟩,⟨71,2⟩,⟨72,16⟩] ∧
    base.items.length = 141 ∧ (tickBase.build tape).seq.items.length = 142 ∧
    (∀ q ∈ base.items.zipIdx,
       q.1.source.first = q.2 ∧ q.1.source.last = q.2+1 ∧
       history[q.2]? = some q.1.entry ∧ history[q.2+1]? = some q.1.exit ∧
       q.1.entry = q.1.zigStart ∧ q.1.exit = q.1.zigEnd ∧ q.1.entry ≠ q.1.exit) ∧
    (∀ p ∈ base.items.zip base.items.tail, p.1.zigEnd = p.2.zigStart) := by decide +kernel

def zig : Zigzag ℚ := ⟨base,tickRead.2.2.2.2.2.2.2.2⟩

theorem strictTape : (history.zip history.tail).all (fun x => decide (x.1 ≠ x.2)) = true ∧
    (history.zip history.tail).IsChain (fun x y => (x.1 < x.2) ≠ (y.1 < y.2)) := by decide +kernel

end ChanLab.Signal.NT17Reversal
