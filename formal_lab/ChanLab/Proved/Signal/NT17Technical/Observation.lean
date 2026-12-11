module

public import ChanLab.Proved.Signal.NT17Technical.Tape
public import ChanLab.Proved.Signal.NT16Forward.Ledger

/-! # 同一底段界的反转和信号：起点变化不重编号，层内界通过所取规范塔映回底座。 -/
@[expose] public section
namespace ChanLab.Signal.NT17Technical
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open NT17Reversal (rule coarseDir centerPolicy)

abbrev book (b : AltSeq ℚ) (m o : Nat) := decompAtDepth? centerPolicy rule coarseDir m o b
def cutAt (b : AltSeq ℚ) (m k : Nat) : Option Nat :=
  (canonicalTower? rule coarseDir b).bind (NT16Forward.rawAt · m k)

/-- 两个相邻的同级完成块在 p 由跌转涨，两块尾均已确认。 -/
def turnAt (b : AltSeq ℚ) (p : Nat) : Prop := ∃ m, NT16Forward.TurnAt b m p

/-- 所有实际层、所有成功起点、两个方向；必须在映回 p 的切点命中正式三个入口之一。 -/
def hasSignal (b : AltSeq ℚ) (J : StrengthJudge ℚ) (p : Nat) : Prop :=
  ∃ (m o k : Nat) (d : Decomposition ℚ) (s : Dir), book b m o = some d ∧ cutAt b m k = some p ∧
    (firstPoint d J s k = true ∨ (secondStrength? d J s k).isSome = true ∨ thirdPoint d s k = true)

/-- 在同一张正深度认证账上读取三卖与三买，而非以底层类三代替。 -/
def thirdControls (b : AltSeq ℚ) : Prop :=
  ∃ d, book b 1 0 = some d ∧ cutAt b 1 6 = some 52 ∧ isThirdSell d 6 = true ∧
    cutAt b 1 14 = some 123 ∧ isThirdBuy d 14 = true

end ChanLab.Signal.NT17Technical
