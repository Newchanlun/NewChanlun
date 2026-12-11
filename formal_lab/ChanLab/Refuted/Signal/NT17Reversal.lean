module

public import ChanLab.Proved.Signal.NT17Reversal

/-! # NT-17：同一坐标的端点充分性被否证
这里的载体是 143 笔有理合成报价的 141 个已封摆，政策为默认九段、`.firstSegment`、`.maxExt`。
`ConfirmedTurnAlwaysSignals_refuted` 用已确认的同级跌转涨；`TrendEndpointAlwaysSignals_refuted`
还保留有向完成块任一端及外给确认尾的读法。两者均只谈这座规范塔上的三个现行信号入口。 -/

@[expose] public section

namespace ChanLab.Signal.NT17Reversal

open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Tower ChanLab.Signal
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- 在这条已封报价折线上，能否选一个力度，使每个确认的同级跌转涨内点都有同坐标信号？ -/
def ConfirmedTurnAlwaysSignals : Prop :=
  ∃ J : StrengthJudge ℚ, ∀ p, ConfirmedDownUpAt p → SignalAt J p

theorem ConfirmedTurnAlwaysSignals_refuted : ¬ ConfirmedTurnAlwaysSignals := by
  rintro ⟨J, h⟩
  obtain ⟨turn, miss, _⟩ := reversalCounterexample J
  exact miss (h 71 turn)

/-- 在同一固定载体和政策上，把确认尾放在 71 之后，能否选力度使每个有向块内端点有信号？ -/
def TrendEndpointAlwaysSignals : Prop :=
  ∃ (J : StrengthJudge ℚ) (endRaw : Nat), 71 < endRaw ∧ TrendEndpointsCovered J endRaw

theorem TrendEndpointAlwaysSignals_refuted : ¬ TrendEndpointAlwaysSignals := by
  rintro ⟨J, endRaw, h, purported⟩
  apply (reversalCounterexample J).2.1
  apply purported 1 0 depthOne adjacent.1 downBlock
  · rw [adjacent.2.1]; simp
  · apply Or.inr; decide +kernel
  · apply Or.inr; decide +kernel
  · decide
  · exact h

end ChanLab.Signal.NT17Reversal
