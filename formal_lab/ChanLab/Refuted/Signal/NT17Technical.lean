module

public import ChanLab.Proved.Signal.NT17Technical

/-! # NT-17：换力度能否让每个已确认跌转涨都有同段界信号？ -/
@[expose] public section
namespace ChanLab.Signal.NT17Technical
open Chan.Defs.Signal

/-- 在这条原 K 带的正式已终止技术段上，某一力度能否覆盖终局规范塔的每个确认反转？ -/
def ConfirmedTurnAlwaysSignals : Prop :=
  ∃ J : StrengthJudge ℚ, ∀ p, turnAt (closed quotes) p → hasSignal (closed quotes) J p

theorem ConfirmedTurnAlwaysSignals_refuted : ¬ ConfirmedTurnAlwaysSignals := by
  rintro ⟨J,cover⟩
  obtain ⟨turn,miss,_⟩ := parsedWithControls J
  exact miss (cover 71 turn)

end ChanLab.Signal.NT17Technical
