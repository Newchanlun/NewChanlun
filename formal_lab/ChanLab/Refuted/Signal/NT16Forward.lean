module

public import ChanLab.Proved.Signal.NT16Forward

/-! # NT-16 正向否证：回看已确认转折不足以推出同报价买信号
在收到第 143 笔时回看第 72 笔（报价时标 71）。见证把“安全”的结构条件加强到
每条后市、每次后来重算都保留，并允许后件自行选择力度；仍没有同来源的三类买点。 -/

@[expose] public section

namespace ChanLab.Signal.NT16Forward

open Chan.Defs.Signal ChanLab.Signal.NT17Reversal

/-- 若每条相容后市在当前或以后能读到这个已见报价的确认跌涨，且点后有严格高价，
是否一定能在决策前缀同一报价读到某个力度的买信号？ -/
def LookbackForcesBuy : Prop :=
  ∀ (ps : List ℚ) (t : Fin ps.length), SourcedSafe ps t →
    ∃ J : StrengthJudge ℚ, BuyAtSource (extract ps) J t.val ps[t.val]

theorem LookbackForcesBuy_refuted : ¬ LookbackForcesBuy := by
  intro claim
  let t : Fin history.length := ⟨71, by decide +kernel⟩
  have safe : SourcedSafe history t := by
    intro x hc _
    obtain ⟨m,always,rise⟩ := readClocks143.1 x hc trivial
    exact ⟨m,⟨history.length,le_rfl,always _ le_rfl⟩,rise⟩
  obtain ⟨J,hit⟩ := claim history t safe
  exact noBuy143 J hit

/-- 即使把前件加强为每条相容后市上同一深度的转折一直保留，能否推出买点？ -/
def PersistentLookbackForcesBuy : Prop :=
  ∀ (ps : List ℚ) (t : Fin ps.length), PersistentlySafe ps t →
    ∃ J : StrengthJudge ℚ, BuyAtSource (extract ps) J t.val ps[t.val]

theorem PersistentLookbackForcesBuy_refuted : ¬ PersistentLookbackForcesBuy := by
  intro claim
  obtain ⟨J,hit⟩ := claim history ⟨71, by decide +kernel⟩ readClocks143.1
  exact noBuy143 J hit

end ChanLab.Signal.NT16Forward
