module

public import ChanLab.Proved.Fin.FundPriceExit.Controls

/-! # Fund G11：首触启动卖单，能否守界要看实际回款
公开入口同时给出持续卖单的回执、逐路径的毛亏判据，以及对触价、首片成交、逐片价格和后市保证的四个否证。 -/

@[expose] public section

namespace ChanLab.Fin.FundPriceExit
open FundFills Controls

/-- 固定买入价 p 和风险授权：只要触发并最终清仓，毛亏就有 N(p−G) 上界？ -/
def TouchCapsLoss : Prop :=
  ∀ (pos : Position) (a : Permit) (ts : List Quote) (p loss : ℚ),
    a.owner = pos.name → 0 < a.trigger → a.trigger < p →
    pos.purchase.account.bought = pos.purchase.account.shares * p →
    let r := execute unitVenue pos (some a) ts
    r.touch.isSome → realized? r = some loss → loss ≤ pos.purchase.account.shares * (p - a.trigger)

theorem TouchCapsLoss_refuted : ¬ TouchCapsLoss := by
  intro claim
  exact (by decide +kernel : ¬ ((18:ℚ) ≤ (position 1).purchase.account.shares * (110-(auth 0).trigger)))
    (claim (position 1) (auth 0) gap 110 18 rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- 加强前提：开在 G 上方，下一拍恰报 G 且实际卖出正量，最终卖清。这样就够了吗？ -/
def FirstFillAtTriggerCapsLoss : Prop :=
  ∀ (pos : Position) (a : Permit) (opening hit : Quote) (later : List Quote) (p loss : ℚ),
    a.owner = pos.name → 0 < a.trigger → a.trigger < p →
    pos.purchase.account.bought = pos.purchase.account.shares * p →
    a.trigger < opening.px → hit.px = a.trigger →
    let r := execute unitVenue pos (some a) (opening :: hit :: later)
    (∃ m, r.sales.rows.head? = some m ∧ 0 < m.qty ∧ m.quote = hit) →
    realized? r = some loss → loss ≤ pos.purchase.account.shares * (p - a.trigger)

theorem FirstFillAtTriggerCapsLoss_refuted : ¬ FirstFillAtTriggerCapsLoss := by
  intro claim
  have bound := claim (position 2) (auth 0) ⟨102,2⟩ ⟨100,1⟩ [⟨90,2⟩] 110 30 rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    ⟨_,rfl,by decide +kernel,rfl⟩ (by decide +kernel)
  exact (by decide +kernel : ¬ ((30:ℚ) ≤ (position 2).purchase.account.shares * (110-(auth 0).trigger))) bound

/-- 整仓守界是否反过来要求每个正量成交片都不低于 G？ -/
def KeptRequiresEachFill : Prop :=
  ∀ (pos : Position) (a : Permit) (ts : List Quote) (p : ℚ),
    a.owner = pos.name → 0 < a.trigger → a.trigger < p →
    pos.purchase.account.bought = pos.purchase.account.shares * p →
    let r := execute unitVenue pos (some a) ts
    Kept p a.trigger r → ∀ m ∈ r.sales.rows, 0 < m.qty → a.trigger ≤ m.quote.px

theorem KeptRequiresEachFill_refuted : ¬ KeptRequiresEachFill := by
  intro claim
  let r := run 2 0 offset
  let m := r.sales.rows[2]'(by decide +kernel)
  have floor := claim (position 2) (auth 0) offset 110 rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ⟨20, by decide +kernel, by decide +kernel⟩
    m (List.getElem_mem ..) (by decide +kernel)
  exact (by decide +kernel : ¬ ((auth 0).trigger ≤ m.quote.px)) floor

/-- 已锁 G 的同一许可：给定可行后市，其中有一条守界，就能保证每条都守界？ -/
def PossibleGuaranteesAll : Prop :=
  ∀ (pos : Position) (a : Permit) (p : ℚ) (E : List Quote → Prop),
    a.owner = pos.name → a.sellLimit = a.trigger → Valid pos.purchase.account →
    0 < pos.purchase.account.shares → pos.purchase.account.bought = pos.purchase.account.shares * p →
    0 < a.trigger → a.trigger < p →
    (∃ ts, E ts ∧ Kept p a.trigger (execute unitVenue pos (some a) ts)) →
    ∀ ts, E ts → Kept p a.trigger (execute unitVenue pos (some a) ts)

theorem PossibleGuaranteesAll_refuted : ¬ PossibleGuaranteesAll := by
  intro claim
  let E (ts : List Quote) := ts = noGap 2 ∨ ts = noGap 1
  have all := claim (position 2) (auth 100) 110 E rfl rfl (by unfold Valid; decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨noGap 2, Or.inl rfl, 20, by decide +kernel, by decide +kernel⟩
  obtain ⟨loss, realized, _⟩ := all (noGap 1) (Or.inr rfl)
  have leftOpen : realized? (run 2 100 (noGap 1)) = none := by decide +kernel
  rw [show realized? (run 2 100 (noGap 1)) = some loss from realized] at leftOpen
  contradiction

end ChanLab.Fin.FundPriceExit
