module

public import ChanLab.Proved.Fin.Expiry.Examples

/-! # #2761：目标容量和不可免费用分别否定哪种外推 -/

namespace ChanLab.Fin.ExpiryRenewal

@[expose] public section

/-- 错误外推：真实到期，有原量续买的确切授权、当前可成交、容量已知，
且现金能支付所有价费，则必可原量续买。本反例两项整手都通过，拒买的唯一原因是已知容量不足。 -/
def FundedOrderAlwaysRenews : Prop :=
  ∀ (t : Terms) (x : Fixing) (b : Book) (o : Order) (m : Market),
    due t x b → b.balanced → actionable t x o m → m.cap.isSome = true →
    o.qty = b.oldN → premium t o + o.buyFee ≤ (posted t x b).cash →
    (run t x b o m).1 = .paired

/-- 错误外推：正常到期前现金非负时，所有不再持有的价外旧约都存在一个统一的
结算后欠款上界，而不对不可免结算费作任何限制。 -/
def BoundedUnreservedExpiryDebit : Prop :=
  ∃ L : ℚ, 0 ≤ L ∧
    ∀ (t : Terms) (x : Fixing) (b : Book),
      due t x b → b.balanced → x.spot ≤ t.oldStrike → 0 ≤ b.cash →
      -L ≤ (posted t x b).cash

end

public section

open Witness

theorem FundedOrderAlwaysRenews_refuted : ¬ FundedOrderAlwaysRenews := by
  intro h
  have hz := h terms (fixing 1) two (order 2) (market (order 2) (some 1))
    (by decide +kernel) (by unfold Book.balanced Book.netCost; decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  exact (by decide : (run terms (fixing 1) two (order 2)
    (market (order 2) (some 1))).1 ≠ .paired) hz

theorem BoundedUnreservedExpiryDebit_refuted : ¬ BoundedUnreservedExpiryDebit := by
  rintro ⟨L, hL, hall⟩
  let x : Fixing := ⟨101, 10, 90, L + 1, by linarith⟩
  have h := hall terms x (entry 10) (by change 101 = 101 ∧ 10 = 10 ∧ 0 < 1; decide)
    (by unfold Book.balanced Book.netCost; decide +kernel) (by change (90 : ℚ) ≤ 100; decide) (by decide +kernel)
  have hcash := (otm_receipt terms x (entry 10) (by change (90 : ℚ) ≤ 100; decide)).2.2.1
  rw [hcash] at h
  change -L ≤ (10 - (10 : ℚ)) - (L + 1) at h
  linarith

end
end ChanLab.Fin.ExpiryRenewal
