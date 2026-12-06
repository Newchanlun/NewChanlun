import ChanExplore.ComboGateStable
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33.ComboGate FM33.ComboGate.Stable FM33.Combo.WellFormed
namespace FM33.Audit4
variable {P : Type _} [LinearOrder P]
/-- 时钟是这次工作前缀的原始右界 pos t，不是整条输入的结束时刻。 -/
theorem read_gate_on_mapped_prefix (g : RawGate P) (hg : PrefixStableGate g)
    (orig : List (Pen P)) (pos : Nat → Nat) (len t n : Nat) (r : SegTermKind)
    (inv : PosInvBase orig.length pos len) (ht : t ≤ len) (hn : 3 ≤ n) (h3 : n + 3 ≤ t) :
    pos n + 3 ≤ pos t ∧
    g (orig.take (pos t)) pos n r = g orig pos n r := by
  have hpt := inv.bound t ht
  have hl : (orig.take (pos t)).length = pos t := List.length_take_of_le hpt
  have hp : PosInvBase (orig.take (pos t)).length pos t :=
    ⟨fun u v huv hv => inv.step u v huv (by omega), fun v hv => by
      have h := inv.step v t hv ht
      rw [hl]
      omega⟩
  have hstep := inv.step n t (by omega) ht
  exact ⟨by omega, hg _ _ pos t n r (List.take_prefix _ _) hp hn h3⟩
#print axioms read_gate_on_mapped_prefix
end FM33.Audit4
