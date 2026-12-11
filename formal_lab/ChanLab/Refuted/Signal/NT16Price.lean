module

public import ChanLab.Proved.Signal.NT16Price

/-! # 正深度正式三买首次读到指定原报价，并不保证点后已有严格高价。 -/

@[expose] public section
namespace ChanLab.Signal.NT16Price
open NT16Forward (SeenHigher)

/-- 对每条逐笔前缀，在 p 的正式三买首读时，是否已见 p 之后严格高于 p 的报价？ -/
def FirstReadForcesHigher : Prop :=
  ∀ (ps : List ℚ) (p : Fin ps.length), FirstRead ps p.val → SeenHigher ps p

theorem FirstReadForcesHigher_refuted : ¬ FirstReadForcesHigher := by
  intro claim
  exact priceSplit.1 (claim counter ⟨72,by decide +kernel⟩ (firstRead74 _ (Or.inl rfl)))

end ChanLab.Signal.NT16Price
