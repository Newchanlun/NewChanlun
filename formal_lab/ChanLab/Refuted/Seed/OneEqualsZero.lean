module

namespace ChanLab.Seed

@[expose] public section

/-- 入库样本：用最小的自然数反例展示已否证形态。 -/
def OneEqualsZero : Prop := (1 : Nat) = 0

end

public section

theorem OneEqualsZero_refuted : ¬ OneEqualsZero := by
  unfold OneEqualsZero
  decide

end

end ChanLab.Seed
