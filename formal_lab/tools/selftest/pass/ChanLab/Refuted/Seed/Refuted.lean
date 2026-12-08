module

namespace ChanLab.Selftest

@[expose] public section

def Refuted : Prop := (1 : Nat) = 0

end

public section

theorem Refuted_refuted : ¬ Refuted := by
  unfold Refuted
  decide

end

end ChanLab.Selftest
