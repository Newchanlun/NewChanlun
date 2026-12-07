import Chan.Defs.Base.Pen

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

def mkB (v la ha : Nat) : MergedBar Nat :=
  ⟨⟨v, v, Nat.le_refl v⟩, ⟨0, 0, Nat.le_refl 0⟩, la, ha⟩

def cexBars : List (MergedBar Nat) :=
  [ mkB 20 0 0,
    mkB 10 10 0,
    mkB 20 0 0,
    mkB 15 100 0,
    mkB 20 0 20,
    mkB 15 0 0,
    mkB 10 4 0,
    mkB 15 0 0,
    mkB 25 0 0,
    mkB 30 0 10,
    mkB 15 100 0,
    mkB 30 0 20 ]

def cexB : MergedBar Nat := mkB 20 0 0

theorem cex_up_forming_to_down_forming :
    IsInclusionFree (cexBars ++ [cexB]) ∧
    penOnlineState newPenRule cexBars .preferEarlier = some ⟨.up, .forming⟩ ∧
    penOnlineState newPenRule (cexBars ++ [cexB]) .preferEarlier = some ⟨.down, .forming⟩ := by
  decide

-- Dual for down_forming -> up_forming (using 40 - v and swapping lowAt/highAt)
def mkDualB (v la ha : Nat) : MergedBar Nat :=
  ⟨⟨40 - v, 40 - v, Nat.le_refl _⟩, ⟨0, 0, Nat.le_refl 0⟩, ha, la⟩

def cexDualBars : List (MergedBar Nat) :=
  [ mkDualB 20 0 0,
    mkDualB 10 10 0,
    mkDualB 20 0 0,
    mkDualB 15 100 0,
    mkDualB 20 0 20,
    mkDualB 15 0 0,
    mkDualB 10 4 0,
    mkDualB 15 0 0,
    mkDualB 25 0 0,
    mkDualB 30 0 10,
    mkDualB 15 100 0,
    mkDualB 30 0 20 ]

def cexDualB : MergedBar Nat := mkDualB 20 0 0

theorem cex_down_forming_to_up_forming :
    IsInclusionFree (cexDualBars ++ [cexDualB]) ∧
    penOnlineState newPenRule cexDualBars .preferEarlier = some ⟨.down, .forming⟩ ∧
    penOnlineState newPenRule (cexDualBars ++ [cexDualB]) .preferEarlier = some ⟨.up, .forming⟩ := by
  decide
