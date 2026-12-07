import Chan.Defs.Base.Pen

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

def mkB (v la ha : Nat) : MergedBar Nat :=
  ⟨⟨v, v, Nat.le_refl v⟩, ⟨0, 0, Nat.le_refl 0⟩, la, ha⟩

def mkDualB (cap v la ha : Nat) : MergedBar Nat :=
  ⟨⟨cap - v, cap - v, Nat.le_refl _⟩, ⟨0, 0, Nat.le_refl 0⟩, ha, la⟩

-- 1. Counterexample for transition_from_up_forming
def formingSpec : List (Nat × Nat × Nat) :=
  [ (20, 0, 0), (10, 10, 0), (20, 0, 0), (15, 100, 0), (20, 0, 20), (15, 0, 0),
    (10, 4, 0), (15, 0, 0), (25, 0, 0), (30, 0, 10), (15, 100, 0), (30, 0, 20) ]

def formingBars : List (MergedBar Nat) := formingSpec.map fun (v, la, ha) => mkB v la ha
def formingB : MergedBar Nat := mkB 20 0 0

theorem cex_transition_from_up_forming :
    IsInclusionFree (formingBars ++ [formingB]) ∧
    penOnlineState newPenRule formingBars .preferEarlier = some ⟨.up, .forming⟩ ∧
    penOnlineState newPenRule (formingBars ++ [formingB]) .preferEarlier = some ⟨.down, .forming⟩ := by
  decide

-- 2. Counterexample for transition_from_down_forming
def formingDualBars : List (MergedBar Nat) := formingSpec.map fun (v, la, ha) => mkDualB 40 v la ha
def formingDualB : MergedBar Nat := mkDualB 40 20 0 0

theorem cex_transition_from_down_forming :
    IsInclusionFree (formingDualBars ++ [formingDualB]) ∧
    penOnlineState newPenRule formingDualBars .preferEarlier = some ⟨.down, .forming⟩ ∧
    penOnlineState newPenRule (formingDualBars ++ [formingDualB]) .preferEarlier = some ⟨.up, .forming⟩ := by
  decide

-- 3. Counterexample for transition_from_up_extending_not_down_forming
def extSpec : List (Nat × Nat × Nat) :=
  [ (15, 100, 0), (10, 10, 0), (20, 100, 0), (15, 100, 0), (20, 100, 15),
    (15, 100, 0), (10, 4, 0), (20, 100, 0), (25, 100, 0), (30, 100, 15),
    (25, 100, 0), (30, 100, 8), (25, 100, 0), (20, 100, 0), (10, 21, 0),
    (15, 100, 0), (10, 12, 0), (20, 100, 0), (25, 100, 0), (30, 100, 24),
    (25, 100, 0), (20, 100, 0), (15, 100, 0), (18, 100, 0), (15, 100, 0),
    (10, 26, 0), (15, 100, 0), (20, 100, 0), (25, 100, 30), (20, 100, 0),
    (15, 100, 0), (12, 35, 0), (20, 100, 0), (30, 100, 25) ]

def extBars : List (MergedBar Nat) := extSpec.map fun (v, la, ha) => mkB v la ha
def extB : MergedBar Nat := mkB 20 100 0

theorem cex_transition_from_up_extending_not_down_forming :
    IsInclusionFree (extBars ++ [extB]) ∧
    penOnlineState newPenRule extBars .preferLater = some ⟨.up, .extending⟩ ∧
    penOnlineState newPenRule (extBars ++ [extB]) .preferLater = some ⟨.down, .forming⟩ := by
  decide

-- 4. Counterexample for transition_from_down_extending_not_up_forming
def extDualBars : List (MergedBar Nat) := extSpec.map fun (v, la, ha) => mkDualB 40 v la ha
def extDualB : MergedBar Nat := mkDualB 40 20 100 0

theorem cex_transition_from_down_extending_not_up_forming :
    IsInclusionFree (extDualBars ++ [extDualB]) ∧
    penOnlineState newPenRule extDualBars .preferLater = some ⟨.down, .extending⟩ ∧
    penOnlineState newPenRule (extDualBars ++ [extDualB]) .preferLater = some ⟨.up, .forming⟩ := by
  decide

theorem disproof_transition_from_up_forming :
    ¬ (∀ (r : PenRule) (tie : PenTiePolicy) (bars : List (MergedBar Nat)) (b : MergedBar Nat),
      IsInclusionFree (bars ++ [b]) →
      ∀ {t : PenOnlineState},
        penOnlineState r bars tie = some ⟨.up, .forming⟩ →
        penOnlineState r (bars ++ [b]) tie = some t →
        t ≠ ⟨.down, .forming⟩) := by
  intro h
  obtain ⟨hfree, hs, ht⟩ := cex_transition_from_up_forming
  exact h newPenRule .preferEarlier formingBars formingB hfree hs ht rfl

theorem disproof_transition_from_down_forming :
    ¬ (∀ (r : PenRule) (tie : PenTiePolicy) (bars : List (MergedBar Nat)) (b : MergedBar Nat),
      IsInclusionFree (bars ++ [b]) →
      ∀ {t : PenOnlineState},
        penOnlineState r bars tie = some ⟨.down, .forming⟩ →
        penOnlineState r (bars ++ [b]) tie = some t →
        t ≠ ⟨.up, .forming⟩) := by
  intro h
  obtain ⟨hfree, hs, ht⟩ := cex_transition_from_down_forming
  exact h newPenRule .preferEarlier formingDualBars formingDualB hfree hs ht rfl

theorem disproof_transition_from_up_extending_not_down_forming :
    ¬ (∀ (r : PenRule) (tie : PenTiePolicy) (bars : List (MergedBar Nat)) (b : MergedBar Nat),
      IsInclusionFree (bars ++ [b]) →
      ∀ {t : PenOnlineState},
        penOnlineState r bars tie = some ⟨.up, .extending⟩ →
        penOnlineState r (bars ++ [b]) tie = some t →
        t ≠ ⟨.down, .forming⟩) := by
  intro h
  obtain ⟨hfree, hs, ht⟩ := cex_transition_from_up_extending_not_down_forming
  exact h newPenRule .preferLater extBars extB hfree hs ht rfl

theorem disproof_transition_from_down_extending_not_up_forming :
    ¬ (∀ (r : PenRule) (tie : PenTiePolicy) (bars : List (MergedBar Nat)) (b : MergedBar Nat),
      IsInclusionFree (bars ++ [b]) →
      ∀ {t : PenOnlineState},
        penOnlineState r bars tie = some ⟨.down, .extending⟩ →
        penOnlineState r (bars ++ [b]) tie = some t →
        t ≠ ⟨.up, .forming⟩) := by
  intro h
  obtain ⟨hfree, hs, ht⟩ := cex_transition_from_down_extending_not_up_forming
  exact h newPenRule .preferLater extDualBars extDualB hfree hs ht rfl

def showP (tie : PenTiePolicy) (bs : List (MergedBar Nat)) := (penPivots newPenRule bs tie).map (·.center)
#eval showP .preferEarlier formingBars
#eval showP .preferEarlier (formingBars ++ [formingB])
#eval showP .preferLater extBars
#eval showP .preferLater (extBars ++ [extB])
