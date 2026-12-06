import ChanExplore.Leading2487.UpperAndCleanSplit
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanExplore.Leading2487
namespace Audit2487
universe u
theorem lawsAlla : LawContracts ruleC1aAll.{u} ∧ LawOrderInvariant ruleC1aAll.{u} ∧ LawMirrorInvariant ruleC1aAll.{u} ∧ LawStable ruleC1aAll.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A inst k xs p i j
    exact ruleC1a_contracts 0 ruleA1 ruleA1_contracts 0 xs p i j
  · intro A B ia ib k xs f p i j
    exact ruleC1a_orderInvariant 0 ruleA1 ruleA1_orderInvariant 0 xs f p i j
  · intro A inst k xs p i j
    exact ruleC1a_mirrorInvariant 0 ruleA1 ruleA1_mirrorInvariant 0 xs p i j
  · intro A inst k xs ys p i j
    exact ruleC1a_stable 0 ruleA1 ruleA1_stable 0 xs ys p i j
theorem lawsAllb : LawContracts ruleC1bAll.{u} ∧ LawOrderInvariant ruleC1bAll.{u} ∧ LawMirrorInvariant ruleC1bAll.{u} ∧ LawStable ruleC1bAll.{u} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A inst k xs p i j
    exact ruleC1b_contracts 0 ruleA1 ruleA1_contracts 0 xs p i j
  · intro A B ia ib k xs f p i j
    exact ruleC1b_orderInvariant 0 ruleA1 ruleA1_orderInvariant 0 xs f p i j
  · intro A inst k xs p i j
    exact ruleC1b_mirrorInvariant 0 ruleA1 ruleA1_mirrorInvariant 0 xs p i j
  · intro A inst k xs ys p i j
    exact ruleC1b_stable 0 ruleA1 ruleA1_stable 0 xs ys p i j
theorem lawsAllc : LawContracts ruleC1cAll.{u} ∧ LawOrderInvariant ruleC1cAll.{u} ∧ LawMirrorInvariant ruleC1cAll.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · intro A inst k xs p i j
    exact ruleC1c_contracts 0 ruleA1 ruleA1_contracts 0 xs p i j
  · intro A B ia ib k xs f p i j
    exact ruleC1c_orderInvariant 0 ruleA1 ruleA1_orderInvariant 0 xs f p i j
  · intro A inst k xs p i j
    exact ruleC1c_mirrorInvariant 0 ruleA1 ruleA1_mirrorInvariant 0 xs p i j
end Audit2487
