module

public import Chan.Proofs.CanonicalTowerExistence

/-!
# #2630 B-24 与 B-32：分解存在性与空塔
-/

@[expose] public section

namespace Chan.Audit.Math.Fm84EmptyTower

open Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Path
open Chan.Proofs.CanonicalTower

universe u

/-- B-24 附录一：删去首块进展条件的存在式总可取空塔。 -/
theorem legacyExistenceByEmptyTower {P : Type u} [LinearOrder P]
    (r : BlockRule.{u}) (dir : CoarseDirPolicy) (extract : History P → AltSeq P) :
    ∀ h, ∃ t : LevelTower r dir (extract h), ValidDecomp t = true ∧ t.cuts = [] := by
  intro h
  exact ⟨emptyTower r dir (extract h), validDecomp_emptyTower _ _ _, rfl⟩

/-- B-24、B-32：静默规则无候选，因而现行首块进展前件不触发。 -/
theorem silentExistenceByEmptyTower {P : Type u} [LinearOrder P]
    (dir : CoarseDirPolicy) (extract : History P → AltSeq P) :
    DecompExistsSpec (silentRule.{u}) dir extract := by
  intro h
  refine ⟨emptyTower (silentRule.{u}) dir (extract h), validDecomp_emptyTower _ _ _, ?_⟩
  simp [BlockRule.ends, silentRule]

/-- B-24：有合法首块尾的输入中，空塔虽然合法，但交不出当下已有候选所要求的首块。 -/
theorem emptyTowerCannotSupplyFirstCut {P : Type u} [LinearOrder P]
    (r : BlockRule.{u}) (dir : CoarseDirPolicy) (b : AltSeq P)
    (hasFirst : r.ends 0 b.items [] 0 ≠ []) :
    ¬ (r.ends 0 b.items [] 0 ≠ [] →
      ∃ j rest, (emptyTower r dir b).cuts.head? = some (0 :: j :: rest) ∧
        (r.rank 0 b.items [] 0 j).isSome = true) := by
  intro progress
  obtain ⟨j, rest, h, _⟩ := progress hasFirst
  change none = some (0 :: j :: rest) at h
  contradiction

end Chan.Audit.Math.Fm84EmptyTower
