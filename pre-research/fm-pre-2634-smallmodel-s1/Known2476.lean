import ChanLabTools.SmallModelSamples

/-- #2476 的已知折线：九段沿同一核延伸，中组成核，末组不成核。 -/
theorem known2476 :
    let xs := Chan.Proofs.CanonicalTower.prices [0, 2, 0, 2, 0, 3, 2, 3, 0, 1]
    (Chan.Defs.Center.window? xs 0 9).isSome = true ∧
    Chan.Defs.Level.nineAt xs 0 = true ∧
    Chan.Defs.Center.CanSeedCenter xs 3 = true ∧
    Chan.Defs.Center.CanSeedCenter xs 6 = false := by decide +kernel
