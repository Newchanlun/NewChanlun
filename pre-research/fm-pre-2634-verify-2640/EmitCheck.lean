import ChanLab.Refuted.Probe.SM_ChanLabTools_SmallModelSamples_allTriplesOverlap_L3
import ChanLabTools.SmallModelSamples

open Chan.Defs.Alt
open ChanLabTools.SmallModelSamples
abbrev Kept := ChanLab.Refuted.Probe.SM_ChanLabTools_SmallModelSamples_allTriplesOverlap_L3

example : Kept ↔ ∀ z : Zigzag Nat, z.val.items.length = 3 →
    allTriplesOverlap z.val.items = true := Iff.rfl

def probeItems := Chan.Proofs.CanonicalTower.prices [1, 0, 3, 2]
def probe : Zigzag Nat := ⟨⟨probeItems, by decide⟩, by decide⟩

example : allTriplesOverlap probe.val.items = false := by decide +kernel
example : ¬ Kept := by
  intro claimed
  have atInput := claimed probe (by decide +kernel)
  change allTriplesOverlap probe.val.items = true at atInput
  exact (by decide +kernel : allTriplesOverlap probe.val.items ≠ true) atInput
