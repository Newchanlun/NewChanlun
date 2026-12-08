import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.AltBasics
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- 第 2 条：altSeq_adjacent_dir，去掉 hb
theorem check2 :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1]
  let z : Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let i : Nat := 0
  let a := z.val.items[0]'(by decide)
  let b := z.val.items[0]'(by decide)
  (z.val.items[i + 0]? = some a) ∧ ¬ (z.val.items[i + 1]? = some b) ∧ ¬ (b.dir = a.dir.flip) := by decide +kernel

-- 第 8 条：zigzag_thirdEvent_iff，去掉 hb
theorem check8 :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 3, 2]
  let z : Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let i : Nat := 0
  let w := (Chan.Defs.Center.window? xs 0 3).get (by decide)
  let a := z.val.items[0]'(by decide)
  let b := z.val.items[3]'(by decide)
  (z.val.items[i + 0]? = some a) ∧ ¬ (z.val.items[i + 1]? = some b) ∧ ¬ ((w.thirdBuyEvent a b ↔ b.dir = .down ∧ w.core.hi < b.zigEnd) ∧ (w.thirdSellEvent a b ↔ b.dir = .up ∧ b.zigEnd < w.core.lo)) := by decide +kernel

-- 第 14 条：zigzag_triple_overlaps_iff，去掉 hc
theorem check14 :
  let xs := Chan.Proofs.CanonicalTower.prices [1, 0, 3, 2]
  let z : Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let i : Nat := 1
  let a := z.val.items[1]'(by decide)
  let b := z.val.items[2]'(by decide)
  let c := z.val.items[0]'(by decide)
  (z.val.items[i + 0]? = some a) ∧ (z.val.items[i + 1]? = some b) ∧ ¬ (z.val.items[i + 2]? = some c) ∧ ¬ (overlapsList a.range [b.range,c.range] ↔ overlaps a.range c.range) := by decide +kernel

-- 第 20 条：zigzag_triple_overlaps_iff_up，去掉 hb
theorem check20 :
  let xs := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 3, 2]
  let z : Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let i : Nat := 0
  let a := z.val.items[0]'(by decide)
  let b := z.val.items[3]'(by decide)
  let c := z.val.items[2]'(by decide)
  (z.val.items[i + 0]? = some a) ∧ ¬ (z.val.items[i + 1]? = some b) ∧ (z.val.items[i + 2]? = some c) ∧ (a.dir = .up) ∧ ¬ (overlapsList a.range [b.range,c.range] ↔ a.range.lo ≤ c.range.hi) := by decide +kernel
