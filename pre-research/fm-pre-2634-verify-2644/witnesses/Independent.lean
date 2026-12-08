import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.AltBasics
open Chan.Defs.Alt Chan.Defs.Order
set_option maxRecDepth 10000

namespace R1
-- altSeq_adjacent_dir，去掉 ha。
private abbrev bars := Chan.Proofs.CanonicalTower.prices [0, 1, 0]
private def z : Zigzag Nat := ⟨⟨bars, by decide⟩, by decide⟩
private abbrev i : Nat := 0
private abbrev a : Seg Nat := bars[1]
private abbrev b : Seg Nat := bars[1]
example : ¬ (bars[i]? = some a) := by decide +kernel
example : bars[i+1]? = some b := by decide +kernel
example : ¬ (b.dir = a.dir.flip) := by decide +kernel
end R1

namespace R5
-- zigzag_adjacent_overlaps，去掉 ha。
private abbrev bars := Chan.Proofs.CanonicalTower.prices [1, 0, 3, 2]
private def z : Zigzag Nat := ⟨⟨bars, by decide⟩, by decide⟩
private abbrev i : Nat := 1
private abbrev a : Seg Nat := bars[0]
private abbrev b : Seg Nat := bars[2]
example : ¬ (bars[i]? = some a) := by decide +kernel
example : bars[i+1]? = some b := by decide +kernel
example : ¬ (overlaps a.range b.range) := by decide +kernel
end R5

namespace R9
-- zigzag_triple_bounds，去掉 ha。
private abbrev bars := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 2]
private def z : Zigzag Nat := ⟨⟨bars, by decide⟩, by decide⟩
private abbrev i : Nat := 0
private abbrev a : Seg Nat := bars[2]
private abbrev b : Seg Nat := bars[1]
private abbrev c : Seg Nat := bars[2]
example : ¬ (bars[i]? = some a) := by decide +kernel
example : bars[i+1]? = some b := by decide +kernel
example : bars[i+2]? = some c := by decide +kernel
example : ¬ (max (max a.range.lo b.range.lo) c.range.lo = max a.range.lo c.range.lo ∧ min (min a.range.hi b.range.hi) c.range.hi = min a.range.hi c.range.hi) := by decide +kernel
end R9

namespace R13
-- zigzag_triple_overlaps_iff，去掉 hb。
private abbrev bars := Chan.Proofs.CanonicalTower.prices [0, 1, 0, 3, 2]
private def z : Zigzag Nat := ⟨⟨bars, by decide⟩, by decide⟩
private abbrev i : Nat := 0
private abbrev a : Seg Nat := bars[0]
private abbrev b : Seg Nat := bars[3]
private abbrev c : Seg Nat := bars[2]
example : bars[i]? = some a := by decide +kernel
example : ¬ (bars[i+1]? = some b) := by decide +kernel
example : bars[i+2]? = some c := by decide +kernel
example : ¬ (overlapsList a.range [b.range, c.range] ↔ overlaps a.range c.range) := by decide +kernel
end R13

namespace R17
-- zigzag_triple_overlaps_iff_down，去掉 hc。
private abbrev bars := Chan.Proofs.CanonicalTower.prices [2, 3, 0, 1]
private def z : Zigzag Nat := ⟨⟨bars, by decide⟩, by decide⟩
private abbrev i : Nat := 1
private abbrev a : Seg Nat := bars[1]
private abbrev b : Seg Nat := bars[2]
private abbrev c : Seg Nat := bars[0]
example : bars[i]? = some a := by decide +kernel
example : bars[i+1]? = some b := by decide +kernel
example : ¬ (bars[i+2]? = some c) := by decide +kernel
example : a.dir = .down := by decide +kernel
example : ¬ (overlapsList a.range [b.range, c.range] ↔ c.range.lo ≤ a.range.hi) := by decide +kernel
end R17

namespace R21
-- zigzag_triple_overlaps_iff_up，去掉 hc。
private abbrev bars := Chan.Proofs.CanonicalTower.prices [1, 0, 3, 2]
private def z : Zigzag Nat := ⟨⟨bars, by decide⟩, by decide⟩
private abbrev i : Nat := 1
private abbrev a : Seg Nat := bars[1]
private abbrev b : Seg Nat := bars[2]
private abbrev c : Seg Nat := bars[0]
example : bars[i]? = some a := by decide +kernel
example : bars[i+1]? = some b := by decide +kernel
example : ¬ (bars[i+2]? = some c) := by decide +kernel
example : a.dir = .up := by decide +kernel
example : ¬ (overlapsList a.range [b.range, c.range] ↔ a.range.lo ≤ c.range.hi) := by decide +kernel
end R21

namespace R25
-- altSeq_dir_from_head._proof_1_2，去掉 h1。
private abbrev bars := Chan.Proofs.CanonicalTower.prices [0, 1]
private def z : Zigzag Nat := ⟨⟨bars, by decide⟩, by decide⟩
private abbrev i : Nat := 0
example : ¬ (i % 2 = 1) := by decide +kernel
example : ¬ ((i + 1) % 2 = 0) := by decide +kernel
example : ¬ (False) := by decide +kernel
end R25

namespace R29
-- zigzag_adjacent_eq._proof_1_1，去掉 hi1。
private abbrev bars := Chan.Proofs.CanonicalTower.prices [0, 1]
private def z : Zigzag Nat := ⟨⟨bars, by decide⟩, by decide⟩
private abbrev i : Nat := 0
example : ¬ (i + 1 < z.val.items.length) := by decide +kernel
example : ¬ (i < z.val.items.length - 1) := by decide +kernel
example : ¬ (False) := by decide +kernel
end R29
