import Chan.Proofs.InterfaceLaws
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center
namespace SourceTiming
def line (d : Dir) (a b : Nat) : Seg Nat :=
  ⟨d, ⟨min a b, max a b, le_trans (min_le_left ..) (le_max_left ..)⟩,
   ⟨0, 0, le_rfl⟩, a, b, ⟨min_le_left .., le_max_left ..⟩, ⟨min_le_right .., le_max_right ..⟩⟩
/-- 采用原文的转折次序，数值仅用于区分相触和严格越界。 -/
def xs (g2 : Nat) := [line .down 20 12, line .up 12 18, line .down 18 6,
  line .up 6 g2, line .down g2 4, line .up 4 10]
example : (window? (xs 12) 0 3).map (fun z =>
  (z.core.lo,z.core.hi,decide (z.extendsWith (line .up 6 12)),z.thirdSellAt (xs 12) 2)) =
  some (12,18,true,false) := by decide
example : (window? (xs 12) 0 5).map (fun z => z.thirdSellAt (xs 12) 4) =
  some true := by decide
example : (window? (xs 11) 0 3).map (fun z =>
  (decide (z.thirdSellEvent (line .down 18 6) (line .up 6 11)),
   z.thirdShapeAt .down (xs 11) 2, z.thirdSellAt (xs 11) 2)) =
  some (true,true,false) := by decide
end SourceTiming
