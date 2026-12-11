import SepFirst
namespace PointPath
open TO43 Policies SepClock Chan.Exec Chan.Defs Chan.Defs.Order Chan.Defs.Signal R2.TopCase

/-- 在原带第 18 号拐点之后先走 28、42、39、46、35（同一造行情器，按千元展开）。 -/
def shape := knots.take 19 ++ [28,42,39,46,35]
def guide : H := bridge 19000 (make (word shape [0,7,2]) [0,6,3,7,5,9,7])
/-- 一基 1938 拍为 35528；先下移 28 到 35500，再每拍下移 250 到 18750。 -/
def slide := (List.range 68).map fun j => pt (35500-250*(j:Int))
def stem : H := guide.take 1938 ++ slide
def path (q : Int) : H := stem ++ [pt q]

theorem same_stem (q : Int) (n : Nat) (h : n ≤ stem.length) :
    (path q).take n = stem.take n := List.take_append_of_le_length h

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
theorem common_input : (guide.take 1603) = tape.take 1603 ∧
    (guide[1603]?.map (·.lo)) ≠ (tape[1603]?.map (·.lo)) ∧
    (guide[1937]?.map (·.lo)) = some 35528 ∧ (guide.take 1938).length = 1938 := by decide +kernel
theorem stem_data : stem.length = 2006 ∧ (stem.getLast?.map (·.lo)) = some 18750 ∧
    (stem.drop 1196).findIdx? (fun b => decide (b.lo ≤ 19000)) = some 808 ∧
    (stem[2004]?.map (·.lo)) = some 19000 := by decide +kernel
theorem data (q : Int) (hq : 0 < q) :
    (path q).all (fun b => decide (0 < b.lo ∧ b.lo = b.hi)) = true ∧
    NewExit.noLeap 19000 22152 ((path q).drop 1196) = true := by
  have hp : stem.all (fun b => decide (0 < b.lo ∧ b.lo = b.hi)) = true := by decide +kernel
  have hj : ∀ (prev : Int) (xs : H), NewExit.noLeap 19000 prev (xs ++ [pt q]) =
      (NewExit.noLeap 19000 prev xs && decide (¬ (19000 < (xs.foldl (fun _ b => b.lo) prev) ∧ q < 19000))) := by
    intro prev xs
    induction xs generalizing prev with
    | nil => simp [NewExit.noLeap, pt]
    | cons b bs ih =>
      change (_ && NewExit.noLeap 19000 b.lo (bs ++ [pt q])) =
        ((_ && NewExit.noLeap 19000 b.lo bs) && _)
      rw [ih, Bool.and_assoc]
      rfl
  have hn : NewExit.noLeap 19000 22152 (stem.drop 1196) = true := by decide +kernel
  have hl : (stem.drop 1196).foldl (fun _ b => b.lo) (22152 : Int) = 18750 := by decide +kernel
  have hh : 1196 ≤ stem.length := by rw [stem_data.1]; decide
  constructor
  · rw [path, List.all_append, hp]; simp [pt, hq]
  · rw [path, List.drop_append_of_le_length hh, hj, hn, hl]
    simp
end PointPath
