import ChanExplore.Measure2493.CrossCheck
open Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanExplore.Measure2493 ChanExplore.Measure2493.PartB ChanExplore.Measure2493.CrossCheck
def ps : List Nat := [500, 511, 504, 511, 505, 517, 516, 517, 512, 515, 514, 521, 515, 523, 520, 530, 525, 533, 526, 527, 521, 525, 519, 525, 524, 530, 526, 538, 533, 539, 534, 535, 530, 537, 533, 536, 530, 532, 525, 530, 527, 538, 535, 539, 532, 533, 529, 540, 534, 546, 542, 543, 539, 541, 536, 537, 535, 541, 537, 545, 539]
def rows :=
 let xs := prices ps
 (buildCanonical (carryNineFilterGate .default gate2.{0}) xs (xs.length+1) 0 ⟨xs,List.range (xs.length+1)⟩).1
#eval rows
#eval show IO Unit from do
 unless rows.length ≥ 2 do throw <| IO.userError "塔深不足 2"
