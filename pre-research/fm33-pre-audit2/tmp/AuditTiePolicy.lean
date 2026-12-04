import ChanExplore.ParsePens
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33
def mb (x : Int) (i : Nat) : MergedBar Int := ⟨⟨x, x, le_rfl⟩, ⟨i, i, le_rfl⟩, i, i⟩
-- Bottom at 1 (val 0), Top at 5 (val 10), minor dip at 7 (val 5), equal Top at 9 (val 10), Bottom at 13 (val 0)
def tieInput : List (MergedBar Int) :=
  [mb 3 0, mb 0 1, mb 4 2, mb 6 3, mb 8 4, mb 10 5, mb 7 6, mb 5 7, mb 7 8, mb 10 9, mb 7 10, mb 5 11, mb 3 12, mb 0 13, mb 3 14]
def showPivs (xs : List (LocalFractal Int)) := xs.map fun f => (f.first, f.extreme)
#eval do
  let pe := penPivots oldPenRule tieInput .preferEarlier
  let pl := penPivots oldPenRule tieInput .preferLater
  let pse := parsePens oldPenRule tieInput .preferEarlier
  let psl := parsePens oldPenRule tieInput .preferLater
  IO.println s!"preferEarlier: pivs={repr (showPivs pe)} pens={pse.length} valid={decide (pe.IsChain (ValidPenPair oldPenRule tieInput))}"
  IO.println s!"preferLater:   pivs={repr (showPivs pl)} pens={psl.length} valid={decide (pl.IsChain (ValidPenPair oldPenRule tieInput))}"
  IO.println s!"different={pe != pl}"
