import Cross
import ChanLab.Proved.Tower.Layer1DelayConditional

namespace TotalHorizon
open Cross Causal Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower
set_option maxRecDepth 100000
set_option maxHeartbeats 60000000

/-- Mature state after quotes 10,11,4,8: the first two pieces have closed. -/
def start : Tape :=
  ⟨4, ⟨.up,⟨10,0⟩,⟨11,1⟩,⟨4,2⟩,⟨8,3⟩⟩,
   [⟨.up,⟨10,0⟩,⟨11,1⟩⟩,⟨.down,⟨11,1⟩,⟨4,2⟩⟩]⟩
def before (top : Q) : Tape := feed start [4,8,4,8,4,16,12,24,18,23,19,23,19,23,11,top]
def after (top : Q) : Tape := push (before top) 9
def lastRow (top : Q) := delta (before top) (after top)
theorem same_eighteen :
    (before 24).closed = (before 12).closed ∧ (before 24).closed.length=18 ∧
    book (before 24)=some [] ∧ book (before 12)=some [] := by decide +kernel
/-- 使用原库赢家块长界，不另设价格或对两个分支的假设。 -/
theorem actualBound {P : Type} [LinearOrder P] (zz : Zigzag P) (past : List Nat) (i m : Nat)
    (h : (confirmedWalk (carryNineRule CarryNineParams.default) 0 zz.val.items past i).head? = some m) :
    m ≤ i+19 := by
  rcases confirmedWalk_cases (carryNineRule CarryNineParams.default) 0 zz.val.items past i with
    empty | ⟨j, hw, _, out⟩
  · simp [empty] at h
  · rw [out] at h
    have e : j=m := Option.some.inj h
    have bd := zigzag_winner_block_len_le_19 zz hw
    omega

theorem nineteenth :
    (after 24).closed.length=19 ∧ (after 12).closed.length=19 ∧
    lastRow 24 = some [⟨0,19,true,0,19,4,24,10,24⟩] ∧ lastRow 12 = some [] := by
  decide +kernel
#print axioms actualBound
#print axioms same_eighteen
#print axioms nineteenth
#eval (lastRow 24, lastRow 12)
#eval (do let xs ← alt? (after 24); return (firstSeedFrom xs.items 0, extRun xs.items 1, firstSeedFrom xs.items 9))
end TotalHorizon
