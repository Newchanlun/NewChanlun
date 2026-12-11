import Readout
open ChanLab.Fin.Xidx WeightCells

namespace WeightCells
def bookA := "0:4@-4:16,+16:52,-52:64,+64:144|4:8@-144:180,+180:216,-216:228,+228:240|U"
def bookB := "0:4@-4:16,+16:52,-52:72,+72:144|4:8@-144:180,+180:216,-216:228,+228:240|U"
def bookH := "0:6@-4:16,+16:52,-52:72,+72:96,-96:108,+108:144|6:10@-144:180,+180:216,-216:228,+228:240|E+"
def bookC := "0:4@-4:16,+16:52,-52:108,+108:144|4:8@-144:180,+180:216,-216:228,+228:240|E+"

set_option maxRecDepth 200000
set_option maxHeartbeats 0
/-- Each side of the two borders, including the actual two border singletons,
    directly invokes Xidx.parse on the original two component tapes. -/
theorem leftEdge :
    official (303/850) = bookB ∧ official (9/25) = bookB ∧ official (199/550) = bookH := by
  decide +kernel
theorem rightEdge :
    official (119/200) = bookH ∧ official (3/5) = bookC ∧ official (121/200) = bookC := by
  decide +kernel
theorem anchors : official (1/2) = bookH ∧ official (1/3) = bookA := by decide +kernel
#print axioms leftEdge
#print axioms rightEdge
#print axioms anchors
end WeightCells
