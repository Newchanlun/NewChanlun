import ChanTest.Step5CompareA
import ChanExplore.SegMinAgree
import ChanTest.ClosedFixtures
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.SegMin FM33.SegMin.Main FM33.SegMin.Agree FM33.Table2474 FM33.Eval
def eqPs := fromDir .up [0,1,0,2,1,2,1]
def firstPenAudit := eqPs[0]'(by decide +kernel)
example : segMinTrace eqPs 0 = segmentTrace .main eqPs 0 := by decide +kernel
example : ¬ StepAgree eqPs := by
  intro h
  have hc := h.noBreakDiff (firstPenAudit) (by decide +kernel) 3 (by decide +kernel)
  have bad : false = true := hc
  cases bad
