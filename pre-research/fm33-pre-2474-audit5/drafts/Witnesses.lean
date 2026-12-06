import ChanTest.Step5CompareA
import ChanTest.Step5Table26
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open FM33.Table2474 FM33.SegMin FM33.SegMin.Main FM33.Step5.CompareA FM33.Step5
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
theorem nine_79_upper : projSegs (segMinTrace q79_upper 0) = [(0,3,some .noGap),(3,8,some .noGap),(8,11,none)] := by decide +kernel
theorem nine_79_lower : projSegs (segMinTrace q79_lower 0) = [(0,3,some .noGap),(3,10,none)] := by decide +kernel
theorem nine_79_lower_mod : projSegs (segMinTrace q79_lower_mod 0) = [(0,3,some .noGap),(3,8,some .noGap),(8,11,none)] := by decide +kernel
theorem nine_81_1a : projSegs (segMinTrace q81_1a 0) = [(0,9,none)] := by decide +kernel
theorem nine_81_2a : projSegs (segMinTrace q81_2a 0) = [(0,9,none)] := by decide +kernel
theorem nine_81_1d : projSegs (segMinTrace q81_1d 0) = [(0,9,none)] := by decide +kernel
theorem nine_81_2d : projSegs (segMinTrace q81_2d 0) = [(0,9,none)] := by decide +kernel
theorem nine_81_1g : projSegs (segMinTrace q81_1g 0) = [(0,3,some .secondFractal),(3,6,some .noGap),(6,9,none)] := by decide +kernel
theorem nine_81_2g : projSegs (segMinTrace q81_2g 0) = [(0,3,some .secondFractal),(3,6,some .noGap),(6,9,none)] := by decide +kernel

def strictMin (ps : List (Pen ℚ)) :=
  projRows (walkTieL reduceB1Strict (0+·) ps ps.length)
theorem strictMin_nineWitness :
    strictMin pCause2_9 = [(0,3,some .noGap),(3,6,some .noGap),(6,9,none)] ∧
    runSegMin pCause2_9 0 = [(0,3,some .noGap),(3,8,none)] := by
  constructor <;> decide +kernel
theorem strictMinOn26 :
    strictMin q79_upper = runSegMin q79_upper 0 ∧
    strictMin q79_lower = runSegMin q79_lower 0 ∧
    strictMin q79_lower_mod = runSegMin q79_lower_mod 0 ∧
    strictMin q79_upper_nt1 = runSegMin q79_upper_nt1 0 ∧
    strictMin q79_upper_nt2 = runSegMin q79_upper_nt2 0 ∧
    strictMin q81_1a = runSegMin q81_1a 0 ∧
    strictMin q81_1b = runSegMin q81_1b 0 ∧
    strictMin q81_1c = runSegMin q81_1c 0 ∧
    strictMin q81_1d = runSegMin q81_1d 0 ∧
    strictMin q81_1e = runSegMin q81_1e 0 ∧
    strictMin q81_1f = runSegMin q81_1f 0 ∧
    strictMin q81_1g = runSegMin q81_1g 0 ∧
    strictMin q81_1h = runSegMin q81_1h 0 ∧
    strictMin q81_1i = runSegMin q81_1i 0 ∧
    strictMin q81_2a = runSegMin q81_2a 0 ∧
    strictMin q81_2b = runSegMin q81_2b 0 ∧
    strictMin q81_2c = runSegMin q81_2c 0 ∧
    strictMin q81_2d = runSegMin q81_2d 0 ∧
    strictMin q81_2e = runSegMin q81_2e 0 ∧
    strictMin q81_2f = runSegMin q81_2f 0 ∧
    strictMin q81_2g = runSegMin q81_2g 0 ∧
    strictMin q81_2h = runSegMin q81_2h 0 ∧
    strictMin q81_2i = runSegMin q81_2i 0 ∧
    strictMin q78_52 = runSegMin q78_52 0 ∧
    strictMin q67_28_up = runSegMin q67_28_up 0 ∧
    strictMin q67_28_down = runSegMin q67_28_down 0 := by repeat (first | apply And.intro | decide +kernel)
def oldDiffCells := [("q79_upper", q79_upper), ("q79_lower", q79_lower), ("q79_lower_mod", q79_lower_mod), ("q79_upper_nt1", q79_upper_nt1), ("q79_upper_nt2", q79_upper_nt2), ("q81_1a", q81_1a), ("q81_1b", q81_1b), ("q81_1c", q81_1c), ("q81_1d", q81_1d), ("q81_1e", q81_1e), ("q81_1f", q81_1f), ("q81_1g", q81_1g), ("q81_1h", q81_1h), ("q81_1i", q81_1i), ("q81_2a", q81_2a), ("q81_2b", q81_2b), ("q81_2c", q81_2c), ("q81_2d", q81_2d), ("q81_2e", q81_2e), ("q81_2f", q81_2f), ("q81_2g", q81_2g), ("q81_2h", q81_2h), ("q81_2i", q81_2i), ("q78_52", q78_52), ("q67_28_up", q67_28_up), ("q67_28_down", q67_28_down)]
#eval oldDiffCells.map fun (q,ps) => (q, decide (runC8 ps 0 ≠ runSegMin ps 0), decide (runC8b ps 0 ≠ runSegMin ps 0))
