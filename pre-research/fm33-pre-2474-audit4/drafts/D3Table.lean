import ChanTest.Step4Table26
import ChanExplore.ComboVariants
import ChanExplore.ComboGate
import ChanTest.Table2474Fields

namespace FM33.Audit4.Table

open Chan.Defs.Base FM33.Table2474 FM33.Table2474.Fields
open FM33.Table2474.Lesson79 FM33.Table2474.Lesson81Fig1 FM33.Table2474.Lesson81Fig2 FM33.Table2474.Core
open FM33.ComboGate (runGateNext runGateBoth runGateCur)
open FM33.Step4 (rawSlice)

open FM33.Combo.Variants
def d3 (p : List (Pen ℚ)) := projRows (traceD3 p 0)
theorem d3_81_2a : d3 q81_2a = [(0, 9, none)] := by decide +kernel
theorem d3_81_2b : d3 q81_2b = [(0, 9, none)] := by decide +kernel
theorem d3_81_2c : d3 q81_2c = [(0, 9, none)] := by decide +kernel
theorem d3_81_2d : d3 q81_2d = [(0, 9, none)] := by decide +kernel
theorem d3_81_2e : d3 q81_2e = [(0, 9, none)] := by decide +kernel
theorem d3_81_2f : d3 q81_2f = [(0, 9, none)] := by decide +kernel
theorem d3_81_2g : d3 q81_2g = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d3_81_2h : d3 q81_2h = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d3_81_2i : d3 q81_2i = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d3_79_upper : d3 q79_upper = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem d3_79_lower : d3 q79_lower = [(0, 3, some .noGap), (3, 10, none)] := by decide +kernel
theorem d3_79_lower_mod : d3 q79_lower_mod = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem d3_79_upper_nt1 : d3 q79_upper_nt1 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem d3_79_upper_nt2 : d3 q79_upper_nt2 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem d3_81_1a : d3 q81_1a = [(0, 9, none)] := by decide +kernel
theorem d3_81_1b : d3 q81_1b = [(0, 9, none)] := by decide +kernel
theorem d3_81_1c : d3 q81_1c = [(0, 9, none)] := by decide +kernel
theorem d3_81_1d : d3 q81_1d = [(0, 9, none)] := by decide +kernel
theorem d3_81_1e : d3 q81_1e = [(0, 9, none)] := by decide +kernel
theorem d3_81_1f : d3 q81_1f = [(0, 9, none)] := by decide +kernel
theorem d3_81_1g : d3 q81_1g = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d3_81_1h : d3 q81_1h = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d3_81_1i : d3 q81_1i = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d3_78_52 : d3 q78_52 = [(0, 9, none)] := by decide +kernel
theorem d3_67_28_up : d3 q67_28_up = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem d3_67_28_down : d3 q67_28_down = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
end FM33.Audit4.Table
