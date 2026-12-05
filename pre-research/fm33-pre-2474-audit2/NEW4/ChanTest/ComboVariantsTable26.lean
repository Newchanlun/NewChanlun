import ChanExplore.ComboVariants
import ChanTest.Table2474Input

namespace FM33.Combo.Variants.Table26

open Chan.Defs.Base FM33.Table2474 FM33.Combo.Variants

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def runD1 {P : Type _} [LinearOrder P] (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (traceD1 pens start)

def runD2 {P : Type _} [LinearOrder P] (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (traceD2 pens start)

def runD3 {P : Type _} [LinearOrder P] (pens : List (Pen P)) (start : Nat := 0) : List SegRow :=
  projRows (traceD3 pens start)

-- 第 79 课五组输入
theorem d1_79_upper     : runD1 q79_upper     0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem d2_79_upper     : runD2 q79_upper     0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem d3_79_upper     : runD3 q79_upper     0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel

theorem d1_79_lower     : runD1 q79_lower     0 = [(0, 3, some .noGap), (3, 10, none)] := by decide +kernel
theorem d2_79_lower     : runD2 q79_lower     0 = [(0, 3, some .noGap), (3, 10, none)] := by decide +kernel
theorem d3_79_lower     : runD3 q79_lower     0 = [(0, 3, some .noGap), (3, 10, none)] := by decide +kernel

theorem d1_79_lower_mod : runD1 q79_lower_mod 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem d2_79_lower_mod : runD2 q79_lower_mod 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem d3_79_lower_mod : runD3 q79_lower_mod 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel

theorem d1_79_upper_nt1 : runD1 q79_upper_nt1 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem d2_79_upper_nt1 : runD2 q79_upper_nt1 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem d3_79_upper_nt1 : runD3 q79_upper_nt1 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel

theorem d1_79_upper_nt2 : runD1 q79_upper_nt2 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem d2_79_upper_nt2 : runD2 q79_upper_nt2 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel
theorem d3_79_upper_nt2 : runD3 q79_upper_nt2 0 = [(0, 3, some .noGap), (3, 8, some .noGap), (8, 11, none)] := by decide +kernel

-- 第 81 课图一 9 组
theorem d1_81_1a : runD1 q81_1a 0 = [(0, 9, none)] := by decide +kernel
theorem d2_81_1a : runD2 q81_1a 0 = [(0, 9, none)] := by decide +kernel
theorem d3_81_1a : runD3 q81_1a 0 = [(0, 9, none)] := by decide +kernel

theorem d1_81_1b : runD1 q81_1b 0 = [(0, 9, none)] := by decide +kernel
theorem d2_81_1b : runD2 q81_1b 0 = [(0, 9, none)] := by decide +kernel
theorem d3_81_1b : runD3 q81_1b 0 = [(0, 9, none)] := by decide +kernel

theorem d1_81_1c : runD1 q81_1c 0 = [(0, 9, none)] := by decide +kernel
theorem d2_81_1c : runD2 q81_1c 0 = [(0, 9, none)] := by decide +kernel
theorem d3_81_1c : runD3 q81_1c 0 = [(0, 9, none)] := by decide +kernel

theorem d1_81_1d : runD1 q81_1d 0 = [(0, 9, none)] := by decide +kernel
theorem d2_81_1d : runD2 q81_1d 0 = [(0, 9, none)] := by decide +kernel
theorem d3_81_1d : runD3 q81_1d 0 = [(0, 9, none)] := by decide +kernel

theorem d1_81_1e : runD1 q81_1e 0 = [(0, 9, none)] := by decide +kernel
theorem d2_81_1e : runD2 q81_1e 0 = [(0, 9, none)] := by decide +kernel
theorem d3_81_1e : runD3 q81_1e 0 = [(0, 9, none)] := by decide +kernel

theorem d1_81_1f : runD1 q81_1f 0 = [(0, 9, none)] := by decide +kernel
theorem d2_81_1f : runD2 q81_1f 0 = [(0, 9, none)] := by decide +kernel
theorem d3_81_1f : runD3 q81_1f 0 = [(0, 9, none)] := by decide +kernel

theorem d1_81_1g : runD1 q81_1g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d2_81_1g : runD2 q81_1g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d3_81_1g : runD3 q81_1g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel

theorem d1_81_1h : runD1 q81_1h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d2_81_1h : runD2 q81_1h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d3_81_1h : runD3 q81_1h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel

theorem d1_81_1i : runD1 q81_1i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d2_81_1i : runD2 q81_1i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d3_81_1i : runD3 q81_1i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel

-- 第 81 课图二 9 组
theorem d1_81_2a : runD1 q81_2a 0 = [(0, 9, none)] := by decide +kernel
theorem d2_81_2a : runD2 q81_2a 0 = [(0, 9, none)] := by decide +kernel
theorem d3_81_2a : runD3 q81_2a 0 = [(0, 9, none)] := by decide +kernel

theorem d1_81_2b : runD1 q81_2b 0 = [(0, 9, none)] := by decide +kernel
theorem d2_81_2b : runD2 q81_2b 0 = [(0, 9, none)] := by decide +kernel
theorem d3_81_2b : runD3 q81_2b 0 = [(0, 9, none)] := by decide +kernel

theorem d1_81_2c : runD1 q81_2c 0 = [(0, 9, none)] := by decide +kernel
theorem d2_81_2c : runD2 q81_2c 0 = [(0, 9, none)] := by decide +kernel
theorem d3_81_2c : runD3 q81_2c 0 = [(0, 9, none)] := by decide +kernel

theorem d1_81_2d : runD1 q81_2d 0 = [(0, 9, none)] := by decide +kernel
theorem d2_81_2d : runD2 q81_2d 0 = [(0, 9, none)] := by decide +kernel
theorem d3_81_2d : runD3 q81_2d 0 = [(0, 9, none)] := by decide +kernel

theorem d1_81_2e : runD1 q81_2e 0 = [(0, 9, none)] := by decide +kernel
theorem d2_81_2e : runD2 q81_2e 0 = [(0, 9, none)] := by decide +kernel
theorem d3_81_2e : runD3 q81_2e 0 = [(0, 9, none)] := by decide +kernel

theorem d1_81_2f : runD1 q81_2f 0 = [(0, 9, none)] := by decide +kernel
theorem d2_81_2f : runD2 q81_2f 0 = [(0, 9, none)] := by decide +kernel
theorem d3_81_2f : runD3 q81_2f 0 = [(0, 9, none)] := by decide +kernel

theorem d1_81_2g : runD1 q81_2g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d2_81_2g : runD2 q81_2g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d3_81_2g : runD3 q81_2g 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel

theorem d1_81_2h : runD1 q81_2h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d2_81_2h : runD2 q81_2h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d3_81_2h : runD3 q81_2h 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel

theorem d1_81_2i : runD1 q81_2i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d2_81_2i : runD2 q81_2i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel
theorem d3_81_2i : runD3 q81_2i 0 = [(0, 3, some .secondFractal), (3, 6, some .noGap), (6, 9, none)] := by decide +kernel

-- 078:52 与 067:28 上下两组
theorem d1_78_52      : runD1 q78_52      0 = [(0, 9, none)] := by decide +kernel
theorem d2_78_52      : runD2 q78_52      0 = [(0, 9, none)] := by decide +kernel
theorem d3_78_52      : runD3 q78_52      0 = [(0, 9, none)] := by decide +kernel

theorem d1_67_28_up   : runD1 q67_28_up   0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem d2_67_28_up   : runD2 q67_28_up   0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem d3_67_28_up   : runD3 q67_28_up   0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel

theorem d1_67_28_down : runD1 q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem d2_67_28_down : runD2 q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel
theorem d3_67_28_down : runD3 q67_28_down 0 = [(0, 3, some .noGap), (3, 6, none)] := by decide +kernel

end FM33.Combo.Variants.Table26
