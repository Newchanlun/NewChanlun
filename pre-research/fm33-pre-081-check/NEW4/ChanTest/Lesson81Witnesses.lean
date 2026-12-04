import ChanTest.Lesson81Input

namespace FM33.Lesson81
open Chan.Defs.Base
open FM33.Absorb.Eval (pensOf)

theorem main_case1g_one :
    (segmentTrace .main (pensOf case1g) 0).length = 1 := by decide +kernel

theorem main_case2g_one :
    (segmentTrace .main (pensOf case2g) 0).length = 1 := by decide +kernel

#print axioms main_case1g_one
#print axioms main_case2g_one

end FM33.Lesson81
