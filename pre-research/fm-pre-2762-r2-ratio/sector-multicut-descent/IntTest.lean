import Fast
namespace Multi.Fast
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def ints : List ℤ := [2550,2555,2560,2565,2570]
def tall := gener times (small 2565 2565)
def short := gener times (small 2555 2570)
def correct (a b : ℤ) := gener times (small a b) == if 2560<a ∧ 2560<b then tall else short
theorem labelTall : tall.full.branch = some .separatedUp := by decide +kernel
theorem labelShort : short.full.branch = some .expansionUp := by decide +kernel
end Multi.Fast
