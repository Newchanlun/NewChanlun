module
public import Data
@[expose] public section
namespace Technical.Kernel
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem norm_eq : norm quotes = bars := by decide +kernel
theorem scan_eq : scanLocalFractals bars = fs := by decide +kernel
end Technical.Kernel
