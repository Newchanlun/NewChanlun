import Reference
open Technical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem rawToCert : closed quotes = base := by decide +kernel
#print axioms rawToCert
