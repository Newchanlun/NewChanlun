import TO43.Quantifier
open TO43
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000
example : ((readRaw (tape.take 1196)).buyKey.map fun e => (e.cut,e.gg)) = some (5,19000) := by
  decide +kernel
