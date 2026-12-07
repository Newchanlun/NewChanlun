import Sample
open Sweep
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
example : data.length = 34 ∧ judges.length = 3 ∧ policies.length = 14 ∧
    (data.map (fun d => (d.steps.length + 2) * judges.length)).sum = 1998 := by decide +kernel
