import Receipt
namespace Multi.Logged
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem validReplay : ready = true := by decide +kernel
end Multi.Logged
