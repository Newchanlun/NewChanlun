import Examples
namespace QSC.Markets
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
theorem critical_words :
    localWord A = some [(81,85,true),(89,93,true),(81,89,false)] ∧
    localWord B = some [(81,85,true),(89,93,true),(81,89,true),(93,85,true)] := by decide +kernel
theorem critical_receivers :
    localCheck = some (some 0,some 2,false,false,false) := by decide +kernel
end QSC.Markets
