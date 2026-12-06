import ChanExplore.PenBridgeSegLand
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open ChanExplore.PenBridgeSegLand
namespace EntryCompare
-- 第六步独审的 81_2g 点列整体乘四，以整数精确表示。
def bars : List (Bar Int) := ([6,0,3,6,9,12,10,8,6,4,11,18,25,32,29,26,23,20,22,24,26,28,24,20,16,12,15,18,21,24,23,22,21,20,24,28,32,36,28] : List Int).map fun p => ⟨p,p,le_rfl⟩
def old := ((segmentBase ⟨.up⟩ oldPenRule 0 .main).build bars).seq.items
def cand := ((patchedSegmentBase ⟨.up⟩ oldPenRule 0 .main).build bars).seq.items
#eval (old.length,cand.length)
example : old.length = 1 ∧ cand.length = 3 := by decide +kernel
end EntryCompare
