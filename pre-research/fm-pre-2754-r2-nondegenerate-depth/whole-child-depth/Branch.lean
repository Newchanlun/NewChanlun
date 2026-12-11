import WholeDepth
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Proofs.CanonicalTower ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.UniversalStream R2.Whole
namespace R2.WholeDeep.Branch
def original := prefixOf x 11
/-- 固定第 11 笔 7/4；右侧 11 段 cell 的首两个报价正好接在 5/2、7/4。 -/
def continuation : List ℚ :=
  ([94,99,97,99,97,98,91,93,91,94] : List ℚ).map (fun p=>5/2+(3/8)*(100-p)) ++ [23/4]
def fork := original ++ continuation
structure RowStamp where
  marks : List Nat
  source : Option (List (Nat×Nat×Option TrendKind))
  chosen : Option (List (Nat×Nat×Option TrendKind))
  deriving DecidableEq
def desc (ps:List ℚ) : RowStamp :=
  let s:=Stage.bottom (closedTicks ps)
  let ms:=R2.Whole.marks rule 0 s.items
  let src := (netBank s.items ms).map fun fs=>fs.map (fun (f:Finished s.items)=>(f.first,f.stop,classifyTrend f))
  let out:=(result 0 s).map fun (_,fs)=>fs.map (fun (f:Finished s.items)=>(f.first,f.stop,classifyTrend f))
  ⟨ms,src,out⟩
set_option maxRecDepth 56000
set_option maxHeartbeats 4000000
theorem forked : original <+: fork ∧
 desc original=⟨[0,9],some [(0,9,some .uptrend)],some [(0,9,some .uptrend)]⟩ ∧
 desc fork=⟨[0,9,20],some [(0,9,some .uptrend),(9,20,some .uptrend)],some [(0,20,some .uptrend)]⟩ := by
 refine ⟨List.prefix_append _ _,?_⟩
 decide +kernel
theorem sameStart :
    original <+: prefixOf x 20 ∧ original.length=11 ∧ fork.length=22 ∧
    desc (prefixOf x 20)=⟨[0,9,18],some [(0,9,some .uptrend),(9,18,some .downtrend)],
      some [(0,9,some .uptrend),(9,18,some .downtrend)]⟩ := by
  constructor
  · exact prefixMono x (by decide : 11≤20)
  · decide +kernel
#print axioms forked
#print axioms sameStart
end R2.WholeDeep.Branch
