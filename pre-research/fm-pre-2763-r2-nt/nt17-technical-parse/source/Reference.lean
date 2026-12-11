module
public import Market

@[expose] public section
namespace Technical
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Signal ChanLab.Tower
open ChanLab.Signal.NT17Reversal (history)
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- 只作逐字段比对与内核算塔的紧凑证书，不作解析器的输入。 -/
def certSeg (ab : ℚ × ℚ) (i : Nat) : Seg ℚ :=
  let a := ab.1
  let b := ab.2
  ⟨if a < b then .up else .down, ⟨min a b,max a b,(min_le_left _ _).trans (le_max_left _ _)⟩,
   ⟨4+12*i,4+12*(i+1),by omega⟩,a,b,
   ⟨min_le_left _ _,le_max_left _ _⟩,⟨min_le_right _ _,le_max_right _ _⟩⟩
def certFull : List (Seg ℚ) := (history.zip history.tail).zipIdx.map (fun (ab,i) => certSeg ab i)
def base : AltSeq ℚ := ⟨certFull.take 141, by decide +kernel⟩
def zig : Zigzag ℚ := ⟨base, by decide +kernel⟩
abbrev rule := carryNineRule.{0} CarryNineParams.default
abbrev coarseDir := CoarseDirPolicy.firstSegment
abbrev centerPolicy := CenterPolicy.maxExt
end Technical
