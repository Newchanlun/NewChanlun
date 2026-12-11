import ChanLab.Proved.Signal.Certifier
import ChanLab.Proved.Tower.Prefix
import Chan.Defs.Dynamics.Divergence

namespace NT17
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Signal ChanLab.Tower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- 每个原始段给出四个连续报价：首价、首摆到达价、下一价、末价。 -/
structure Trace where
  a : ℚ
  b : ℚ
  c : ℚ
  e : ℚ
deriving DecidableEq

def Trace.seg (q : Trace) (i : Nat) : Seg ℚ :=
  let lo := min (min q.a q.e) (min q.b q.c)
  let hi := max (max q.a q.e) (max q.b q.c)
  have ha : lo ≤ q.a := (min_le_left _ _).trans (min_le_left _ _)
  have he : lo ≤ q.e := (min_le_left _ _).trans (min_le_right _ _)
  have hA : q.a ≤ hi := (le_max_left _ _).trans (le_max_left _ _)
  have hE : q.e ≤ hi := (le_max_right _ _).trans (le_max_left _ _)
  Seg.ofBounds (if q.a < q.b then .up else .down) ⟨lo, hi, ha.trans hA⟩
    ⟨3*i, 3*(i+1), by omega⟩ q.a q.e ⟨ha,hA⟩ ⟨he,hE⟩

def motif : List Trace :=
  [⟨40,26,35,30⟩, ⟨30,38,28,36⟩, ⟨36,26,40,29⟩,
   ⟨29,30,4,8⟩, ⟨8,5,10,7⟩, ⟨7,12,6,9⟩,
   ⟨9,5,10,8⟩, ⟨8,28,7,11⟩]

/-- 同一有向八段先高 29、再按原价重复；最后一段只供观测，不成块。 -/
def traces : List Trace :=
  motif.map (fun q => ⟨q.a+29,q.b+29,q.c+29,q.e+29⟩) ++ motif ++ [⟨11,7,12,9⟩]

def history : List ℚ := [69] ++ traces.flatMap (fun q => [q.b,q.c,q.e])
def base : AltSeq ℚ := ⟨traces.zipIdx.map (fun (q,i) => q.seg i), by decide +kernel⟩
abbrev R := carryNineRule.{0} CarryNineParams.default
abbrev dir := CoarseDirPolicy.firstSegment
abbrev pol := CenterPolicy.maxExt
abbrev dec (m o : Nat) := decompAtDepth? pol R dir m o base
end NT17
