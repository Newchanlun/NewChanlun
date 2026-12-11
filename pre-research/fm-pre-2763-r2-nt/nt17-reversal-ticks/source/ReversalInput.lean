import TowerCover
import ChanLab.Proved.Signal.Certifier
import ChanLab.Proved.Tower.Prefix
import Chan.Defs.Dynamics.Divergence

namespace Reversal
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Tower ChanLab.Signal
set_option maxRecDepth 200000
set_option maxHeartbeats 0

-- 返回各拍的到价，不重复前一组的末价。起拍先到 lo（或 hi），共九摆。
def nine (a b e : ℚ) : List ℚ := [a,b,a,b,a,b,a,b,e]

def body : List ℚ :=
  nine 26 40 30 ++ nine 38 28 36 ++ nine 26 40 29 ++
  [30,26,30,4,27,5,8] ++
  nine 5 10 7 ++ nine 12 6 9 ++ nine 5 10 8

def left : List ℚ := [40] ++ body ++ [28,3,6,3,6,3,6,3,6,2]
def right : List ℚ := (body ++ nine 28 7 11).map (fun p => 42 - min p 39)
def history : List ℚ := left ++ right ++ [32]
def tape : List (Tick ℚ) := history.zipIdx.map (fun (p,i) => ⟨i,p⟩)
theorem clockOK : RawCover.Increasing tape := by unfold RawCover.Increasing; decide +kernel
def base := RawCover.closedBase tape clockOK
abbrev R := carryNineRule.{0} CarryNineParams.default
abbrev dir := CoarseDirPolicy.firstSegment
abbrev pol := CenterPolicy.maxExt
abbrev dec (m o : Nat) := decompAtDepth? pol R dir m o base
end Reversal
