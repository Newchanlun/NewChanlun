module

import ChanLab.Proved.TrendType.Upper
import Chan.Proofs.BaseInstanceBasics
import ChanLabTools.TrendTypeLayer
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanLab.Tower ChanLab.TrendType ChanLab.Signal Chan.Proofs.BaseInstanceBasics
namespace ChanLabTools.TrendTypeReadoutCases

/-! #2752 读数回归样例。22 段账本和 3 段严格方向反例取自第 4/6 项独审。
同一输入分别由正式定义与工具求值，避免把未拆原块切点对照当作 TT4 的现行列。 -/

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
private def key : List Nat := [27,29,9,21,16,20,5,15,5,17,14,32,19,25,8,25,18,34,30,45,30,42,23]
private def xs := prices key
private def z0 : Center Nat := (Center.window? xs 1 6).get (by decide +kernel)
private def a0 : AtomicBlock xs := ⟨0,6,by decide +kernel,z0,by decide +kernel,by decide +kernel,by decide +kernel⟩
private def z1 : Center Nat := (Center.window? xs 6 9).get (by decide +kernel)
private def a1 : AtomicBlock xs := ⟨6,9,by decide +kernel,z1,by decide +kernel,by decide +kernel,by decide +kernel⟩
private def z2 : Center Nat := (Center.window? xs 10 17).get (by decide +kernel)
private def a2 : AtomicBlock xs := ⟨9,17,by decide +kernel,z2,by decide +kernel,by decide +kernel,by decide +kernel⟩
private def z3 : Center Nat := (Center.window? xs 17 20).get (by decide +kernel)
private def a3 : AtomicBlock xs := ⟨17,20,by decide +kernel,z3,by decide +kernel,by decide +kernel,by decide +kernel⟩
private def aa := [a0,a1,a2,a3]
private def groups := splitMaximalGroups false aa
private def mup := trendTypeUpperSegs xs groups
private def cup := atomicUpperSegs xs aa
example : settledConfirmedRow 0 xs = [9,20] ∧
    greedyCenters .maxExt xs 0 9 = [z0,z1] ∧ greedyCenters .maxExt xs 9 20 = [z2,z3] ∧
    groups = [[a0],[a1],[a2],[a3]] := by decide +kernel
example : [expandsWith z0 z1, expandsWith z1 z2, expandsWith z2 z3] = [true,true,true] ∧
    (List.range 3).map (absorbedAt mup) = [true,true,false] ∧
    (List.range 3).map (absorbedAt cup) = [true,true,false] ∧
    mup.length = 4 ∧ cup.length = 4 := by decide +kernel
private def x3 := prices [1,3,0,1]
private def z3flat : Center Nat := (Center.window? x3 0 3).get (by decide +kernel)
private def a3flat : AtomicBlock x3 := ⟨0,3,by decide +kernel,z3flat,by decide +kernel,by decide +kernel,by decide +kernel⟩
private def s3flat : AltSeq Nat := ⟨trendTypeUpperSegs x3 (splitMaximalGroups false [a3flat]), by decide +kernel⟩
example : ¬ HasStrictPriceDir s3flat := by unfold HasStrictPriceDir; decide +kernel
example : ¬ (trendTypeUpperSegs x3 (splitMaximalGroups false [a3flat,a3flat])).IsChain
    (fun a b => a.dir ≠ b.dir) := by decide +kernel

/-- 投影后再读下标、长度门与吸收值；不把未满足前提的对当成失败。 -/
private def flags (fs : List ChanLabTools.TrendTypeLayer.ExpansionFlag) :=
  fs.map fun f => (f.idx, f.ready, f.absorbed)

private def t22 := ChanLabTools.TrendTypeLayer.evalKey key.toArray
example : flags t22.expansions.current =
    (List.range 3).map (fun i => (i, decide (3 ≤ cup.length), absorbedAt cup i)) ∧
    flags t22.expansions.merged =
    (List.range 3).map (fun i => (i, decide (3 ≤ mup.length), absorbedAt mup i)) ∧
    t22.currentUpperCuts = [] ∧ t22.mergedUpperCuts = [17] := by decide +kernel

private def t7 := ChanLabTools.TrendTypeLayer.evalKey #[0,1,0,3,2,4,0,1]
example : t7.cuts = [3,6] ∧ t7.currentPairs = 1 ∧ t7.mergedPairs = 1 ∧
    t7.currentAlt ∧ t7.mergedAlt ∧ t7.currentJoined ∧ t7.mergedJoined ∧
    t7.currentZigzag = false ∧ t7.mergedZigzag = false := by decide +kernel

end ChanLabTools.TrendTypeReadoutCases
