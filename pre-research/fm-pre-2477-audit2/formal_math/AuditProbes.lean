import ChanExplore.Step2477.Witnesses
import ChanExplore.Step2477.CrossCheck
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open ChanExplore.Step2477 ChanExplore.Step2477.CrossCheck
open Chan.Proofs.Fm10bExpandBranch
def bits (xs : List (Seg Nat)) (i j : Nat) := candParams.map fun p => (candRule p.1 p.2.1 p.2.2).confirmed 0 xs [] i j
def hits (xs : List (Seg Nat)) (seed : Nat) := candParams.map fun p =>
  (onlineScanHitCand? p.1 p.2.1 p.2.2 xs seed false).map fun (t,h) =>
    (t,h.k,h.cutEnd,h.branch == CloseBranch.viaExpand,h.hasExp)
def centerData (xs : List (Seg Nat)) (s : Nat) := (Center.window? xs s (s + extRun xs s)).map fun z =>
  (z.start,z.stop,z.core.lo,z.core.hi,z.zZone.hull.lo,z.zZone.hull.hi,z.destroyed xs)
def wInterior : List (Seg Nat) :=
  [mkS .down 2 4 0,mkS .up 2 8 1,mkS .down 0 4 2,mkS .up 6 8 3,
   mkS .down 3 10 4,mkS .up 4 10 5,mkS .down 8 10 6]
example : bits wInterior 0 3 = [true,true,true,false,true,true,true] ∧
    (Center.window? wInterior 0 3).any (fun z => !z.destroyed wInterior) = true := by decide +kernel
#eval [(w_C1_C13_only,3),(w_oppSide_only,3),(w_noThird_all6,3),(w_C0_vs_Z5,4),(w_C3_lt_Z5S,4)].map (fun (xs,j) => bits xs 0 j)
#eval [w_noThird_all6, wInterior,w_skipStrict_all4].map (fun xs => (hits xs 0,[0,3,4,6].map (centerData xs)))
#eval candParams.map fun p => candWinnerFast p w_skipStrict_all4 3
#eval [false,true].map fun b => (firstBreakOrExpand? wInterior 0 b, firstOnlineBreakOrExpand? wInterior 0 b)
#eval wInterior.IsChain (fun a b => a.dir ≠ b.dir) |> decide
#eval (btcSegs.zip btcSegs.tail).countP fun (a,b) => a.zigEnd != b.zigStart
