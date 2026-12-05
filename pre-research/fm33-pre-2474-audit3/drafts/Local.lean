import ChanTest.Reconcile7179Witnesses
open Chan.Defs.Base Chan.Defs.Alt FM33.Reconcile7179 FM33.Reconcile7179.Witnesses FM33.Table2474
-- 整列共端的局部观察器可以只有两笔前史，不够组成前段。
example :
    let ps := (pensOfRat (toRatList v_tie_6)).drop 1
    ps.length = 5 ∧ ps.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
    Rule71 .up ps 2 = true ∧
    segmentBreak .main .up (ps.take 2) (ps.drop 2) = some .noGap ∧
    FM33.Combo.breakPure81 .up (ps.take 2) (ps.drop 2) = none := by decide +kernel

def distinctSweep : List Int := [0,4,1,9,3,8,-1,7,5]
example :
    let ps := pensOfRat (toRatList distinctSweep)
    distinctSweep.Nodup ∧ ps.length = 8 ∧
    FM33.Combo.breakPure81 .up (ps.take 3) (ps.drop 3) = some .noGap ∧
    (reduceBAfterAt .up ps 3).map (fun p => (p.2.2, rule71After .up p.1)) = some (2,false) := by decide +kernel
example :
    let ps := (pensOfRat (toRatList distinctSweep)).drop 1
    ps.length = 7 ∧ ps.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
    FM33.Combo.breakPure81 .up (ps.take 2) (ps.drop 2) = some .noGap ∧
    (reduceBAfterAt .up ps 2).map (fun p => (p.2.2, rule71After .up p.1)) = some (2,false) := by decide +kernel

