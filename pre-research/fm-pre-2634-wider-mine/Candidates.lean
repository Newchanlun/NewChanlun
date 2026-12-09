import Chan.Proofs.CleanSplitBase
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.SymmetryBasics
import Chan.Proofs.SameLevelSearchLead
import ChanLab.Proved.Tower.RowInvariance
import ChanLab.Proved.Tower.WiderInvariance

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level
set_option autoImplicit false
universe u

def sm_iff_pSeed_p0_to_pWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+0) = true)) ↔ (((Center.window? xs (i+0) (i+0+3)).isSome = true)))

def sm_iff_pSeed_p0_to_pTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+0) = true)) ↔ ((overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))))

def sm_iff_pSeed_p0_to_pEndOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+0) = true)) ↔ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)))

def sm_iff_pSeed_p0_to_pSame0HasW6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+0) = true)) ↔ (((ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)))

def sm_iff_pSeed_p0_to_pExtRunGe3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+0) = true)) ↔ ((3 ≤ extRun xs (i+0))))

def sm_iff_pSeed_p1_to_pWindow3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+1) = true)) ↔ (((Center.window? xs (i+1) (i+1+3)).isSome = true)))

def sm_iff_pSeed_p1_to_pTriple_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+1) = true)) ↔ ((overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))))

def sm_iff_pSeed_p1_to_pEndOverlap_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+1) = true)) ↔ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)))

def sm_iff_pSeed_p1_to_pExtRunGe3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+1) = true)) ↔ ((3 ≤ extRun xs (i+1))))

def sm_iff_pSeed_p1_to_nWiderConfW4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+1) = true)) ↔ (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 4)).head?.isSome = true)))

def sm_iff_pSeed_p1_to_nWiderConfW5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+1) = true)) ↔ (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 5)).head?.isSome = true)))

def sm_iff_pSeed_p1_to_nWiderConfW6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+1) = true)) ↔ (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 6)).head?.isSome = true)))

def sm_iff_pSeed_p1_to_nCarryHasW4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+1) = true)) ↔ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head?.isSome = true)))

def sm_iff_pSeed_p1_to_nCarryLen3W6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+1) = true)) ↔ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = some 3)))

def sm_iff_pSeed_p1_to_nCarryLen3W7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+1) = true)) ↔ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = some 3)))

def sm_iff_pSeed_p1_to_nWiderOnlyW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+1) = true)) ↔ (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 7)).head?.isSome = true ∧ (ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7)).head?.isNone = true)))

def sm_iff_pSeed_p1_to_nWiderOnlyW8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+1) = true)) ↔ (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true ∧ (ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8)).head?.isNone = true)))

def sm_iff_pSeed_p2_to_pWindow3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+2) = true)) ↔ (((Center.window? xs (i+2) (i+2+3)).isSome = true)))

def sm_iff_pSeed_p2_to_pTriple_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+2) = true)) ↔ ((overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))))

def sm_iff_pSeed_p2_to_pEndOverlap_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+2) = true)) ↔ ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)))

def sm_iff_pSeed_p2_to_pExtRunGe3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+2) = true)) ↔ ((3 ≤ extRun xs (i+2))))

def sm_iff_pSeed_p3_to_pWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+3) = true)) ↔ (((Center.window? xs (i+3) (i+3+3)).isSome = true)))

def sm_iff_pSeed_p3_to_pTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+3) = true)) ↔ ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))))

def sm_iff_pSeed_p3_to_pEndOverlap_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+3) = true)) ↔ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)))

def sm_iff_pSeed_p3_to_pExtRunGe3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((Center.CanSeedCenter xs (i+3) = true)) ↔ ((3 ≤ extRun xs (i+3))))

def sm_iff_pExtendsWith_p0_to_pExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ↔ ((4 ≤ extRun xs (i+0))))

def sm_iff_pExtendsWith_p1_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ↔ ((4 ≤ extRun xs (i+1))))

def sm_iff_pExtendsWith_p2_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ↔ ((4 ≤ extRun xs (i+2))))

def sm_iff_pExtendsWith_p3_to_pExtRunGe4_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ↔ ((4 ≤ extRun xs (i+3))))

def sm_iff_pCoresOverlap_p0_to_pExtRunGe6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False)) ↔ ((6 ≤ extRun xs (i+0))))

def sm_iff_pWiderConfW4_p0_to_pWiderConfW5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 4)).head?.isSome = true)) ↔ (((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 5)).head?.isSome = true)))

def sm_iff_pWiderConfW4_p0_to_pWiderConfW6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 4)).head?.isSome = true)) ↔ (((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 6)).head?.isSome = true)))

def sm_iff_pWiderConfW4_p0_to_pCarryHasW4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 4)).head?.isSome = true)) ↔ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head?.isSome = true)))

def sm_iff_pWiderConfW4_p0_to_pCarryLen3W6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 4)).head?.isSome = true)) ↔ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = some 3)))

def sm_iff_pWiderConfW4_p0_to_pCarryLen3W7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 4)).head?.isSome = true)) ↔ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = some 3)))

def sm_iff_pWiderConfW4_p0_to_pWiderOnlyW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 4)).head?.isSome = true)) ↔ (((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 7)).head?.isSome = true ∧ (ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7)).head?.isNone = true)))

def sm_iff_pWiderConfW4_p0_to_pWiderOnlyW8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 4)).head?.isSome = true)) ↔ (((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true ∧ (ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8)).head?.isNone = true)))

def sm_iff_pWiderConfW4_p0_to_nWindow3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 4)).head?.isSome = true)) ↔ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)))

def sm_iff_pWiderConfW4_p0_to_nTriple_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 4)).head?.isSome = true)) ↔ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))))

def sm_iff_pWiderConfW4_p0_to_nEndOverlap_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 4)).head?.isSome = true)) ↔ (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)))

def sm_iff_pWiderConfW4_p0_to_nExtRunGe3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 4)).head?.isSome = true)) ↔ (¬ (3 ≤ extRun xs (i+1))))

def sm_iff_pCarryLen5W6_p0_to_pCarryLen5W7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = some 5)) ↔ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = some 5)))

def sm_iff_pCarryLen5W6_p0_to_pNoCapLen5W6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = some 5)) ↔ (((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head? = some 5)))

def sm_iff_pCarryLen5W6_p0_to_nCarryStableW5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = some 5)) ↔ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)))

def sm_iff_pCarryLen5W6_p0_to_nNoCapStableW5_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = some 5)) ↔ (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)))

def sm_iff_pCarryStableW5_p0_to_pNoCapStableW5_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) ↔ (((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)))

def sm_iff_pCarryStableW5_p0_to_nCarryLen5W7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) ↔ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = some 5)))

def sm_iff_pCarryStableW5_p0_to_nNoCapLen5W6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) ↔ (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head? = some 5)))

def sm_iff_pLeavesDown_p0_to_pGapDown2_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ↔ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)))

def sm_iff_pLeavesUp_p0_to_pGapUp2_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ↔ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)))

def sm_iff_pLeavesDown_p1_to_pGapDown2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ↔ ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)))

def sm_iff_pLeavesUp_p1_to_pGapUp2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ↔ ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)))

def sm_iff_pLeavesDown_p2_to_pGapDown2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ↔ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)))

def sm_iff_pLeavesUp_p2_to_pGapUp2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ↔ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)))

def sm_implies_pGapDown2_p0_to_nSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nSeed_p0_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nSeed_p1_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtendsWith_p0_to_nLeavesDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nSeed_p2_to_nCarryStableW4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?))

def sm_implies_pCarryStableW4_p0_to_nNoCapHasW5_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true))

def sm_implies_nCarryStableW4_p0_to_nExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) → (¬ (5 ≤ extRun xs (i+0)))

def sm_implies_nExtendsWith_p0_to_nExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (5 ≤ extRun xs (i+0)))

def sm_implies_nExtendsWith_p1_to_nExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (5 ≤ extRun xs (i+0)))

def sm_implies_nSeed_p0_to_nContains1_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nSeed_p1_to_nCarryEqNoCapW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?))

def sm_implies_nCarryEqSame0W6_p0_to_pSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?)) → ((Center.CanSeedCenter xs (i+1) = true))

def sm_implies_nCarryEqNoCapW6_p0_to_nExtendsWith_p1 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nCarryEqNoCapW6_p0_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nCarryStableW5_p0_to_pNoCapHasW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) → (((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?.isSome = true))

def sm_implies_nContains1_p1_to_pSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → ((Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nCarryHasW6_p0_to_pCarryStableW4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?))

def sm_implies_nCarryHasW6_p0_to_pCarryStableW5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?))

def sm_implies_nCarryHasW6_p0_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nCarryHasW6_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nCarryEqNoCapW6_p0_to_nCoresOverlap_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False))

def sm_implies_nCarryStableW4_p0_to_nCoresOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False))

def sm_implies_nCarryStableW5_p0_to_nCoresOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False))

def sm_implies_nExtRunGe5_p0_to_nCoresOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False))

def sm_implies_nExtendsWith_p2_to_nCoresOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False))

def sm_implies_pCoresOverlap_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pCoresOverlap_p0_to_nNoCapHasW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?.isSome = true))

def sm_implies_nSeed_p1_to_pWiderConfW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+1) = true)) → (((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_nNoCapStableW6_p0_to_nCarryStableW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?)) → (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?))

def sm_implies_pExtRunGe5_p0_to_nWiderConfW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((5 ≤ extRun xs (i+0))) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_nCarryStableW5_p0_to_pNoCapHasW7_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) → (((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?.isSome = true))

def sm_implies_nNoCapHasW7_p0_to_pNoCapStableW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) → (((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?))

def sm_implies_nContains1_p0_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nContains1_p1_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nCarryHasW7_p0_to_pCarryStableW4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) → (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?))

def sm_implies_nCarryHasW7_p0_to_pCarryStableW5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) → (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?))

def sm_implies_nCarryHasW7_p0_to_pCarryStableW6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) → (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?))

def sm_implies_nCarryHasW7_p0_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nCarryHasW7_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nCarryEqNoCapW6_p0_to_nExtRunGe7_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (7 ≤ extRun xs (i+0)))

def sm_implies_nCarryStableW4_p0_to_nExtRunGe7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) → (¬ (7 ≤ extRun xs (i+0)))

def sm_implies_nCarryStableW5_p0_to_nExtRunGe7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (7 ≤ extRun xs (i+0)))

def sm_implies_nCarryStableW6_p0_to_nExtRunGe7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?)) → (¬ (7 ≤ extRun xs (i+0)))

def sm_implies_nCoresOverlap_p0_to_nExtRunGe7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False)) → (¬ (7 ≤ extRun xs (i+0)))

def sm_implies_pExtRunGe7_p0_to_nNoCapHasW7_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((7 ≤ extRun xs (i+0))) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?.isSome = true))

def sm_implies_nExtendsWith_p0_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nSeed_p1_to_pWiderConfW8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+1) = true)) → (((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true))

def sm_implies_pCoresOverlap_p0_to_nWiderConfW8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False)) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true))

def sm_implies_nCarryEqNoCapW6_p0_to_nExtRunGe8_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (8 ≤ extRun xs (i+0)))

def sm_implies_nCarryStableW4_p0_to_nExtRunGe8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) → (¬ (8 ≤ extRun xs (i+0)))

def sm_implies_nCarryStableW5_p0_to_nExtRunGe8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (8 ≤ extRun xs (i+0)))

def sm_implies_nCarryStableW6_p0_to_nExtRunGe8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?)) → (¬ (8 ≤ extRun xs (i+0)))

def sm_implies_nCarryStableW7_p0_to_nExtRunGe8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) → (¬ (8 ≤ extRun xs (i+0)))

def sm_implies_nCoresOverlap_p0_to_nExtRunGe8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False)) → (¬ (8 ≤ extRun xs (i+0)))

def sm_implies_nExtRunGe7_p0_to_nExtRunGe8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (7 ≤ extRun xs (i+0))) → (¬ (8 ≤ extRun xs (i+0)))

def sm_implies_pCarryHasW6_p0_to_nCoresOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False))

def sm_implies_pCarryHasW7_p0_to_nExtRunGe7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) → (¬ (7 ≤ extRun xs (i+0)))

def sm_implies_nCarryEqNoCapW6_p0_to_nNoCapHasW7_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?.isSome = true))

def sm_implies_nCarryHasW7_p0_to_nNoCapHasW7_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?.isSome = true))

def sm_implies_nCarryEqNoCapW6_p0_to_nNoCapHasW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?.isSome = true))

def sm_implies_nCarryHasW6_p0_to_nNoCapHasW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?.isSome = true))

def sm_implies_nCarryHasW7_p0_to_nCarryHasW6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) → (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true))

def sm_implies_nNoCapStableW6_p0_to_nCarryHasW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?)) → (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true))

def sm_implies_nNoCapHasW7_p0_to_nNoCapHasW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?.isSome = true))

def sm_implies_nCarryStableW4_p0_to_pContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) → ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nCarryStableW4_p0_to_pSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) → ((Center.CanSeedCenter xs (i+1) = true))

def sm_implies_nCarryStableW5_p0_to_pCarryStableW6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) → (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?))

def sm_implies_nCarryStableW6_p0_to_pNoCapHasW7_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?)) → (((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?.isSome = true))

def sm_implies_nCarryStableW6_p0_to_pSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?)) → ((Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nExtendsWith_p0_to_nNoCapHasW5_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true))

def sm_implies_nCarryStableW5_p0_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nCarryHasW6_p0_to_nWiderConfW8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true))

def sm_implies_nCarryStableW4_p0_to_nCarryEqSame0W6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) → (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?))

def sm_implies_nCarryStableW5_p0_to_nCarryEqSame0W6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?))

def sm_implies_pCarryEqSame0W6_p0_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pCarryEqSame0W6_p0_to_nCoresOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False))

def sm_implies_pCarryEqSame0W6_p0_to_nExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (5 ≤ extRun xs (i+0)))

def sm_implies_pCarryEqSame0W6_p0_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pCarryEqSame0W6_p0_to_nNoCapHasW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?.isSome = true))

def sm_implies_nCarryHasW6_p0_to_nWiderConfW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_nCarryStableW5_p0_to_nWiderConfW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_nSeed_p0_to_nWiderConfW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_nCarryStableW4_p0_to_nCarryLen5W6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) → (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = some 5))

def sm_implies_nCarryEqNoCapW6_p0_to_nBreakW7Down_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False))

def sm_implies_nCarryHasW7_p0_to_nBreakW7Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) → (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False))

def sm_implies_nExtendsWith_p0_to_nBreakW7Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False))

def sm_implies_nNoCapHasW7_p0_to_nBreakW7Down_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) → (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False))

def sm_implies_pBreakW7Down_p0_to_nBreakW7Up_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) → (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .up (xs.take (i+7))).isSome = true | none => False))

def sm_implies_pBreakW7Down_p0_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pBreakW7Down_p0_to_nLeavesUp_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pBreakW7Down_p0_to_nLeavesUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pBreakW7Down_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nCarryHasW6_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nNoCapHasW6_p0_to_nNoCapHasW5_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true))

def sm_implies_nSeed_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nSeed_p3_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExpansionDown_p0_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExpansionDown_p0_to_nLeavesUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pExpansionDown_p0_to_nLeavesUp_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nCarryEqNoCapW6_p0_to_nCarryConfW8_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8)).head?.isSome = true))

def sm_implies_nCarryHasW6_p0_to_nCarryConfW8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8)).head?.isSome = true))

def sm_implies_nNoCapHasW6_p0_to_nCarryConfW8_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8)).head?.isSome = true))

def sm_implies_nWiderConfW8_p0_to_nCarryConfW8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true)) → (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8)).head?.isSome = true))

def sm_implies_nCarryStableW7_p0_to_pNoCapStableW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) → (((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?))

def sm_implies_nCarryStableW7_p0_to_pSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) → ((Center.CanSeedCenter xs (i+1) = true))

def sm_implies_nCarryStableW6_p0_to_pCarryStableW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?)) → (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?))

def sm_implies_nCarryStableW7_p0_to_nWiderConfW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_nWiderConfW8_p0_to_nWiderConfW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true)) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_nCarryEqNoCapW6_p0_to_nCarryConfW7_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_nCarryHasW6_p0_to_nCarryConfW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_nCarryStableW5_p0_to_nCarryConfW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_nContains1_p3_to_nCarryConfW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_nExtendsWith_p0_to_nCarryConfW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_nExtendsWith_p3_to_nCarryConfW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_nNoCapHasW5_p0_to_nCarryConfW7_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)) → (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_nWiderConfW7_p0_to_nCarryConfW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 7)).head?.isSome = true)) → (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_pCarryConfW7_p0_to_nCarryStableW6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7)).head?.isSome = true)) → (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?))

def sm_implies_nContains1_p3_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_nExtendsWith_p0_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_nNoCapHasW5_p0_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_nUp_p0_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_pBreak4Down_p0_to_nLeavesUp_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nUp_p0_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_pCarryLen5W6_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = some 5)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nSeed_p0_to_nLeavesDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pLeavesDown_p0_to_nLeavesUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExpansionDown_p0_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_pBreak4Down_p0_to_nBreak5Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False))

def sm_implies_pBreak4Down_p0_to_nBreak5Up_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .up (xs.take (i+6))).isSome = true | none => False))

def sm_implies_nCarryConfW8_p0_to_nCarryConfW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8)).head?.isSome = true)) → (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_nCarryEqNoCapW6_p0_to_nBreak5Down_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False))

def sm_implies_nCarryHasW6_p0_to_nBreak5Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False))

def sm_implies_nCarryLen5W6_p0_to_nBreak5Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = some 5)) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False))

def sm_implies_nExtRunGe5_p0_to_nBreak5Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False))

def sm_implies_nUp_p0_to_nBreak5Up_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False)) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .up (xs.take (i+6))).isSome = true | none => False))

def sm_implies_pBreak5Down_p0_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nBreakW7Down_p0_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_nUp_p0_to_nLeavesUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nCarryEqNoCapW6_p0_to_pCarryStableW7_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)) → (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?))

def sm_implies_nBreakW7Down_p0_to_nBreak5Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False))

def sm_implies_nGapDown2_p0_and_nGapUp2_p0_to_pSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nExtendsWith_p0_and_pSeed_p0_to_nSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+0) = true)) → (¬ (Center.CanSeedCenter xs (i+1) = true))

def sm_implies_nBreak4Down_p0_and_nGapDown2_p0_to_nLeavesDown_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nBreak4Down_p0_and_nBreak4Up_p0_to_nNoCapHasW5_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .up (xs.take (i+5))).isSome = true | none => False)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true))

def sm_implies_nExtRunGe5_p0_and_pCarryStableW4_p0_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExpansionDown_p0_and_nLeavesDown_p2_to_nBreak5Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False))

def sm_implies_nExpansionDown_p0_and_nLeavesDown_p2_to_nLeavesDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nLeavesDown_p0_and_pCarryStableW5_p0_to_nLeavesDown_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nSeed_p3_and_pCarryStableW5_p0_to_nSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+3) = true)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (Center.CanSeedCenter xs (i+1) = true))

def sm_implies_nNoCapHasW5_p0_and_pCarryStableW5_p0_to_nNoCapHasW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?.isSome = true))

def sm_implies_nExtendsWith_p2_and_pCarryStableW5_p0_to_nExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nLeavesDown_p0_and_nNoCapHasW6_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nCarryEqSame0W6_p0_and_nCarryHasW6_p0_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?)) ∧ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nCarryEqSame0W6_p0_and_nCarryHasW6_p0_to_pCoresOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?)) ∧ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False))

def sm_implies_nCoresOverlap_p0_and_pCarryStableW5_p0_to_nExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (5 ≤ extRun xs (i+0)))

def sm_implies_nCarryConfW7_p0_and_pSeed_p1_to_nWiderConfW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7)).head?.isSome = true)) ∧ ((Center.CanSeedCenter xs (i+1) = true)) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_nBreakW7Down_p0_and_nLeavesDown_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nCarryStableW4_p0_and_pContains1_p0_to_nSeed_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) ∧ ((match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+2) = true))

def sm_implies_nCarryStableW6_p0_and_pCarryStableW4_p0_to_nNoCapStableW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?))

def sm_implies_nExtRunGe5_p0_and_pContains1_p0_to_nExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) ∧ ((match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nContains2_p0_and_pContains1_p0_to_nContains1_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pCarryStableW4_p0_and_pContains1_p1_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) ∧ ((match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nCarryStableW5_p0_and_pContains1_p1_to_nSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) ∧ ((match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nCarryHasW6_p0_and_nNoCapHasW7_p0_to_nCarryHasW7_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) ∧ (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) → (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true))

def sm_implies_nContains1_p1_and_nNoCapHasW5_p0_to_pSeed_p2 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)) → ((Center.CanSeedCenter xs (i+2) = true))

def sm_implies_nCarryEqSame0W6_p0_and_nCarryHasW7_p0_to_pExtRunGe7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?)) ∧ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) → ((7 ≤ extRun xs (i+0)))

def sm_implies_nExtRunGe7_p0_and_pCarryStableW6_p0_to_nCoresOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (7 ≤ extRun xs (i+0))) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False))

def sm_implies_nBreak4Down_p0_and_nUp_p1_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ (¬ (match xs[i+1]? with | some s => s.dir = .up | none => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nCarryConfW8_p0_and_nLeavesDown_p1_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8)).head?.isSome = true)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_nCarryConfW8_p0_and_nWiderConfW7_p0_to_nWiderConfW8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8)).head?.isSome = true)) ∧ (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 7)).head?.isSome = true)) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true))

def sm_implies_nCarryConfW8_p0_and_pSeed_p1_to_nWiderConfW8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8)).head?.isSome = true)) ∧ ((Center.CanSeedCenter xs (i+1) = true)) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true))

def sm_implies_nBreak5Down_p0_and_nUp_p0_to_nBreakW7Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False)) ∧ (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False)) → (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False))

def sm_implies_pCarryStableW7_p0_and_pExtRunGe5_p0_to_nWiderConfW8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) ∧ ((5 ≤ extRun xs (i+0))) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true))

def sm_implies_nExtRunGe8_p0_and_pCarryStableW7_p0_to_nExtRunGe7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (8 ≤ extRun xs (i+0))) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) → (¬ (7 ≤ extRun xs (i+0)))

def sm_implies_nCoresOverlap_p0_and_pContains2_p0_to_nExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nCarryHasW7_p0_and_nContains1_p2_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) ∧ (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nCarryHasW7_p0_and_nContains1_p2_to_pExtendsWith_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) ∧ (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nNoCapHasW7_p0_and_pCarryEqNoCapW6_p0_to_nCarryHasW7_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true))

def sm_implies_nNoCapHasW6_p0_and_pCarryEqNoCapW6_p0_to_nCarryHasW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true))

def sm_implies_nCarryHasW6_p0_and_pCarryHasW7_p0_to_nNoCapStableW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?))

def sm_implies_nExtRunGe5_p0_and_nNoCapHasW5_p0_to_nContains2_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) ∧ (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe5_p0_and_nNoCapHasW5_p0_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) ∧ (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe5_p0_and_pContains1_p2_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) ∧ ((match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nBreak4Down_p0_and_nExtRunGe5_p0_to_nBreakW7Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ (¬ (5 ≤ extRun xs (i+0))) → (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False))

def sm_implies_nExtendsWith_p2_and_pCarryEqSame0W6_p0_to_nSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (Center.CanSeedCenter xs (i+1) = true))

def sm_implies_nCarryEqSame0W6_p0_and_nCarryStableW6_p0_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?)) ∧ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p0_and_pNoCapHasW6_p0_to_nSeed_p3 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → (¬ (Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nSeed_p0_and_pCarryHasW6_p0_to_nExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+0) = true)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nLeavesDown_p1_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_nExtendsWith_p1_and_nLeavesDown_p1_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nBreak4Down_p0_and_nExtendsWith_p2_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtendsWith_p0_and_nLeavesDown_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nLeavesDown_p1_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_nBreak4Down_p0_and_nCarryStableW6_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nBreak4Down_p0_and_nCarryStableW6_p0_to_nLeavesDown_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nLeavesDown_p2_to_nBreak5Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False))

def sm_implies_nContains1_p1_and_nCoresOverlap_p0_to_pNoCapStableW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False)) → (((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?))

def sm_implies_nCarryStableW5_p0_and_nContains1_p1_to_pExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) ∧ (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → ((5 ≤ extRun xs (i+0)))

def sm_implies_nExtendsWith_p1_and_nLeavesDown_p0_to_nLeavesDown_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nCarryStableW4_p0_and_nLeavesDown_p1_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nSeed_p0_and_pSeed_p3_to_nWiderConfW8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+0) = true)) ∧ ((Center.CanSeedCenter xs (i+3) = true)) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true))

def sm_implies_nContains2_p3_and_pCarryLen5W6_p0_to_nContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = some 5)) → (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pCarryEqSame0W6_p0_and_pCarryStableW6_p0_to_nNoCapHasW7_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?.isSome = true))

def sm_implies_nBreak4Down_p0_and_nCarryStableW7_p0_to_nLeavesDown_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nBreak4Down_p0_and_nCarryStableW7_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nCarryStableW7_p0_and_nLeavesDown_p3_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) ∧ (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_nExtendsWith_p3_and_nLeavesDown_p2_to_nBreak5Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False))

def sm_implies_nSeed_p0_and_pCarryStableW5_p0_to_nWiderConfW8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+0) = true)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true))

def sm_implies_nCarryStableW5_p0_and_pCarryStableW7_p0_to_nWiderConfW8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true))

def sm_implies_nSeed_p0_and_pCarryStableW7_p0_to_nWiderConfW8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+0) = true)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true))

def sm_implies_nWiderConfW7_p0_and_pCarryStableW7_p0_to_nWiderConfW8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 7)).head?.isSome = true)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true))

def sm_implies_nExtendsWith_p3_and_nLeavesDown_p3_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_nNoCapHasW6_p0_and_pCarryStableW6_p0_to_nNoCapHasW7_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?.isSome = true)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?.isSome = true))

def sm_implies_nCarryStableW5_p0_and_nUp_p0_to_nBreakW7Up_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head?)) ∧ (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False)) → (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .up (xs.take (i+7))).isSome = true | none => False))

def sm_implies_nLeavesDown_p2_and_pCarryLen5W6_p0_to_nGapUp2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = some 5)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nCarryStableW4_p0_and_nCarryStableW6_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) ∧ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nCarryStableW4_p0_and_nCarryStableW6_p0_to_pExtendsWith_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) ∧ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?)) → ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nCarryStableW4_p0_and_nCarryStableW6_p0_to_pWiderConfW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) ∧ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?)) → (((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 7)).head?.isSome = true))

def sm_implies_nCarryHasW7_p0_and_nExtRunGe8_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) ∧ (¬ (8 ≤ extRun xs (i+0))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nCarryHasW7_p0_and_nExtRunGe8_p0_to_pExtendsWith_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) ∧ (¬ (8 ≤ extRun xs (i+0))) → ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nBreak5Down_p0_and_pCarryLen5W6_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = some 5)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nBreak4Down_p0_and_nCarryStableW4_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nCarryStableW7_p0_and_pExtendsWith_p3_to_nNoCapHasW5_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true))

def sm_implies_nExtendsWith_p3_and_pCarryLen5W6_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = some 5)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtendsWith_p3_and_pCarryLen5W6_p0_to_nExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = some 5)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nCarryStableW7_p0_and_nContains1_p0_to_nLeavesDown_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) ∧ (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nCarryStableW7_p0_and_nWiderConfW8_p0_to_nCarryLen5W6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) ∧ (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true)) → (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = some 5))

def sm_implies_nCarryConfW8_p0_and_nCarryStableW7_p0_to_nBreak4Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8)).head?.isSome = true)) ∧ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) → (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False))

def sm_implies_nCarryStableW7_p0_and_nSeed_p2_to_pWiderConfW8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true))

def sm_implies_nCarryHasW7_p0_and_nCoresOverlap_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) ∧ (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nCarryHasW7_p0_and_nCoresOverlap_p0_to_pExtendsWith_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true)) ∧ (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False)) → ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nBreak5Down_p0_and_pBreakW7Down_p0_to_nCarryLen5W6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False)) ∧ ((match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)) → (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = some 5))

def sm_implies_nCarryStableW4_p0_and_pCarryEqNoCapW6_p0_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nCarryStableW7_p0_and_pCarryEqSame0W6_p0_to_nCarryHasW7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?.isSome = true))

def sm_implies_nCarryStableW7_p0_and_nExtendsWith_p3_to_pWiderConfW8_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) ∧ (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 8)).head?.isSome = true))

def sm_implies_nBreak4Down_p0_and_pCarryEqNoCapW6_p0_to_nLeavesDown_p1 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ (((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head?)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nBreak4Down_p0_and_pContains1_p1_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ ((match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nCarryStableW7_p0_and_nExtendsWith_p2_to_nContains2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nCarryStableW7_p0_and_nExtendsWith_p2_to_nExtendsWith_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8) [] 0).head?)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nBreak5Down_p0_and_nSeed_p3_to_nBreakW7Down_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False)) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False))

def sm_implies_nCarryStableW6_p0_and_pGapDown2_p0_to_nNoCapStableW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?))

def sm_implies_nBreak5Down_p0_and_pExtRunGe5_p0_to_nLeavesDown_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False)) ∧ ((5 ≤ extRun xs (i+0))) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nBreak5Down_p0_and_pExtendsWith_p0_to_nLeavesDown_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nCarryEqSame0W6_p0_and_pExtendsWith_p2_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (sameLevelRule 0 (carryNineRule CarryNineParams.default)) 0 ((xs.drop i).take 6) [] 0).head?)) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExpansionDown_p0_and_pLeavesUp_p3_to_nWiderConfW4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → (¬ ((ChanLab.Tower.widerConfirmedRow 0 ((xs.drop i).take 4)).head?.isSome = true))

def sm_implies_nCarryConfW8_p0_and_pExtendsWith_p1_to_nNoCapHasW5_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8)).head?.isSome = true)) ∧ ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true))

def sm_implies_nLeavesDown_p1_and_pContains2_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nCarryStableW6_p0_and_pLeavesDown_p3_to_nNoCapStableW6_p0 : Prop :=
  ∀ {P : Type} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 7) [] 0).head?)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 6) [] 0).head? = (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 7) [] 0).head?))

def sm_implies_nLeavesDown_p2_and_pCarryConfW8_p0_to_nGapUp2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ (((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8)).head?.isSome = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nCarryConfW8_p0_and_nCarryStableW4_p0_to_nContains1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8)).head?.isSome = true)) ∧ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) → (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nCarryConfW8_p0_and_nCarryStableW4_p0_to_nExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8)).head?.isSome = true)) ∧ (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nCarryStableW4_p0_and_nExtendsWith_p0_to_nContains1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nCarryStableW4_p0_and_nExtendsWith_p0_to_nExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ ((ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 4) [] 0).head? = (ChanLab.Tower.walkRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 5) [] 0).head?)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nBreak4Down_p0_and_pCarryConfW8_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 8 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)) ∧ (((ChanLab.Tower.confirmedRow (carryNineRule CarryNineParams.default) 0 ((xs.drop i).take 8)).head?.isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))
