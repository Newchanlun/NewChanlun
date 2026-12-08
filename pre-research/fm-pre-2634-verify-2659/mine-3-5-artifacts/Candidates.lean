import Chan.Proofs.CleanSplitBase
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.SymmetryBasics
import Chan.Proofs.SameLevelSearchLead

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

def sm_iff_pExtendsWith_p0_to_pExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ↔ ((4 ≤ extRun xs (i+0))))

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

def sm_iff_nGapDown1_p0_to_nGapUp1_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 2 ≤ z.val.items.length →
    let xs := z.val.items
    ((¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ↔ (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => gapUp a.range b.range | _, _ => False)))

def sm_iff_nGapDown1_p0_to_nGapDown1_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    ((¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ↔ (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => gapDown a.range b.range | _, _ => False)))

def sm_iff_nGapDown1_p0_to_nGapUp1_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    ((¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ↔ (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => gapUp a.range b.range | _, _ => False)))

def sm_iff_nGapDown1_p0_to_nGapDown1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    ((¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ↔ (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => gapDown a.range b.range | _, _ => False)))

def sm_iff_nGapDown1_p0_to_nGapUp1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    ((¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ↔ (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => gapUp a.range b.range | _, _ => False)))

def sm_implies_pGapDown2_p0_to_nSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nSeed_p0_to_nContains1_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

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

def sm_implies_nContains1_p1_to_pSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → ((Center.CanSeedCenter xs (i+0) = true))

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

def sm_implies_nExtendsWith_p0_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 4 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nUp_p0_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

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

def sm_implies_nContains2_p0_and_pContains1_p0_to_nContains1_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 3 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) → (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False))
