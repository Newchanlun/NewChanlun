import Chan.Proofs.CleanSplitBase
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.SymmetryBasics
import Chan.Proofs.SameLevelSearchLead

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level
set_option autoImplicit false
universe u

def sm_implies_pExpansionUp_p0_and_pLeavesUp_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExpansionUp_p0_and_pLeavesUp_p1_to_pExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+0)))

def sm_implies_pExpansionUp_p0_and_pLeavesUp_p1_to_pExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe3_p0_and_pGapDown2_p2_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+0))) ∧ ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExtRunGe3_p0_and_pGapUp2_p2_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+0))) ∧ ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExtRunGe3_p0_and_pLeavesDown_p1_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExtRunGe3_p0_and_pLeavesUp_p1_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExtRunGe3_p3_and_pGapDown2_p1_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+3))) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExtRunGe3_p3_and_pGapDown2_p1_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+3))) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtRunGe3_p3_and_pGapDown2_p1_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+3))) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe3_p3_and_pGapUp2_p1_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+3))) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExtRunGe3_p3_and_pGapUp2_p1_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+3))) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtRunGe3_p3_and_pGapUp2_p1_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+3))) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe3_p3_and_pLeavesDown_p0_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+3))) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExtRunGe3_p3_and_pLeavesDown_p0_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+3))) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtRunGe3_p3_and_pLeavesDown_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+3))) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe3_p3_and_pLeavesUp_p0_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+3))) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExtRunGe3_p3_and_pLeavesUp_p0_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+3))) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtRunGe3_p3_and_pLeavesUp_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+3))) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe4_p0_and_pGapDown2_p2_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+0))) ∧ ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExtRunGe4_p0_and_pGapUp2_p2_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+0))) ∧ ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExtRunGe4_p0_and_pLeavesDown_p1_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExtRunGe4_p0_and_pLeavesUp_p1_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExtRunGe4_p2_and_pGapDown2_p1_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+2))) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExtRunGe4_p2_and_pGapUp2_p1_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+2))) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExtRunGe4_p2_and_pLeavesDown_p0_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+2))) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExtRunGe4_p2_and_pLeavesUp_p0_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+2))) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExtendsWith_p0_and_pGapDown2_p2_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExtendsWith_p0_and_pGapUp2_p2_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExtendsWith_p0_and_pLeavesDown_p1_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExtendsWith_p0_and_pLeavesUp_p1_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExtendsWith_p2_and_pGapDown2_p1_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExtendsWith_p2_and_pGapUp2_p1_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExtendsWith_p2_and_pLeavesDown_p0_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExtendsWith_p2_and_pLeavesUp_p0_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pGapDown2_p1_and_pSeed_p3_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+3) = true)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pGapDown2_p1_and_pSeed_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+3) = true)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pGapDown2_p1_and_pSeed_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+3) = true)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pGapDown2_p1_and_pTriple_p3_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pGapDown2_p1_and_pTriple_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pGapDown2_p1_and_pTriple_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pGapDown2_p1_and_pWindow3_p3_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ (((Center.window? xs (i+3) (i+3+3)).isSome = true)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pGapDown2_p1_and_pWindow3_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ (((Center.window? xs (i+3) (i+3+3)).isSome = true)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pGapDown2_p1_and_pWindow3_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ (((Center.window? xs (i+3) (i+3+3)).isSome = true)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pGapDown2_p2_and_pSeed_p0_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+0) = true)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pGapDown2_p2_and_pTriple_p0_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pGapDown2_p2_and_pWindow3_p0_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ (((Center.window? xs (i+0) (i+0+3)).isSome = true)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pGapUp2_p1_and_pSeed_p3_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+3) = true)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pGapUp2_p1_and_pSeed_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+3) = true)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pGapUp2_p1_and_pSeed_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+3) = true)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pGapUp2_p1_and_pTriple_p3_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pGapUp2_p1_and_pTriple_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pGapUp2_p1_and_pTriple_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pGapUp2_p1_and_pWindow3_p3_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ (((Center.window? xs (i+3) (i+3+3)).isSome = true)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pGapUp2_p1_and_pWindow3_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ (((Center.window? xs (i+3) (i+3+3)).isSome = true)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pGapUp2_p1_and_pWindow3_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ (((Center.window? xs (i+3) (i+3+3)).isSome = true)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pGapUp2_p2_and_pSeed_p0_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+0) = true)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pGapUp2_p2_and_pTriple_p0_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pGapUp2_p2_and_pWindow3_p0_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ (((Center.window? xs (i+0) (i+0+3)).isSome = true)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pLeavesDown_p0_and_pSeed_p3_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+3) = true)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pLeavesDown_p0_and_pSeed_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+3) = true)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pLeavesDown_p0_and_pSeed_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+3) = true)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pLeavesDown_p0_and_pTriple_p3_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pLeavesDown_p0_and_pTriple_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pLeavesDown_p0_and_pTriple_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pLeavesDown_p0_and_pWindow3_p3_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ (((Center.window? xs (i+3) (i+3+3)).isSome = true)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pLeavesDown_p0_and_pWindow3_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ (((Center.window? xs (i+3) (i+3+3)).isSome = true)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pLeavesDown_p0_and_pWindow3_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ (((Center.window? xs (i+3) (i+3+3)).isSome = true)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pLeavesDown_p1_and_pSeed_p0_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+0) = true)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pLeavesDown_p1_and_pTriple_p0_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pLeavesDown_p1_and_pWindow3_p0_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ (((Center.window? xs (i+0) (i+0+3)).isSome = true)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pLeavesUp_p0_and_pSeed_p3_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+3) = true)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pLeavesUp_p0_and_pSeed_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+3) = true)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pLeavesUp_p0_and_pSeed_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+3) = true)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pLeavesUp_p0_and_pTriple_p3_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pLeavesUp_p0_and_pTriple_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pLeavesUp_p0_and_pTriple_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pLeavesUp_p0_and_pWindow3_p3_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ (((Center.window? xs (i+3) (i+3+3)).isSome = true)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pLeavesUp_p0_and_pWindow3_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ (((Center.window? xs (i+3) (i+3+3)).isSome = true)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pLeavesUp_p0_and_pWindow3_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ (((Center.window? xs (i+3) (i+3+3)).isSome = true)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pLeavesUp_p1_and_pSeed_p0_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+0) = true)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pLeavesUp_p1_and_pTriple_p0_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pLeavesUp_p1_and_pWindow3_p0_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ (((Center.window? xs (i+0) (i+0+3)).isSome = true)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pContains1_p2_and_pGapDown2_p0_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pContains1_p2_and_pGapDown2_p0_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains1_p2_and_pGapUp2_p0_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pContains1_p2_and_pGapUp2_p0_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe4_p0_and_pGapDown2_p3_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+0))) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pExtRunGe4_p0_and_pGapDown2_p3_to_pExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+0))) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((5 ≤ extRun xs (i+0)))

def sm_implies_pExtRunGe4_p0_and_pGapDown2_p3_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+0))) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe4_p0_and_pGapUp2_p3_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+0))) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pExtRunGe4_p0_and_pGapUp2_p3_to_pExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+0))) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((5 ≤ extRun xs (i+0)))

def sm_implies_pExtRunGe4_p0_and_pGapUp2_p3_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+0))) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe4_p0_and_pLeavesDown_p2_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pExtRunGe4_p0_and_pLeavesDown_p2_to_pExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((5 ≤ extRun xs (i+0)))

def sm_implies_pExtRunGe4_p0_and_pLeavesDown_p2_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe4_p0_and_pLeavesUp_p2_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pExtRunGe4_p0_and_pLeavesUp_p2_to_pExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((5 ≤ extRun xs (i+0)))

def sm_implies_pExtRunGe4_p0_and_pLeavesUp_p2_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe4_p2_and_pGapDown2_p0_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+2))) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pExtRunGe4_p2_and_pGapDown2_p0_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+2))) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe4_p2_and_pGapUp2_p0_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+2))) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pExtRunGe4_p2_and_pGapUp2_p0_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+2))) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtendsWith_p0_and_pGapDown2_p3_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pExtendsWith_p0_and_pGapDown2_p3_to_pExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((5 ≤ extRun xs (i+0)))

def sm_implies_pExtendsWith_p0_and_pGapDown2_p3_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtendsWith_p0_and_pGapUp2_p3_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pExtendsWith_p0_and_pGapUp2_p3_to_pExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((5 ≤ extRun xs (i+0)))

def sm_implies_pExtendsWith_p0_and_pGapUp2_p3_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtendsWith_p0_and_pLeavesDown_p2_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pExtendsWith_p0_and_pLeavesDown_p2_to_pExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((5 ≤ extRun xs (i+0)))

def sm_implies_pExtendsWith_p0_and_pLeavesDown_p2_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtendsWith_p0_and_pLeavesUp_p2_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pExtendsWith_p0_and_pLeavesUp_p2_to_pExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((5 ≤ extRun xs (i+0)))

def sm_implies_pExtendsWith_p0_and_pLeavesUp_p2_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtendsWith_p2_and_pGapDown2_p0_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pExtendsWith_p2_and_pGapDown2_p0_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtendsWith_p2_and_pGapUp2_p0_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pExtendsWith_p2_and_pGapUp2_p0_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nContains1_p2_and_nEndOverlap_p3_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_nContains1_p2_and_nEndOverlap_p3_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nContains1_p2_and_nExtRunGe3_p3_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (¬ (3 ≤ extRun xs (i+3))) → ((4 ≤ extRun xs (i+1)))

def sm_implies_nContains1_p2_and_nExtRunGe3_p3_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (¬ (3 ≤ extRun xs (i+3))) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nGapDown2_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nGapUp2_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nGapDown2_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nGapUp2_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nGapDown2_p0_and_nSeed_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nGapDown2_p0_and_nTriple_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nGapDown2_p0_and_nWindow3_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nGapUp2_p0_and_nSeed_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nGapUp2_p0_and_nTriple_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nGapUp2_p0_and_nWindow3_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pGapDown2_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pGapUp2_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pLeavesDown_p3_to_nLeavesUp_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pLeavesDown_p3_to_nLeavesUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pLeavesDown_p3_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pLeavesDown_p3_to_nUp_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match xs[i+1]? with | some s => s.dir = .up | none => False))

def sm_implies_pLeavesDown_p3_to_nUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match xs[i+3]? with | some s => s.dir = .up | none => False))

def sm_implies_pLeavesDown_p3_to_pEndOverlap_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_pLeavesDown_p3_to_pExtRunGe3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((3 ≤ extRun xs (i+3)))

def sm_implies_pLeavesDown_p3_to_pSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((Center.CanSeedCenter xs (i+3) = true))

def sm_implies_pLeavesDown_p3_to_pTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_pLeavesDown_p3_to_pUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match xs[i+0]? with | some s => s.dir = .up | none => False))

def sm_implies_pLeavesDown_p3_to_pUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match xs[i+2]? with | some s => s.dir = .up | none => False))

def sm_implies_pLeavesDown_p3_to_pWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_pLeavesUp_p3_to_nUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False))

def sm_implies_pLeavesUp_p3_to_nUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → (¬ (match xs[i+2]? with | some s => s.dir = .up | none => False))

def sm_implies_pLeavesUp_p3_to_pEndOverlap_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_pLeavesUp_p3_to_pExtRunGe3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((3 ≤ extRun xs (i+3)))

def sm_implies_pLeavesUp_p3_to_pSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((Center.CanSeedCenter xs (i+3) = true))

def sm_implies_pLeavesUp_p3_to_pTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_pLeavesUp_p3_to_pUp_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match xs[i+1]? with | some s => s.dir = .up | none => False))

def sm_implies_pLeavesUp_p3_to_pUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match xs[i+3]? with | some s => s.dir = .up | none => False))

def sm_implies_pLeavesUp_p3_to_pWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → (((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_pContains1_p0_and_pGapDown2_p2_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pContains1_p0_and_pGapUp2_p2_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pContains1_p0_and_pLeavesDown_p1_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pContains1_p0_and_pLeavesUp_p1_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pEndOverlap_p2_and_pLeavesDown_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pEndOverlap_p2_and_pLeavesDown_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pEndOverlap_p2_and_pLeavesUp_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pEndOverlap_p2_and_pLeavesUp_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe3_p2_and_pLeavesDown_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+2))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtRunGe3_p2_and_pLeavesDown_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+2))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe3_p2_and_pLeavesUp_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+2))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtRunGe3_p2_and_pLeavesUp_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((3 ≤ extRun xs (i+2))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pLeavesDown_p3_and_pSeed_p2_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+2) = true)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pLeavesDown_p3_and_pSeed_p2_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+2) = true)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pLeavesDown_p3_and_pTriple_p2_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pLeavesDown_p3_and_pTriple_p2_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pLeavesDown_p3_and_pWindow3_p2_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ (((Center.window? xs (i+2) (i+2+3)).isSome = true)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pLeavesDown_p3_and_pWindow3_p2_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ (((Center.window? xs (i+2) (i+2+3)).isSome = true)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pLeavesUp_p3_and_pSeed_p2_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+2) = true)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pLeavesUp_p3_and_pSeed_p2_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ ((Center.CanSeedCenter xs (i+2) = true)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pLeavesUp_p3_and_pTriple_p2_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pLeavesUp_p3_and_pTriple_p2_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ ((overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pLeavesUp_p3_and_pWindow3_p2_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ (((Center.window? xs (i+2) (i+2+3)).isSome = true)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pLeavesUp_p3_and_pWindow3_p2_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ (((Center.window? xs (i+2) (i+2+3)).isSome = true)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nContains2_p2_and_nEndOverlap_p1_to_nContains2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nContains2_p2_and_nExtRunGe3_p1_to_nContains2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (¬ (3 ≤ extRun xs (i+1))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nContains2_p2_and_nSeed_p1_to_nContains2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nContains2_p2_and_nTriple_p1_to_nContains2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nContains2_p2_and_nWindow3_p1_to_nContains2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains1_p3_and_pGapDown2_p1_to_pContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains1_p3_and_pGapUp2_p1_to_pContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains1_p3_and_pLeavesDown_p0_to_pContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains1_p3_and_pLeavesUp_p0_to_pContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains1_p2_and_pLeavesDown_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pContains1_p2_and_pLeavesDown_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains1_p2_and_pLeavesUp_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pContains1_p2_and_pLeavesUp_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nContains1_p2_and_nExtRunGe4_p3_to_nExtRunGe7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+3))) → (¬ (7 ≤ extRun xs (i+0)))

def sm_implies_nContains1_p2_and_nExtendsWith_p3_to_nExtRunGe7_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (7 ≤ extRun xs (i+0)))

def sm_implies_pContains1_p1_and_pExpansionDown_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pContains1_p1_and_pExpansionUp_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pExpansionDown_p0_and_pExtRunGe4_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((4 ≤ extRun xs (i+1))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pExpansionDown_p0_and_pExtendsWith_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pExpansionUp_p0_and_pExtRunGe4_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((4 ≤ extRun xs (i+1))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pExpansionUp_p0_and_pExtendsWith_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nEndOverlap_p2_and_nGapDown2_p2_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nEndOverlap_p2_and_nGapUp2_p2_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nEndOverlap_p2_and_nLeavesDown_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nEndOverlap_p2_and_nLeavesUp_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtRunGe3_p2_and_nGapDown2_p2_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtRunGe3_p2_and_nGapUp2_p2_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtRunGe3_p2_and_nLeavesDown_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtRunGe3_p2_and_nLeavesUp_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nGapDown2_p2_and_nSeed_p2_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nGapDown2_p2_and_nTriple_p2_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nGapDown2_p2_and_nWindow3_p2_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nGapUp2_p2_and_nSeed_p2_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nGapUp2_p2_and_nTriple_p2_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nGapUp2_p2_and_nWindow3_p2_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nLeavesDown_p1_and_nSeed_p2_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nLeavesDown_p1_and_nTriple_p2_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nLeavesDown_p1_and_nWindow3_p2_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nLeavesUp_p1_and_nSeed_p2_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nLeavesUp_p1_and_nTriple_p2_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nLeavesUp_p1_and_nWindow3_p2_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pGapDown2_p2_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pGapUp2_p2_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pLeavesDown_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtRunGe4_p0_and_nExtRunGe4_p2_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtRunGe4_p0_and_nExtRunGe4_p2_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtRunGe4_p0_and_nExtendsWith_p2_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtRunGe4_p0_and_nExtendsWith_p2_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nExtendsWith_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nExtendsWith_p0_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtendsWith_p0_and_nExtendsWith_p2_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtendsWith_p0_and_nExtendsWith_p2_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExtRunGe4_p1_and_pLeavesDown_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+1))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtRunGe4_p1_and_pLeavesDown_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+1))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe4_p1_and_pLeavesUp_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+1))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtRunGe4_p1_and_pLeavesUp_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+1))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtendsWith_p1_and_pLeavesDown_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtendsWith_p1_and_pLeavesDown_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtendsWith_p1_and_pLeavesUp_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtendsWith_p1_and_pLeavesUp_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nExpansionDown_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nExpansionUp_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExpansionDown_p0_and_nExtRunGe3_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ (¬ (3 ≤ extRun xs (i+1))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExpansionDown_p0_and_nSeed_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExpansionDown_p0_and_nTriple_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExpansionDown_p0_and_nWindow3_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExpansionUp_p0_and_nExtRunGe3_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ (¬ (3 ≤ extRun xs (i+1))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExpansionUp_p0_and_nSeed_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExpansionUp_p0_and_nTriple_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExpansionUp_p0_and_nWindow3_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pExtRunGe5_p0_and_pLeavesDown_p3_to_pCoresOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((5 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False))

def sm_implies_pExtRunGe5_p0_and_pLeavesDown_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((5 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtRunGe5_p0_and_pLeavesDown_p3_to_pExtRunGe6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((5 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((6 ≤ extRun xs (i+0)))

def sm_implies_pExtRunGe5_p0_and_pLeavesDown_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((5 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe5_p0_and_pLeavesUp_p3_to_pCoresOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((5 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .coresOverlap | _, _ => False))

def sm_implies_pExtRunGe5_p0_and_pLeavesUp_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((5 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtRunGe5_p0_and_pLeavesUp_p3_to_pExtRunGe6_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((5 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((6 ≤ extRun xs (i+0)))

def sm_implies_pExtRunGe5_p0_and_pLeavesUp_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((5 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nGapDown2_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nGapUp2_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nLeavesDown_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nLeavesUp_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nGapDown2_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nGapUp2_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nLeavesDown_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nLeavesUp_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nGapDown2_p1_and_nSeed_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nGapDown2_p1_and_nTriple_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nGapDown2_p1_and_nWindow3_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nGapUp2_p1_and_nSeed_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nGapUp2_p1_and_nTriple_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nGapUp2_p1_and_nWindow3_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nLeavesDown_p0_and_nSeed_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nLeavesDown_p0_and_nTriple_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nLeavesDown_p0_and_nWindow3_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nLeavesUp_p0_and_nSeed_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nLeavesUp_p0_and_nTriple_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nLeavesUp_p0_and_nWindow3_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pGapDown2_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pGapDown2_p3_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pGapDown2_p3_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pGapUp2_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pGapUp2_p3_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pGapUp2_p3_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pLeavesDown_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pLeavesDown_p2_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pLeavesDown_p2_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pLeavesUp_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pLeavesUp_p2_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nEndOverlap_p3_and_nExtRunGe5_p0_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (5 ≤ extRun xs (i+0))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nEndOverlap_p3_and_nExtRunGe5_p0_to_nExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (5 ≤ extRun xs (i+0))) → (¬ (4 ≤ extRun xs (i+0)))

def sm_implies_nEndOverlap_p3_and_nExtRunGe5_p0_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (5 ≤ extRun xs (i+0))) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe3_p3_and_nExtRunGe5_p0_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (5 ≤ extRun xs (i+0))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe3_p3_and_nExtRunGe5_p0_to_nExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (5 ≤ extRun xs (i+0))) → (¬ (4 ≤ extRun xs (i+0)))

def sm_implies_nExtRunGe3_p3_and_nExtRunGe5_p0_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (5 ≤ extRun xs (i+0))) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe5_p0_and_nSeed_p3_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe5_p0_and_nSeed_p3_to_nExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (4 ≤ extRun xs (i+0)))

def sm_implies_nExtRunGe5_p0_and_nSeed_p3_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe5_p0_and_nTriple_p3_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe5_p0_and_nTriple_p3_to_nExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (4 ≤ extRun xs (i+0)))

def sm_implies_nExtRunGe5_p0_and_nTriple_p3_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe5_p0_and_nWindow3_p3_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe5_p0_and_nWindow3_p3_to_nExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (4 ≤ extRun xs (i+0)))

def sm_implies_nExtRunGe5_p0_and_nWindow3_p3_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (5 ≤ extRun xs (i+0))) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains1_p3_and_pGapDown2_p1_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pContains1_p3_and_pGapDown2_p1_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pContains1_p3_and_pGapDown2_p1_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains1_p3_and_pGapUp2_p1_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pContains1_p3_and_pGapUp2_p1_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pContains1_p3_and_pGapUp2_p1_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains1_p3_and_pLeavesDown_p0_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pContains1_p3_and_pLeavesDown_p0_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pContains1_p3_and_pLeavesDown_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains1_p3_and_pLeavesUp_p0_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pContains1_p3_and_pLeavesUp_p0_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pContains1_p3_and_pLeavesUp_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p2_and_pGapDown2_p1_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pContains2_p2_and_pGapUp2_p1_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pContains2_p2_and_pLeavesDown_p0_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pContains2_p2_and_pLeavesUp_p0_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nEndOverlap_p3_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_nEndOverlap_p0_and_nEndOverlap_p3_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtRunGe3_p3_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (3 ≤ extRun xs (i+3))) → ((4 ≤ extRun xs (i+1)))

def sm_implies_nEndOverlap_p0_and_nExtRunGe3_p3_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (3 ≤ extRun xs (i+3))) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nEndOverlap_p3_and_nExtRunGe3_p0_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (3 ≤ extRun xs (i+0))) → ((4 ≤ extRun xs (i+1)))

def sm_implies_nEndOverlap_p3_and_nExtRunGe3_p0_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (3 ≤ extRun xs (i+0))) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe3_p3_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (3 ≤ extRun xs (i+3))) → ((4 ≤ extRun xs (i+1)))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe3_p3_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (3 ≤ extRun xs (i+3))) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExpansionDown_p0_and_pExtRunGe5_p0_to_nUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False))

def sm_implies_pExpansionDown_p0_and_pExtRunGe5_p0_to_nUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → (¬ (match xs[i+2]? with | some s => s.dir = .up | none => False))

def sm_implies_pExpansionDown_p0_and_pExtRunGe5_p0_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExpansionDown_p0_and_pExtRunGe5_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExpansionDown_p0_and_pExtRunGe5_p0_to_pUp_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → ((match xs[i+1]? with | some s => s.dir = .up | none => False))

def sm_implies_pExpansionDown_p0_and_pExtRunGe5_p0_to_pUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → ((match xs[i+3]? with | some s => s.dir = .up | none => False))

def sm_implies_pExpansionUp_p0_and_pExtRunGe5_p0_to_nUp_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → (¬ (match xs[i+1]? with | some s => s.dir = .up | none => False))

def sm_implies_pExpansionUp_p0_and_pExtRunGe5_p0_to_nUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → (¬ (match xs[i+3]? with | some s => s.dir = .up | none => False))

def sm_implies_pExpansionUp_p0_and_pExtRunGe5_p0_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExpansionUp_p0_and_pExtRunGe5_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExpansionUp_p0_and_pExtRunGe5_p0_to_pUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → ((match xs[i+0]? with | some s => s.dir = .up | none => False))

def sm_implies_pExpansionUp_p0_and_pExtRunGe5_p0_to_pUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → ((match xs[i+2]? with | some s => s.dir = .up | none => False))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_nExtRunGe3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (3 ≤ extRun xs (i+2)))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_nExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (4 ≤ extRun xs (i+1)))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_nExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (4 ≤ extRun xs (i+2)))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_nExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (5 ≤ extRun xs (i+0)))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_nExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_nExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_nSeed_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+2) = true))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_nTriple_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range)))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_nUp_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match xs[i+1]? with | some s => s.dir = .up | none => False))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_nUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match xs[i+3]? with | some s => s.dir = .up | none => False))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_nWindow3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_pContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_pGapDown2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_pLeavesDown_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_pUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → ((match xs[i+0]? with | some s => s.dir = .up | none => False))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_pUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → ((match xs[i+2]? with | some s => s.dir = .up | none => False))

def sm_implies_pContains2_p0_and_pExpansionUp_p0_to_nExtRunGe3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (3 ≤ extRun xs (i+2)))

def sm_implies_pContains2_p0_and_pExpansionUp_p0_to_nExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (4 ≤ extRun xs (i+1)))

def sm_implies_pContains2_p0_and_pExpansionUp_p0_to_nExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (4 ≤ extRun xs (i+2)))

def sm_implies_pContains2_p0_and_pExpansionUp_p0_to_nExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (5 ≤ extRun xs (i+0)))

def sm_implies_pContains2_p0_and_pExpansionUp_p0_to_nExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p0_and_pExpansionUp_p0_to_nExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p0_and_pExpansionUp_p0_to_nSeed_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+2) = true))

def sm_implies_pContains2_p0_and_pExpansionUp_p0_to_nTriple_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range)))

def sm_implies_pContains2_p0_and_pExpansionUp_p0_to_nUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False))

def sm_implies_pContains2_p0_and_pExpansionUp_p0_to_nUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (match xs[i+2]? with | some s => s.dir = .up | none => False))

def sm_implies_pContains2_p0_and_pExpansionUp_p0_to_nWindow3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true))

def sm_implies_pContains2_p0_and_pExpansionUp_p0_to_pContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains2_p0_and_pExpansionUp_p0_to_pGapUp2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_pContains2_p0_and_pExpansionUp_p0_to_pLeavesUp_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pContains2_p0_and_pExpansionUp_p0_to_pUp_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → ((match xs[i+1]? with | some s => s.dir = .up | none => False))

def sm_implies_pContains2_p0_and_pExpansionUp_p0_to_pUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → ((match xs[i+3]? with | some s => s.dir = .up | none => False))

def sm_implies_pContains2_p0_and_pGapDown2_p2_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pContains2_p0_and_pGapUp2_p2_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pContains2_p0_and_pLeavesDown_p1_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pContains2_p0_and_pLeavesUp_p1_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExtRunGe4_p3_and_pGapDown2_p1_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+3))) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExtRunGe4_p3_and_pGapDown2_p1_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+3))) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtRunGe4_p3_and_pGapDown2_p1_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+3))) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe4_p3_and_pGapUp2_p1_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+3))) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExtRunGe4_p3_and_pGapUp2_p1_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+3))) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtRunGe4_p3_and_pGapUp2_p1_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+3))) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe4_p3_and_pLeavesDown_p0_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+3))) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExtRunGe4_p3_and_pLeavesDown_p0_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+3))) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtRunGe4_p3_and_pLeavesDown_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+3))) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe4_p3_and_pLeavesUp_p0_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+3))) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExtRunGe4_p3_and_pLeavesUp_p0_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+3))) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtRunGe4_p3_and_pLeavesUp_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((4 ≤ extRun xs (i+3))) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtendsWith_p3_and_pGapDown2_p1_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExtendsWith_p3_and_pGapDown2_p1_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtendsWith_p3_and_pGapDown2_p1_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtendsWith_p3_and_pGapUp2_p1_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExtendsWith_p3_and_pGapUp2_p1_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtendsWith_p3_and_pGapUp2_p1_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtendsWith_p3_and_pLeavesDown_p0_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pExtendsWith_p3_and_pLeavesDown_p0_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtendsWith_p3_and_pLeavesDown_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtendsWith_p3_and_pLeavesUp_p0_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pExtendsWith_p3_and_pLeavesUp_p0_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExtendsWith_p3_and_pLeavesUp_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p0_and_pGapDown2_p3_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pContains2_p0_and_pGapDown2_p3_to_pExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((5 ≤ extRun xs (i+0)))

def sm_implies_pContains2_p0_and_pGapDown2_p3_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p0_and_pGapUp2_p3_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pContains2_p0_and_pGapUp2_p3_to_pExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((5 ≤ extRun xs (i+0)))

def sm_implies_pContains2_p0_and_pGapUp2_p3_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p0_and_pLeavesDown_p2_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pContains2_p0_and_pLeavesDown_p2_to_pExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((5 ≤ extRun xs (i+0)))

def sm_implies_pContains2_p0_and_pLeavesDown_p2_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p0_and_pLeavesUp_p2_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pContains2_p0_and_pLeavesUp_p2_to_pExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((5 ≤ extRun xs (i+0)))

def sm_implies_pContains2_p0_and_pLeavesUp_p2_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p0_and_pExpansionDown_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pContains2_p0_and_pExpansionUp_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pContains2_p1_and_pLeavesDown_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pContains2_p1_and_pLeavesDown_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p1_and_pLeavesUp_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pContains2_p1_and_pLeavesUp_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExpansionDown_p0_and_pExtRunGe5_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pExpansionDown_p0_and_pExtRunGe5_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pExpansionDown_p0_and_pExtRunGe5_p0_to_pExtRunGe4_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → ((4 ≤ extRun xs (i+3)))

def sm_implies_pExpansionDown_p0_and_pExtRunGe5_p0_to_pExtendsWith_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExpansionUp_p0_and_pExtRunGe5_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pExpansionUp_p0_and_pExtRunGe5_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pExpansionUp_p0_and_pExtRunGe5_p0_to_pExtRunGe4_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → ((4 ≤ extRun xs (i+3)))

def sm_implies_pExpansionUp_p0_and_pExtRunGe5_p0_to_pExtendsWith_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((5 ≤ extRun xs (i+0))) → ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pGapDown2_p0_and_pGapUp2_p3_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pGapDown2_p0_and_pGapUp2_p3_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pGapDown2_p0_and_pLeavesUp_p2_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pGapDown2_p0_and_pLeavesUp_p2_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pGapDown2_p3_and_pGapUp2_p0_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pGapDown2_p3_and_pGapUp2_p0_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pGapUp2_p0_and_pLeavesDown_p2_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pGapUp2_p0_and_pLeavesDown_p2_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExtRunGe7_p0_and_pLeavesDown_p3_to_pContains1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((7 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pExtRunGe7_p0_and_pLeavesUp_p3_to_pContains1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((7 ≤ extRun xs (i+0))) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains2_p1_and_pExpansionDown_p0_to_nExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (5 ≤ extRun xs (i+0)))

def sm_implies_pContains2_p1_and_pExpansionDown_p0_to_nUp_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match xs[i+1]? with | some s => s.dir = .up | none => False))

def sm_implies_pContains2_p1_and_pExpansionDown_p0_to_nUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match xs[i+3]? with | some s => s.dir = .up | none => False))

def sm_implies_pContains2_p1_and_pExpansionDown_p0_to_pContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains2_p1_and_pExpansionDown_p0_to_pContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains2_p1_and_pExpansionDown_p0_to_pExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → ((4 ≤ extRun xs (i+0)))

def sm_implies_pContains2_p1_and_pExpansionDown_p0_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pContains2_p1_and_pExpansionDown_p0_to_pExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p1_and_pExpansionDown_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p1_and_pExpansionDown_p0_to_pUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → ((match xs[i+0]? with | some s => s.dir = .up | none => False))

def sm_implies_pContains2_p1_and_pExpansionDown_p0_to_pUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → ((match xs[i+2]? with | some s => s.dir = .up | none => False))

def sm_implies_pContains2_p1_and_pExpansionUp_p0_to_nExtRunGe5_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (5 ≤ extRun xs (i+0)))

def sm_implies_pContains2_p1_and_pExpansionUp_p0_to_nUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (match xs[i+0]? with | some s => s.dir = .up | none => False))

def sm_implies_pContains2_p1_and_pExpansionUp_p0_to_nUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (match xs[i+2]? with | some s => s.dir = .up | none => False))

def sm_implies_pContains2_p1_and_pExpansionUp_p0_to_pContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains2_p1_and_pExpansionUp_p0_to_pContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains2_p1_and_pExpansionUp_p0_to_pExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → ((4 ≤ extRun xs (i+0)))

def sm_implies_pContains2_p1_and_pExpansionUp_p0_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pContains2_p1_and_pExpansionUp_p0_to_pExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p1_and_pExpansionUp_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p1_and_pExpansionUp_p0_to_pUp_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → ((match xs[i+1]? with | some s => s.dir = .up | none => False))

def sm_implies_pContains2_p1_and_pExpansionUp_p0_to_pUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → ((match xs[i+3]? with | some s => s.dir = .up | none => False))

def sm_implies_pContains2_p2_and_pGapDown2_p0_to_pContains2_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains2_p2_and_pGapDown2_p0_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pContains2_p2_and_pGapDown2_p0_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p2_and_pGapUp2_p0_to_pContains2_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains2_p2_and_pGapUp2_p0_to_pExtRunGe4_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+1)))

def sm_implies_pContains2_p2_and_pGapUp2_p0_to_pExtendsWith_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExpansionDown_p0_and_pLeavesUp_p3_to_nSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+1) = true))

def sm_implies_pExpansionDown_p0_and_pLeavesUp_p3_to_nTriple_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range)))

def sm_implies_pExpansionDown_p0_and_pLeavesUp_p3_to_nWindow3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true))

def sm_implies_pExpansionDown_p0_and_pLeavesUp_p3_to_pContains1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pExpansionDown_p0_and_pLeavesUp_p3_to_pEndOverlap_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_pExpansionDown_p0_and_pLeavesUp_p3_to_pExtRunGe3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((3 ≤ extRun xs (i+2)))

def sm_implies_pExpansionDown_p0_and_pLeavesUp_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExpansionDown_p0_and_pLeavesUp_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExpansionDown_p0_and_pLeavesUp_p3_to_pGapDown2_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_pExpansionDown_p0_and_pLeavesUp_p3_to_pLeavesDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pExpansionDown_p0_and_pLeavesUp_p3_to_pSeed_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((Center.CanSeedCenter xs (i+2) = true))

def sm_implies_pExpansionDown_p0_and_pLeavesUp_p3_to_pTriple_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((overlapsList? (((xs.drop (i+2)).take 3).map Seg.range)))

def sm_implies_pExpansionDown_p0_and_pLeavesUp_p3_to_pWindow3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → (((Center.window? xs (i+2) (i+2+3)).isSome = true))

def sm_implies_pExpansionUp_p0_and_pLeavesDown_p3_to_nSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+1) = true))

def sm_implies_pExpansionUp_p0_and_pLeavesDown_p3_to_nTriple_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range)))

def sm_implies_pExpansionUp_p0_and_pLeavesDown_p3_to_nWindow3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true))

def sm_implies_pExpansionUp_p0_and_pLeavesDown_p3_to_pContains1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pExpansionUp_p0_and_pLeavesDown_p3_to_pEndOverlap_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_pExpansionUp_p0_and_pLeavesDown_p3_to_pExtRunGe3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((3 ≤ extRun xs (i+2)))

def sm_implies_pExpansionUp_p0_and_pLeavesDown_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pExpansionUp_p0_and_pLeavesDown_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExpansionUp_p0_and_pLeavesDown_p3_to_pGapUp2_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_pExpansionUp_p0_and_pLeavesDown_p3_to_pLeavesUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pExpansionUp_p0_and_pLeavesDown_p3_to_pSeed_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((Center.CanSeedCenter xs (i+2) = true))

def sm_implies_pExpansionUp_p0_and_pLeavesDown_p3_to_pTriple_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((overlapsList? (((xs.drop (i+2)).take 3).map Seg.range)))

def sm_implies_pExpansionUp_p0_and_pLeavesDown_p3_to_pWindow3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (((Center.window? xs (i+2) (i+2+3)).isSome = true))

def sm_implies_pGapDown2_p1_and_pLeavesUp_p3_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pGapDown2_p1_and_pLeavesUp_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pGapDown2_p1_and_pLeavesUp_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pGapUp2_p1_and_pLeavesDown_p3_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pGapUp2_p1_and_pLeavesDown_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pGapUp2_p1_and_pLeavesDown_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pLeavesDown_p0_and_pLeavesUp_p3_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pLeavesDown_p0_and_pLeavesUp_p3_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pLeavesDown_p0_and_pLeavesUp_p3_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pLeavesDown_p3_and_pLeavesUp_p0_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pLeavesDown_p3_and_pLeavesUp_p0_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pLeavesDown_p3_and_pLeavesUp_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p1_and_pExpansionDown_p0_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_pContains2_p1_and_pExpansionUp_p0_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_pContains2_p3_and_pGapDown2_p1_to_pContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains2_p3_and_pGapDown2_p1_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pContains2_p3_and_pGapDown2_p1_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pContains2_p3_and_pGapDown2_p1_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapDown a.range b.range | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p3_and_pGapUp2_p1_to_pContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains2_p3_and_pGapUp2_p1_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pContains2_p3_and_pGapUp2_p1_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pContains2_p3_and_pGapUp2_p1_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => gapUp a.range b.range | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p3_and_pLeavesDown_p0_to_pContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains2_p3_and_pLeavesDown_p0_to_pExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_pContains2_p3_and_pLeavesDown_p0_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pContains2_p3_and_pLeavesDown_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pContains2_p3_and_pLeavesUp_p0_to_pContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pContains2_p3_and_pLeavesUp_p0_to_pExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_pContains2_p3_and_pLeavesUp_p0_to_pExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+2)))

def sm_implies_pContains2_p3_and_pLeavesUp_p0_to_pExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    ((match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False)) ∧ ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtRunGe4_p1_to_nContains1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtRunGe4_p1_to_nContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtRunGe4_p1_to_nEndOverlap_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtRunGe4_p1_to_nExtRunGe3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (3 ≤ extRun xs (i+2)))

def sm_implies_nEndOverlap_p0_and_nExtRunGe4_p1_to_nSeed_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (Center.CanSeedCenter xs (i+2) = true))

def sm_implies_nEndOverlap_p0_and_nExtRunGe4_p1_to_nTriple_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range)))

def sm_implies_nEndOverlap_p0_and_nExtRunGe4_p1_to_nWindow3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true))

def sm_implies_nEndOverlap_p0_and_nExtendsWith_p1_to_nContains1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtendsWith_p1_to_nContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtendsWith_p1_to_nEndOverlap_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtendsWith_p1_to_nExtRunGe3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (3 ≤ extRun xs (i+2)))

def sm_implies_nEndOverlap_p0_and_nExtendsWith_p1_to_nSeed_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+2) = true))

def sm_implies_nEndOverlap_p0_and_nExtendsWith_p1_to_nTriple_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range)))

def sm_implies_nEndOverlap_p0_and_nExtendsWith_p1_to_nWindow3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true))

def sm_implies_nEndOverlap_p2_and_nExtRunGe4_p0_to_nContains1_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+0))) → (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nEndOverlap_p2_and_nExtRunGe4_p0_to_nEndOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+0))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nEndOverlap_p2_and_nExtRunGe4_p0_to_nExtRunGe3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+0))) → (¬ (3 ≤ extRun xs (i+0)))

def sm_implies_nEndOverlap_p2_and_nExtRunGe4_p0_to_nSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+0))) → (¬ (Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nEndOverlap_p2_and_nExtRunGe4_p0_to_nTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+0))) → (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range)))

def sm_implies_nEndOverlap_p2_and_nExtRunGe4_p0_to_nWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+0))) → (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nEndOverlap_p2_and_nExtendsWith_p0_to_nContains1_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nEndOverlap_p2_and_nExtendsWith_p0_to_nEndOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nEndOverlap_p2_and_nExtendsWith_p0_to_nExtRunGe3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (3 ≤ extRun xs (i+0)))

def sm_implies_nEndOverlap_p2_and_nExtendsWith_p0_to_nSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nEndOverlap_p2_and_nExtendsWith_p0_to_nTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range)))

def sm_implies_nEndOverlap_p2_and_nExtendsWith_p0_to_nWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe4_p1_to_nContains1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe4_p1_to_nContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe4_p1_to_nEndOverlap_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe4_p1_to_nExtRunGe3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (3 ≤ extRun xs (i+2)))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe4_p1_to_nSeed_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (Center.CanSeedCenter xs (i+2) = true))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe4_p1_to_nTriple_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range)))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe4_p1_to_nWindow3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true))

def sm_implies_nExtRunGe3_p0_and_nExtendsWith_p1_to_nContains1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nExtendsWith_p1_to_nContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nExtendsWith_p1_to_nEndOverlap_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nExtendsWith_p1_to_nExtRunGe3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (3 ≤ extRun xs (i+2)))

def sm_implies_nExtRunGe3_p0_and_nExtendsWith_p1_to_nSeed_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+2) = true))

def sm_implies_nExtRunGe3_p0_and_nExtendsWith_p1_to_nTriple_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range)))

def sm_implies_nExtRunGe3_p0_and_nExtendsWith_p1_to_nWindow3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true))

def sm_implies_nExtRunGe3_p2_and_nExtRunGe4_p0_to_nContains1_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (4 ≤ extRun xs (i+0))) → (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe3_p2_and_nExtRunGe4_p0_to_nEndOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (4 ≤ extRun xs (i+0))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe3_p2_and_nExtRunGe4_p0_to_nExtRunGe3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (4 ≤ extRun xs (i+0))) → (¬ (3 ≤ extRun xs (i+0)))

def sm_implies_nExtRunGe3_p2_and_nExtRunGe4_p0_to_nSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (4 ≤ extRun xs (i+0))) → (¬ (Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nExtRunGe3_p2_and_nExtRunGe4_p0_to_nTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (4 ≤ extRun xs (i+0))) → (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range)))

def sm_implies_nExtRunGe3_p2_and_nExtRunGe4_p0_to_nWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (4 ≤ extRun xs (i+0))) → (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nExtRunGe3_p2_and_nExtendsWith_p0_to_nContains1_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe3_p2_and_nExtendsWith_p0_to_nEndOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe3_p2_and_nExtendsWith_p0_to_nExtRunGe3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (3 ≤ extRun xs (i+0)))

def sm_implies_nExtRunGe3_p2_and_nExtendsWith_p0_to_nSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nExtRunGe3_p2_and_nExtendsWith_p0_to_nTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range)))

def sm_implies_nExtRunGe3_p2_and_nExtendsWith_p0_to_nWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nExtRunGe4_p0_and_nSeed_p2_to_nContains1_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p0_and_nSeed_p2_to_nEndOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p0_and_nSeed_p2_to_nExtRunGe3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (3 ≤ extRun xs (i+0)))

def sm_implies_nExtRunGe4_p0_and_nSeed_p2_to_nSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nExtRunGe4_p0_and_nSeed_p2_to_nTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range)))

def sm_implies_nExtRunGe4_p0_and_nSeed_p2_to_nWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nExtRunGe4_p0_and_nTriple_p2_to_nContains1_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p0_and_nTriple_p2_to_nEndOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p0_and_nTriple_p2_to_nExtRunGe3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (3 ≤ extRun xs (i+0)))

def sm_implies_nExtRunGe4_p0_and_nTriple_p2_to_nSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nExtRunGe4_p0_and_nTriple_p2_to_nTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range)))

def sm_implies_nExtRunGe4_p0_and_nTriple_p2_to_nWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nExtRunGe4_p0_and_nWindow3_p2_to_nContains1_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p0_and_nWindow3_p2_to_nEndOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p0_and_nWindow3_p2_to_nExtRunGe3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (3 ≤ extRun xs (i+0)))

def sm_implies_nExtRunGe4_p0_and_nWindow3_p2_to_nSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nExtRunGe4_p0_and_nWindow3_p2_to_nTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range)))

def sm_implies_nExtRunGe4_p0_and_nWindow3_p2_to_nWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nExtRunGe4_p1_and_nSeed_p0_to_nContains1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nSeed_p0_to_nContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nSeed_p0_to_nEndOverlap_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nSeed_p0_to_nExtRunGe3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (3 ≤ extRun xs (i+2)))

def sm_implies_nExtRunGe4_p1_and_nSeed_p0_to_nSeed_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (Center.CanSeedCenter xs (i+2) = true))

def sm_implies_nExtRunGe4_p1_and_nSeed_p0_to_nTriple_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range)))

def sm_implies_nExtRunGe4_p1_and_nSeed_p0_to_nWindow3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true))

def sm_implies_nExtRunGe4_p1_and_nTriple_p0_to_nContains1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nTriple_p0_to_nContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nTriple_p0_to_nEndOverlap_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nTriple_p0_to_nExtRunGe3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (3 ≤ extRun xs (i+2)))

def sm_implies_nExtRunGe4_p1_and_nTriple_p0_to_nSeed_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (Center.CanSeedCenter xs (i+2) = true))

def sm_implies_nExtRunGe4_p1_and_nTriple_p0_to_nTriple_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range)))

def sm_implies_nExtRunGe4_p1_and_nTriple_p0_to_nWindow3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p0_to_nContains1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p0_to_nContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p0_to_nEndOverlap_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p0_to_nExtRunGe3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (3 ≤ extRun xs (i+2)))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p0_to_nSeed_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (Center.CanSeedCenter xs (i+2) = true))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p0_to_nTriple_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range)))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p0_to_nWindow3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true))

def sm_implies_nExtendsWith_p0_and_nSeed_p2_to_nContains1_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p0_and_nSeed_p2_to_nEndOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p0_and_nSeed_p2_to_nExtRunGe3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (3 ≤ extRun xs (i+0)))

def sm_implies_nExtendsWith_p0_and_nSeed_p2_to_nSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nExtendsWith_p0_and_nSeed_p2_to_nTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range)))

def sm_implies_nExtendsWith_p0_and_nSeed_p2_to_nWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nExtendsWith_p0_and_nTriple_p2_to_nContains1_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p0_and_nTriple_p2_to_nEndOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p0_and_nTriple_p2_to_nExtRunGe3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (3 ≤ extRun xs (i+0)))

def sm_implies_nExtendsWith_p0_and_nTriple_p2_to_nSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nExtendsWith_p0_and_nTriple_p2_to_nTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range)))

def sm_implies_nExtendsWith_p0_and_nTriple_p2_to_nWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nExtendsWith_p0_and_nWindow3_p2_to_nContains1_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (match xs[i+0]?, xs[i+0+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p0_and_nWindow3_p2_to_nEndOverlap_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p0_and_nWindow3_p2_to_nExtRunGe3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (3 ≤ extRun xs (i+0)))

def sm_implies_nExtendsWith_p0_and_nWindow3_p2_to_nSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nExtendsWith_p0_and_nWindow3_p2_to_nTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range)))

def sm_implies_nExtendsWith_p0_and_nWindow3_p2_to_nWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nExtendsWith_p1_and_nSeed_p0_to_nContains1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nSeed_p0_to_nContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nSeed_p0_to_nEndOverlap_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nSeed_p0_to_nExtRunGe3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (3 ≤ extRun xs (i+2)))

def sm_implies_nExtendsWith_p1_and_nSeed_p0_to_nSeed_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (Center.CanSeedCenter xs (i+2) = true))

def sm_implies_nExtendsWith_p1_and_nSeed_p0_to_nTriple_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range)))

def sm_implies_nExtendsWith_p1_and_nSeed_p0_to_nWindow3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true))

def sm_implies_nExtendsWith_p1_and_nTriple_p0_to_nContains1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nTriple_p0_to_nContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nTriple_p0_to_nEndOverlap_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nTriple_p0_to_nExtRunGe3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (3 ≤ extRun xs (i+2)))

def sm_implies_nExtendsWith_p1_and_nTriple_p0_to_nSeed_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (Center.CanSeedCenter xs (i+2) = true))

def sm_implies_nExtendsWith_p1_and_nTriple_p0_to_nTriple_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range)))

def sm_implies_nExtendsWith_p1_and_nTriple_p0_to_nWindow3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true))

def sm_implies_nExtendsWith_p1_and_nWindow3_p0_to_nContains1_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match xs[i+2]?, xs[i+2+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nWindow3_p0_to_nContains2_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nWindow3_p0_to_nEndOverlap_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nWindow3_p0_to_nExtRunGe3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (3 ≤ extRun xs (i+2)))

def sm_implies_nExtendsWith_p1_and_nWindow3_p0_to_nSeed_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (Center.CanSeedCenter xs (i+2) = true))

def sm_implies_nExtendsWith_p1_and_nWindow3_p0_to_nTriple_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range)))

def sm_implies_nExtendsWith_p1_and_nWindow3_p0_to_nWindow3_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 5 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true))

def sm_implies_nEndOverlap_p0_and_nExtRunGe4_p1_to_nExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (4 ≤ extRun xs (i+2)))

def sm_implies_nEndOverlap_p0_and_nExtRunGe4_p1_to_nExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtRunGe4_p1_to_nGapDown2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtRunGe4_p1_to_nGapUp2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtRunGe4_p1_to_nLeavesDown_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtRunGe4_p1_to_nLeavesUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtRunGe4_p1_to_pSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → ((Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nEndOverlap_p0_and_nExtRunGe4_p1_to_pTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nEndOverlap_p0_and_nExtRunGe4_p1_to_pWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nEndOverlap_p0_and_nExtendsWith_p1_to_nExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (4 ≤ extRun xs (i+2)))

def sm_implies_nEndOverlap_p0_and_nExtendsWith_p1_to_nExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtendsWith_p1_to_nGapDown2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtendsWith_p1_to_nGapUp2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtendsWith_p1_to_nLeavesDown_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtendsWith_p1_to_nLeavesUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nEndOverlap_p0_and_nExtendsWith_p1_to_pSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → ((Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nEndOverlap_p0_and_nExtendsWith_p1_to_pTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nEndOverlap_p0_and_nExtendsWith_p1_to_pWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nEndOverlap_p1_and_nExtRunGe4_p2_to_nContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nExtRunGe4_p2_to_nContains2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nExtRunGe4_p2_to_nEndOverlap_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nExtRunGe4_p2_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nExtRunGe4_p2_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nExtRunGe4_p2_to_nExtRunGe3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (3 ≤ extRun xs (i+3)))

def sm_implies_nEndOverlap_p1_and_nExtRunGe4_p2_to_nSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nEndOverlap_p1_and_nExtRunGe4_p2_to_nTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nEndOverlap_p1_and_nExtRunGe4_p2_to_nWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nEndOverlap_p1_and_nExtendsWith_p2_to_nContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nExtendsWith_p2_to_nContains2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nExtendsWith_p2_to_nEndOverlap_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nExtendsWith_p2_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nExtendsWith_p2_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nExtendsWith_p2_to_nExtRunGe3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (3 ≤ extRun xs (i+3)))

def sm_implies_nEndOverlap_p1_and_nExtendsWith_p2_to_nSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nEndOverlap_p1_and_nExtendsWith_p2_to_nTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nEndOverlap_p1_and_nExtendsWith_p2_to_nWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nEndOverlap_p2_and_nExtRunGe4_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+0))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nEndOverlap_p2_and_nExtRunGe4_p0_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+0))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nEndOverlap_p2_and_nExtendsWith_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nEndOverlap_p2_and_nExtendsWith_p0_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+2]?, xs[i+2+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nEndOverlap_p3_and_nExtRunGe4_p1_to_nContains1_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nEndOverlap_p3_and_nExtRunGe4_p1_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nEndOverlap_p3_and_nExtRunGe4_p1_to_nEndOverlap_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nEndOverlap_p3_and_nExtRunGe4_p1_to_nExtRunGe3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (3 ≤ extRun xs (i+1)))

def sm_implies_nEndOverlap_p3_and_nExtRunGe4_p1_to_nExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (4 ≤ extRun xs (i+0)))

def sm_implies_nEndOverlap_p3_and_nExtRunGe4_p1_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nEndOverlap_p3_and_nExtRunGe4_p1_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nEndOverlap_p3_and_nExtRunGe4_p1_to_nGapUp2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nEndOverlap_p3_and_nExtRunGe4_p1_to_nSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (Center.CanSeedCenter xs (i+1) = true))

def sm_implies_nEndOverlap_p3_and_nExtRunGe4_p1_to_nTriple_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range)))

def sm_implies_nEndOverlap_p3_and_nExtRunGe4_p1_to_nWindow3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true))

def sm_implies_nEndOverlap_p3_and_nExtRunGe4_p1_to_pSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → ((Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nEndOverlap_p3_and_nExtRunGe4_p1_to_pTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → ((overlapsList? (((xs.drop (i+0)).take 3).map Seg.range)))

def sm_implies_nEndOverlap_p3_and_nExtRunGe4_p1_to_pWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+1))) → (((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nEndOverlap_p3_and_nExtendsWith_p1_to_nContains1_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nEndOverlap_p3_and_nExtendsWith_p1_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nEndOverlap_p3_and_nExtendsWith_p1_to_nEndOverlap_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nEndOverlap_p3_and_nExtendsWith_p1_to_nExtRunGe3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (3 ≤ extRun xs (i+1)))

def sm_implies_nEndOverlap_p3_and_nExtendsWith_p1_to_nExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (4 ≤ extRun xs (i+0)))

def sm_implies_nEndOverlap_p3_and_nExtendsWith_p1_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nEndOverlap_p3_and_nExtendsWith_p1_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nEndOverlap_p3_and_nExtendsWith_p1_to_nGapUp2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nEndOverlap_p3_and_nExtendsWith_p1_to_nSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+1) = true))

def sm_implies_nEndOverlap_p3_and_nExtendsWith_p1_to_nTriple_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range)))

def sm_implies_nEndOverlap_p3_and_nExtendsWith_p1_to_nWindow3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true))

def sm_implies_nEndOverlap_p3_and_nExtendsWith_p1_to_pSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → ((Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nEndOverlap_p3_and_nExtendsWith_p1_to_pTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → ((overlapsList? (((xs.drop (i+0)).take 3).map Seg.range)))

def sm_implies_nEndOverlap_p3_and_nExtendsWith_p1_to_pWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe4_p1_to_nExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (4 ≤ extRun xs (i+2)))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe4_p1_to_nExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe4_p1_to_nGapDown2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe4_p1_to_nGapUp2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe4_p1_to_nLeavesDown_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe4_p1_to_nLeavesUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe4_p1_to_pSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+1))) → ((Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe4_p1_to_pTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+1))) → ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nExtRunGe3_p0_and_nExtRunGe4_p1_to_pWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nExtRunGe3_p0_and_nExtendsWith_p1_to_nExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (4 ≤ extRun xs (i+2)))

def sm_implies_nExtRunGe3_p0_and_nExtendsWith_p1_to_nExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nExtendsWith_p1_to_nGapDown2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nExtendsWith_p1_to_nGapUp2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nExtendsWith_p1_to_nLeavesDown_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nExtendsWith_p1_to_nLeavesUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtRunGe3_p0_and_nExtendsWith_p1_to_pSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → ((Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nExtRunGe3_p0_and_nExtendsWith_p1_to_pTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nExtRunGe3_p0_and_nExtendsWith_p1_to_pWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+0))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nExtRunGe3_p1_and_nExtRunGe4_p2_to_nContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nExtRunGe4_p2_to_nContains2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nExtRunGe4_p2_to_nEndOverlap_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nExtRunGe4_p2_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nExtRunGe4_p2_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nExtRunGe4_p2_to_nExtRunGe3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (3 ≤ extRun xs (i+3)))

def sm_implies_nExtRunGe3_p1_and_nExtRunGe4_p2_to_nSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nExtRunGe3_p1_and_nExtRunGe4_p2_to_nTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nExtRunGe3_p1_and_nExtRunGe4_p2_to_nWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nExtRunGe3_p1_and_nExtendsWith_p2_to_nContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nExtendsWith_p2_to_nContains2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nExtendsWith_p2_to_nEndOverlap_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nExtendsWith_p2_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nExtendsWith_p2_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nExtendsWith_p2_to_nExtRunGe3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (3 ≤ extRun xs (i+3)))

def sm_implies_nExtRunGe3_p1_and_nExtendsWith_p2_to_nSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nExtRunGe3_p1_and_nExtendsWith_p2_to_nTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nExtRunGe3_p1_and_nExtendsWith_p2_to_nWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nExtRunGe3_p2_and_nExtRunGe4_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (4 ≤ extRun xs (i+0))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtRunGe3_p2_and_nExtRunGe4_p0_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (4 ≤ extRun xs (i+0))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtRunGe3_p2_and_nExtendsWith_p0_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtRunGe3_p2_and_nExtendsWith_p0_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+2))) ∧ (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtRunGe3_p3_and_nExtRunGe4_p1_to_nContains1_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe3_p3_and_nExtRunGe4_p1_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe3_p3_and_nExtRunGe4_p1_to_nEndOverlap_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe3_p3_and_nExtRunGe4_p1_to_nExtRunGe3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (3 ≤ extRun xs (i+1)))

def sm_implies_nExtRunGe3_p3_and_nExtRunGe4_p1_to_nExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (4 ≤ extRun xs (i+0)))

def sm_implies_nExtRunGe3_p3_and_nExtRunGe4_p1_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe3_p3_and_nExtRunGe4_p1_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtRunGe3_p3_and_nExtRunGe4_p1_to_nGapUp2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nExtRunGe3_p3_and_nExtRunGe4_p1_to_nSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (Center.CanSeedCenter xs (i+1) = true))

def sm_implies_nExtRunGe3_p3_and_nExtRunGe4_p1_to_nTriple_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range)))

def sm_implies_nExtRunGe3_p3_and_nExtRunGe4_p1_to_nWindow3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true))

def sm_implies_nExtRunGe3_p3_and_nExtRunGe4_p1_to_pSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (4 ≤ extRun xs (i+1))) → ((Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nExtRunGe3_p3_and_nExtRunGe4_p1_to_pTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (4 ≤ extRun xs (i+1))) → ((overlapsList? (((xs.drop (i+0)).take 3).map Seg.range)))

def sm_implies_nExtRunGe3_p3_and_nExtRunGe4_p1_to_pWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (4 ≤ extRun xs (i+1))) → (((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nExtRunGe3_p3_and_nExtendsWith_p1_to_nContains1_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe3_p3_and_nExtendsWith_p1_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe3_p3_and_nExtendsWith_p1_to_nEndOverlap_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe3_p3_and_nExtendsWith_p1_to_nExtRunGe3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (3 ≤ extRun xs (i+1)))

def sm_implies_nExtRunGe3_p3_and_nExtendsWith_p1_to_nExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (4 ≤ extRun xs (i+0)))

def sm_implies_nExtRunGe3_p3_and_nExtendsWith_p1_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe3_p3_and_nExtendsWith_p1_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtRunGe3_p3_and_nExtendsWith_p1_to_nGapUp2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nExtRunGe3_p3_and_nExtendsWith_p1_to_nSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (Center.CanSeedCenter xs (i+1) = true))

def sm_implies_nExtRunGe3_p3_and_nExtendsWith_p1_to_nTriple_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range)))

def sm_implies_nExtRunGe3_p3_and_nExtendsWith_p1_to_nWindow3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true))

def sm_implies_nExtRunGe3_p3_and_nExtendsWith_p1_to_pSeed_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → ((Center.CanSeedCenter xs (i+0) = true))

def sm_implies_nExtRunGe3_p3_and_nExtendsWith_p1_to_pTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → ((overlapsList? (((xs.drop (i+0)).take 3).map Seg.range)))

def sm_implies_nExtRunGe3_p3_and_nExtendsWith_p1_to_pWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+3))) ∧ (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nExtRunGe4_p0_and_nSeed_p2_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtRunGe4_p0_and_nSeed_p2_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtRunGe4_p0_and_nTriple_p2_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtRunGe4_p0_and_nTriple_p2_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtRunGe4_p0_and_nWindow3_p2_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtRunGe4_p0_and_nWindow3_p2_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+0))) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nSeed_p0_to_nExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (4 ≤ extRun xs (i+2)))

def sm_implies_nExtRunGe4_p1_and_nSeed_p0_to_nExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nSeed_p0_to_nGapDown2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nSeed_p0_to_nGapUp2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nSeed_p0_to_nLeavesDown_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nSeed_p0_to_nLeavesUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nSeed_p0_to_pSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → ((Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nExtRunGe4_p1_and_nSeed_p0_to_pTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nExtRunGe4_p1_and_nSeed_p0_to_pWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nExtRunGe4_p1_and_nSeed_p3_to_nContains1_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nSeed_p3_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nSeed_p3_to_nEndOverlap_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nSeed_p3_to_nExtRunGe3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (3 ≤ extRun xs (i+1)))

def sm_implies_nExtRunGe4_p1_and_nSeed_p3_to_nExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (4 ≤ extRun xs (i+0)))

def sm_implies_nExtRunGe4_p1_and_nSeed_p3_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nSeed_p3_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nSeed_p3_to_nGapUp2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nSeed_p3_to_nSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (Center.CanSeedCenter xs (i+1) = true))

def sm_implies_nExtRunGe4_p1_and_nSeed_p3_to_nTriple_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range)))

def sm_implies_nExtRunGe4_p1_and_nSeed_p3_to_nWindow3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true))

def sm_implies_nExtRunGe4_p1_and_nSeed_p3_to_pTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → ((overlapsList? (((xs.drop (i+0)).take 3).map Seg.range)))

def sm_implies_nExtRunGe4_p1_and_nSeed_p3_to_pWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nExtRunGe4_p1_and_nTriple_p0_to_nExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (4 ≤ extRun xs (i+2)))

def sm_implies_nExtRunGe4_p1_and_nTriple_p0_to_nExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nTriple_p0_to_nGapDown2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nTriple_p0_to_nGapUp2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nTriple_p0_to_nLeavesDown_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nTriple_p0_to_nLeavesUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nTriple_p0_to_pTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nExtRunGe4_p1_and_nTriple_p0_to_pWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nExtRunGe4_p1_and_nTriple_p3_to_nContains1_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nTriple_p3_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nTriple_p3_to_nEndOverlap_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nTriple_p3_to_nExtRunGe3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (3 ≤ extRun xs (i+1)))

def sm_implies_nExtRunGe4_p1_and_nTriple_p3_to_nExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (4 ≤ extRun xs (i+0)))

def sm_implies_nExtRunGe4_p1_and_nTriple_p3_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nTriple_p3_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nTriple_p3_to_nGapUp2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nTriple_p3_to_nSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (Center.CanSeedCenter xs (i+1) = true))

def sm_implies_nExtRunGe4_p1_and_nTriple_p3_to_nTriple_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range)))

def sm_implies_nExtRunGe4_p1_and_nTriple_p3_to_nWindow3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true))

def sm_implies_nExtRunGe4_p1_and_nTriple_p3_to_pWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p0_to_nExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (4 ≤ extRun xs (i+2)))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p0_to_nExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p0_to_nGapDown2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p0_to_nGapUp2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p0_to_nLeavesDown_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p0_to_nLeavesUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p0_to_pWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p3_to_nContains1_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p3_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p3_to_nEndOverlap_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p3_to_nExtRunGe3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (3 ≤ extRun xs (i+1)))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p3_to_nExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (4 ≤ extRun xs (i+0)))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p3_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p3_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p3_to_nGapUp2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p3_to_nSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (Center.CanSeedCenter xs (i+1) = true))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p3_to_nTriple_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range)))

def sm_implies_nExtRunGe4_p1_and_nWindow3_p3_to_nWindow3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+1))) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true))

def sm_implies_nExtRunGe4_p2_and_nSeed_p1_to_nContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nSeed_p1_to_nContains2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nSeed_p1_to_nEndOverlap_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nSeed_p1_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nSeed_p1_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nSeed_p1_to_nExtRunGe3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (3 ≤ extRun xs (i+3)))

def sm_implies_nExtRunGe4_p2_and_nSeed_p1_to_nSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nExtRunGe4_p2_and_nSeed_p1_to_nTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nExtRunGe4_p2_and_nSeed_p1_to_nWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nExtRunGe4_p2_and_nTriple_p1_to_nContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nTriple_p1_to_nContains2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nTriple_p1_to_nEndOverlap_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nTriple_p1_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nTriple_p1_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nTriple_p1_to_nExtRunGe3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (3 ≤ extRun xs (i+3)))

def sm_implies_nExtRunGe4_p2_and_nTriple_p1_to_nSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nExtRunGe4_p2_and_nTriple_p1_to_nTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nExtRunGe4_p2_and_nTriple_p1_to_nWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nExtRunGe4_p2_and_nWindow3_p1_to_nContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nWindow3_p1_to_nContains2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nWindow3_p1_to_nEndOverlap_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nWindow3_p1_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nWindow3_p1_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nWindow3_p1_to_nExtRunGe3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (3 ≤ extRun xs (i+3)))

def sm_implies_nExtRunGe4_p2_and_nWindow3_p1_to_nSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nExtRunGe4_p2_and_nWindow3_p1_to_nTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nExtRunGe4_p2_and_nWindow3_p1_to_nWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nExtendsWith_p0_and_nSeed_p2_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtendsWith_p0_and_nSeed_p2_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+2) = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtendsWith_p0_and_nTriple_p2_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtendsWith_p0_and_nTriple_p2_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+2)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtendsWith_p0_and_nWindow3_p2_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtendsWith_p0_and_nWindow3_p2_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+2) (i+2+3)).isSome = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nSeed_p0_to_nExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (4 ≤ extRun xs (i+2)))

def sm_implies_nExtendsWith_p1_and_nSeed_p0_to_nExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nSeed_p0_to_nGapDown2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nSeed_p0_to_nGapUp2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nSeed_p0_to_nLeavesDown_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nSeed_p0_to_nLeavesUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nSeed_p0_to_pSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → ((Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nExtendsWith_p1_and_nSeed_p0_to_pTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nExtendsWith_p1_and_nSeed_p0_to_pWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+0) = true)) → (((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nExtendsWith_p1_and_nSeed_p3_to_nContains1_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nSeed_p3_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nSeed_p3_to_nEndOverlap_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nSeed_p3_to_nExtRunGe3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (3 ≤ extRun xs (i+1)))

def sm_implies_nExtendsWith_p1_and_nSeed_p3_to_nExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (4 ≤ extRun xs (i+0)))

def sm_implies_nExtendsWith_p1_and_nSeed_p3_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nSeed_p3_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nSeed_p3_to_nGapUp2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nSeed_p3_to_nSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (Center.CanSeedCenter xs (i+1) = true))

def sm_implies_nExtendsWith_p1_and_nSeed_p3_to_nTriple_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range)))

def sm_implies_nExtendsWith_p1_and_nSeed_p3_to_nWindow3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true))

def sm_implies_nExtendsWith_p1_and_nSeed_p3_to_pTriple_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → ((overlapsList? (((xs.drop (i+0)).take 3).map Seg.range)))

def sm_implies_nExtendsWith_p1_and_nSeed_p3_to_pWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+3) = true)) → (((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nExtendsWith_p1_and_nTriple_p0_to_nExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (4 ≤ extRun xs (i+2)))

def sm_implies_nExtendsWith_p1_and_nTriple_p0_to_nExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nTriple_p0_to_nGapDown2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nTriple_p0_to_nGapUp2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nTriple_p0_to_nLeavesDown_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nTriple_p0_to_nLeavesUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nTriple_p0_to_pTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → ((overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nExtendsWith_p1_and_nTriple_p0_to_pWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+0)).take 3).map Seg.range))) → (((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nExtendsWith_p1_and_nTriple_p3_to_nContains1_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nTriple_p3_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nTriple_p3_to_nEndOverlap_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nTriple_p3_to_nExtRunGe3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (3 ≤ extRun xs (i+1)))

def sm_implies_nExtendsWith_p1_and_nTriple_p3_to_nExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (4 ≤ extRun xs (i+0)))

def sm_implies_nExtendsWith_p1_and_nTriple_p3_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nTriple_p3_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nTriple_p3_to_nGapUp2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nTriple_p3_to_nSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (Center.CanSeedCenter xs (i+1) = true))

def sm_implies_nExtendsWith_p1_and_nTriple_p3_to_nTriple_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range)))

def sm_implies_nExtendsWith_p1_and_nTriple_p3_to_nWindow3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true))

def sm_implies_nExtendsWith_p1_and_nTriple_p3_to_pWindow3_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range))) → (((Center.window? xs (i+0) (i+0+3)).isSome = true))

def sm_implies_nExtendsWith_p1_and_nWindow3_p0_to_nExtRunGe4_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (4 ≤ extRun xs (i+2)))

def sm_implies_nExtendsWith_p1_and_nWindow3_p0_to_nExtendsWith_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nWindow3_p0_to_nGapDown2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nWindow3_p0_to_nGapUp2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nWindow3_p0_to_nLeavesDown_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nWindow3_p0_to_nLeavesUp_p2 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nWindow3_p0_to_pWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+0) (i+0+3)).isSome = true)) → (((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nExtendsWith_p1_and_nWindow3_p3_to_nContains1_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (match xs[i+1]?, xs[i+1+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nWindow3_p3_to_nContains2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nWindow3_p3_to_nEndOverlap_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nWindow3_p3_to_nExtRunGe3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (3 ≤ extRun xs (i+1)))

def sm_implies_nExtendsWith_p1_and_nWindow3_p3_to_nExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (4 ≤ extRun xs (i+0)))

def sm_implies_nExtendsWith_p1_and_nWindow3_p3_to_nExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nWindow3_p3_to_nGapDown2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapDown a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nWindow3_p3_to_nGapUp2_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (match xs[i+0]?, xs[i+0+2]? with | some a, some b => gapUp a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p1_and_nWindow3_p3_to_nSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (Center.CanSeedCenter xs (i+1) = true))

def sm_implies_nExtendsWith_p1_and_nWindow3_p3_to_nTriple_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range)))

def sm_implies_nExtendsWith_p1_and_nWindow3_p3_to_nWindow3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+1) (i+1+3), xs[i+1+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true)) → (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true))

def sm_implies_nExtendsWith_p2_and_nSeed_p1_to_nContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nSeed_p1_to_nContains2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nSeed_p1_to_nEndOverlap_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nSeed_p1_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nSeed_p1_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nSeed_p1_to_nExtRunGe3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (3 ≤ extRun xs (i+3)))

def sm_implies_nExtendsWith_p2_and_nSeed_p1_to_nSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nExtendsWith_p2_and_nSeed_p1_to_nTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nExtendsWith_p2_and_nSeed_p1_to_nWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nExtendsWith_p2_and_nTriple_p1_to_nContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nTriple_p1_to_nContains2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nTriple_p1_to_nEndOverlap_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nTriple_p1_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nTriple_p1_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nTriple_p1_to_nExtRunGe3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (3 ≤ extRun xs (i+3)))

def sm_implies_nExtendsWith_p2_and_nTriple_p1_to_nSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nExtendsWith_p2_and_nTriple_p1_to_nTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nExtendsWith_p2_and_nTriple_p1_to_nWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_nExtendsWith_p2_and_nWindow3_p1_to_nContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nWindow3_p1_to_nContains2_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nWindow3_p1_to_nEndOverlap_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match xs[i+3]?, xs[i+3+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nWindow3_p1_to_nExpansionDown_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nWindow3_p1_to_nExpansionUp_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nWindow3_p1_to_nExtRunGe3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (3 ≤ extRun xs (i+3)))

def sm_implies_nExtendsWith_p2_and_nWindow3_p1_to_nSeed_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (Center.CanSeedCenter xs (i+3) = true))

def sm_implies_nExtendsWith_p2_and_nWindow3_p1_to_nTriple_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (overlapsList? (((xs.drop (i+3)).take 3).map Seg.range)))

def sm_implies_nExtendsWith_p2_and_nWindow3_p1_to_nWindow3_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 6 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ ((Center.window? xs (i+3) (i+3+3)).isSome = true))

def sm_implies_pExpansionDown_p0_and_pLeavesDown_p3_to_pContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pExpansionDown_p0_and_pLeavesDown_p3_to_pEndOverlap_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_pExpansionDown_p0_and_pLeavesDown_p3_to_pExtRunGe3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((3 ≤ extRun xs (i+1)))

def sm_implies_pExpansionDown_p0_and_pLeavesDown_p3_to_pExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((4 ≤ extRun xs (i+0)))

def sm_implies_pExpansionDown_p0_and_pLeavesDown_p3_to_pExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExpansionDown_p0_and_pLeavesDown_p3_to_pSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((Center.CanSeedCenter xs (i+1) = true))

def sm_implies_pExpansionDown_p0_and_pLeavesDown_p3_to_pTriple_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → ((overlapsList? (((xs.drop (i+1)).take 3).map Seg.range)))

def sm_implies_pExpansionDown_p0_and_pLeavesDown_p3_to_pWindow3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionDown | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False)) → (((Center.window? xs (i+1) (i+1+3)).isSome = true))

def sm_implies_pExpansionUp_p0_and_pLeavesUp_p3_to_pContains1_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match xs[i+3]?, xs[i+3+1]? with | some a, some b => a.range.contains b.range | _, _ => False))

def sm_implies_pExpansionUp_p0_and_pLeavesUp_p3_to_pEndOverlap_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False))

def sm_implies_pExpansionUp_p0_and_pLeavesUp_p3_to_pExtRunGe3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((3 ≤ extRun xs (i+1)))

def sm_implies_pExpansionUp_p0_and_pLeavesUp_p3_to_pExtRunGe4_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((4 ≤ extRun xs (i+0)))

def sm_implies_pExpansionUp_p0_and_pLeavesUp_p3_to_pExtendsWith_p0 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((match Center.window? xs (i+0) (i+0+3), xs[i+0+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_pExpansionUp_p0_and_pLeavesUp_p3_to_pSeed_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((Center.CanSeedCenter xs (i+1) = true))

def sm_implies_pExpansionUp_p0_and_pLeavesUp_p3_to_pTriple_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → ((overlapsList? (((xs.drop (i+1)).take 3).map Seg.range)))

def sm_implies_pExpansionUp_p0_and_pLeavesUp_p3_to_pWindow3_p1 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    ((match Center.window? xs (i) (i+3), Center.window? xs (i+3) (i+3+3) with | some a, some b => relPos a.zZone b.zZone = .expansionUp | _, _ => False)) ∧ ((match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False)) → (((Center.window? xs (i+1) (i+1+3)).isSome = true))

def sm_implies_nEndOverlap_p1_and_nExtRunGe4_p2_to_nExtRunGe4_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (4 ≤ extRun xs (i+3)))

def sm_implies_nEndOverlap_p1_and_nExtRunGe4_p2_to_nExtendsWith_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nExtRunGe4_p2_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nExtRunGe4_p2_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nExtendsWith_p2_to_nExtRunGe4_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (4 ≤ extRun xs (i+3)))

def sm_implies_nEndOverlap_p1_and_nExtendsWith_p2_to_nExtendsWith_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nExtendsWith_p2_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nEndOverlap_p1_and_nExtendsWith_p2_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match xs[i+1]?, xs[i+1+2]? with | some a, some b => overlaps a.range b.range | _, _ => False)) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nExtRunGe4_p2_to_nExtRunGe4_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (4 ≤ extRun xs (i+3)))

def sm_implies_nExtRunGe3_p1_and_nExtRunGe4_p2_to_nExtendsWith_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nExtRunGe4_p2_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nExtRunGe4_p2_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (4 ≤ extRun xs (i+2))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nExtendsWith_p2_to_nExtRunGe4_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (4 ≤ extRun xs (i+3)))

def sm_implies_nExtRunGe3_p1_and_nExtendsWith_p2_to_nExtendsWith_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nExtendsWith_p2_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtRunGe3_p1_and_nExtendsWith_p2_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (3 ≤ extRun xs (i+1))) ∧ (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nSeed_p1_to_nExtRunGe4_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (4 ≤ extRun xs (i+3)))

def sm_implies_nExtRunGe4_p2_and_nSeed_p1_to_nExtendsWith_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nSeed_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nSeed_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nTriple_p1_to_nExtRunGe4_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (4 ≤ extRun xs (i+3)))

def sm_implies_nExtRunGe4_p2_and_nTriple_p1_to_nExtendsWith_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nTriple_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nTriple_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nWindow3_p1_to_nExtRunGe4_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (4 ≤ extRun xs (i+3)))

def sm_implies_nExtRunGe4_p2_and_nWindow3_p1_to_nExtendsWith_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nWindow3_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtRunGe4_p2_and_nWindow3_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (4 ≤ extRun xs (i+2))) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nSeed_p1_to_nExtRunGe4_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (4 ≤ extRun xs (i+3)))

def sm_implies_nExtendsWith_p2_and_nSeed_p1_to_nExtendsWith_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nSeed_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nSeed_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (Center.CanSeedCenter xs (i+1) = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nTriple_p1_to_nExtRunGe4_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (4 ≤ extRun xs (i+3)))

def sm_implies_nExtendsWith_p2_and_nTriple_p1_to_nExtendsWith_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nTriple_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nTriple_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ (overlapsList? (((xs.drop (i+1)).take 3).map Seg.range))) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nWindow3_p1_to_nExtRunGe4_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (4 ≤ extRun xs (i+3)))

def sm_implies_nExtendsWith_p2_and_nWindow3_p1_to_nExtendsWith_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.extendsWith s | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nWindow3_p1_to_nLeavesDown_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesDown s | _, _ => False))

def sm_implies_nExtendsWith_p2_and_nWindow3_p1_to_nLeavesUp_p3 : Prop :=
  ∀ {P : Type u} [LinearOrder P] (z : Zigzag P) (i : Nat),
    i + 7 ≤ z.val.items.length →
    let xs := z.val.items
    (¬ (match Center.window? xs (i+2) (i+2+3), xs[i+2+3]? with | some z, some s => z.extendsWith s | _, _ => False)) ∧ (¬ ((Center.window? xs (i+1) (i+1+3)).isSome = true)) → (¬ (match Center.window? xs (i+3) (i+3+3), xs[i+3+3]? with | some z, some s => z.leavesUp s | _, _ => False))
