import Geometry
import Chan.Proofs.CenterBasics
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center Chan.Defs.Signal
open Chan.Proofs.CenterBasics ChanLab.Signal
namespace Fund7c
variable {P : Type} [LinearOrder P]

/-- 末覆盖段离开时要复查实际起价位于先前波动内；跳空离开时此项不读。 -/
def startGate (xs : List (Seg P)) (z : Center P) (i : Nat) (entry : P) : Bool :=
  if i == z.stop then true
  else match xs.extract z.start i with
    | [] => false
    | a :: prior =>
      let h := hullInterval a.range (prior.map Seg.range)
      decide (h.lo ≤ entry ∧ entry ≤ h.hi)

/-- 位置守卫先按纯形状取第一格，再查成核及起价；不在起价失败后试用第二格。 -/
def firstSlot (xs : List (Seg P)) (z : Center P) (i : Nat) : Prop :=
  i + 1 = z.stop ∨ (i = z.stop ∧ z.thirdShapeAt .up xs (z.stop - 1) = false)

def actualShape (xs : List (Seg P)) (z : Center P) (i : Nat) : Prop :=
  xs.extract z.start z.stop = z.cover ∧ ∃ leave back,
    xs[i]? = some leave ∧ xs[i+1]? = some back ∧
    (i + 1 = z.stop ∨ (i = z.stop ∧ z.core.hi < leave.range.lo)) ∧
    z.core.hi < leave.range.hi ∧ back.dir = .down ∧ z.core.hi < back.range.lo

theorem kernelShape (xs : List (Seg P)) (z : Center P) (i : Nat) :
    z.thirdShapeAt .up xs i = true ↔ actualShape xs z i := thirdShapeAt_up_iff z xs i

/-- 主线正式布尔值，逐守卫的 iff；入口价格用真实 prices?，而非包络端点。 -/
theorem third_iff (d : Decomposition P) (c : Nat) :
    isThirdBuy d c = true ↔
      0 < d.depth ∧ 2 ≤ c ∧ ∃ z entry exit,
        d.recent d.origin c = some z ∧ d.prices? (c-2) = some (entry,exit) ∧
        phaseAt d c = some .departure ∧ phaseAt d (c-2) = some .oscillation ∧
        z.start+3 ≤ c-2 ∧ firstSlot d.steps z (c-2) ∧
        actualShape d.steps z (c-2) ∧ startGate d.steps z (c-2) entry = true := by
  by_cases hlt : c < 2
  · simp [isThirdBuy, thirdPoint, thirdGeometry, hlt, Nat.not_le_of_lt hlt]
  have hle : 2 ≤ c := by omega
  cases hr : d.recent d.origin c with
  | none => simp [isThirdBuy, thirdPoint, thirdGeometry, hlt, hr]
  | some z =>
    cases hp : d.prices? (c-2) with
    | none => simp [isThirdBuy, thirdPoint, thirdGeometry, hlt, hr, hp]
    | some pair =>
      rcases pair with ⟨en,ex⟩
      simp only [isThirdBuy, thirdPoint, thirdGeometry, hlt,
        ↓reduceIte, hr, hp, Bool.and_eq_true, decide_eq_true_eq, hle, true_and,
        Option.some.injEq, Prod.mk.injEq]
      change (_ ∧ ((_ ∧ startGate _ _ _ _ = true) ∧ _) ∧ _) ↔ _
      rw [thirdAt_iff, kernelShape]
      unfold firstSlot
      constructor
      · rintro ⟨hd, ⟨⟨⟨hm,hs,hslot⟩, hg⟩,hp1⟩,hp0⟩
        exact ⟨hd,z,en,ex,rfl,⟨rfl,rfl⟩,hp1,hp0,hm,hslot,hs,hg⟩
      · rintro ⟨hd, _, _, _, rfl, ⟨rfl,rfl⟩,hp1,hp0,hm,hslot,hs,hg⟩
        exact ⟨hd, ⟨⟨⟨hm,hs,hslot⟩,hg⟩,hp1⟩,hp0⟩

/-- 保留任意合法局部规范塔、正深度、origin=0、固定认证器以及底段/本层实际端价。 -/
structure InScope (ps : List ℚ) (base : AltSeq ℚ) (k : Nat)
    (t : LocalCanonicalDecomp Fund7a.rule .firstSegment base) (d : Decomposition ℚ) : Prop where
  positive : ∀ p ∈ ps, 0 < p
  basePrices : base.items.all (Fund7a.pricesTrue ps) = true
  positiveLevel : 0 < k
  extracted : Decomposition.ofTowerStage? t.val k (Fund7a.certify k) = some d
  atDepth : d.depth = k
  originZero : d.origin = 0
  sourcePrices : Fund7a.actual ps d = true

theorem fund_iff {ps base k t d} (s : InScope ps base k t d) (c : Nat) :
    isThirdBuy d c = true ↔
      2 ≤ c ∧ ∃ z en ex, d.recent 0 c = some z ∧
        d.prices? (c-2) = some (en,ex) ∧ phaseAt d c = some .departure ∧
        phaseAt d (c-2) = some .oscillation ∧ z.start+3 ≤ c-2 ∧
        firstSlot d.steps z (c-2) ∧ actualShape d.steps z (c-2) ∧
        startGate d.steps z (c-2) en = true := by
  simpa only [s.atDepth, s.positiveLevel, true_and, s.originZero] using third_iff d c

theorem sameBack_strict {ps base k t d} (s : InScope ps base k t d)
    {c : Nat} {z : Center ℚ} {back : Seg ℚ}
    (hz : d.recent d.origin c = some z) (hb : d.steps[c-1]? = some back)
    (hbuy : isThirdBuy d c = true) : z.core.hi < back.range.lo := by
  obtain ⟨hc, z', _, _, hr, _, _, _, _, _, hshape, _⟩ := (fund_iff s c).mp hbuy
  rw [s.originZero, hr] at hz
  cases hz
  obtain ⟨_, _, bk, _, hbk, _, _, _, h⟩ := hshape
  have idx : c-2+1 = c-1 := by omega
  rw [idx, hb] at hbk
  cases hbk
  exact h

/-- 固定同一枢、同一回试及其余真实守卫后，回试全段越沿才成为充要条件。 -/
theorem guarded_converse {ps base k t d} (s : InScope ps base k t d)
    {c : Nat} {z : Center ℚ} {l b : Seg ℚ} {en ex : ℚ}
    (hc : 2 ≤ c) (hz : d.recent d.origin c = some z)
    (hp : d.prices? (c-2) = some (en,ex))
    (pend : phaseAt d c = some .departure) (pstart : phaseAt d (c-2) = some .oscillation)
    (formed : z.start+3 ≤ c-2) (first : firstSlot d.steps z (c-2))
    (win : d.steps.extract z.start z.stop = z.cover)
    (hl : d.steps[c-2]? = some l) (hb : d.steps[c-1]? = some b)
    (position : (c-2)+1 = z.stop ∨ (c-2 = z.stop ∧ z.core.hi < l.range.lo))
    (top : z.core.hi < l.range.hi) (down : b.dir = .down)
    (start : startGate d.steps z (c-2) en = true) :
    isThirdBuy d c = true ↔ z.core.hi < b.range.lo := by
  refine ⟨sameBack_strict s hz hb, ?_⟩
  intro above
  rw [s.originZero] at hz
  have idx : c-2+1 = c-1 := by omega
  apply (fund_iff s c).mpr
  exact ⟨hc, z, en, ex, hz, hp, pend, pstart, formed, first,
    ⟨win, l, b, hl, idx ▸ hb, position, top, down, above⟩, start⟩

theorem pullbackVsThirdBuy {ps base k t d} (s : InScope ps base k t d)
    {c : Nat} {z : Center ℚ} {back : Seg ℚ}
    (hz : d.recent d.origin c = some z) (hb : d.steps[c-1]? = some back)
    (ht : back.range.lo ≤ z.core.hi) : isThirdBuy d c = false := by
  cases h : isThirdBuy d c with
  | false => rfl
  | true => exact False.elim ((not_lt_of_ge ht) (sameBack_strict s hz hb h))

end Fund7c
