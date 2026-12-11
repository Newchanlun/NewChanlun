import Fractals
import Mathlib.Data.List.Forall2

set_option linter.unusedSimpArgs false

namespace QCert
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {I P : Type} [LinearOrder P]

abbrev Bounds (I : Type) := I × I
def refs (k : Key I) : Bounds I := (k.lo,k.hi)
def PricesFit (t : I → Bar P) (k : Bounds I) (b : Bar P) : Prop :=
  (t k.1).lo = b.lo ∧ (t k.2).hi = b.hi

def boundsUp (a b : Bounds I) : C I Bool := do
  if ← cmp .lo .lt a.1 b.1 then cmp .hi .lt a.2 b.2 else pure false

theorem bounds_up_correct {t : I → Bar P} {a b : Bounds I} {x y : Bar P}
    (ha : PricesFit t a x) (hb : PricesFit t b y) :
    Prog.run (oracle t) (boundsUp a b) = decide (x.strictUp y) := by
  simp [boundsUp,cmp,oracle,price,ha.1,hb.1,Bar.strictUp]
  split <;> simp_all [oracle,price,ha.2,hb.2]

def hullStep (a b : Bounds I) : C I (Bounds I) := do
  let l ← cmp .lo .le a.1 b.1
  let h ← cmp .hi .le a.2 b.2
  pure (if l then a.1 else b.1, if h then b.2 else a.2)
def hull (f : Pivot I) : C I (Bounds I) := do
  let u ← hullStep (refs f.middle) (refs f.left)
  hullStep u (refs f.right)

private def joinBar (a b : Bar P) : Bar P :=
  ⟨min a.lo b.lo,max a.hi b.hi,(min_le_left _ _).trans (a.ordered.trans (le_max_left _ _))⟩

private theorem hull_step_correct {t : I → Bar P} {a b : Bounds I} {x y : Bar P}
    (ha : PricesFit t a x) (hb : PricesFit t b y) :
    PricesFit t (Prog.run (oracle t) (hullStep a b)) (joinBar x y) := by
  simp only [hullStep, Prog.run_bind,cmp,Prog.run_read,Prog.run_pure,oracle,price,ha.1,hb.1,ha.2,hb.2,
    decide_eq_true_eq,PricesFit,joinBar]
  constructor
  · split <;> simp_all [ha.1,hb.1,min_eq_left,min_eq_right,le_of_lt]
  · split <;> simp_all [ha.2,hb.2,max_eq_left,max_eq_right,le_of_lt]

theorem hull_correct {t : I → Bar P} {a : Pivot I} {f : LocalFractal P}
    (h : FitsPivot t a f) : PricesFit t (Prog.run (oracle t) (hull a)) f.range := by
  simp only [hull,Prog.run_bind]
  exact hull_step_correct (hull_step_correct (x := f.middle.range) (y := f.left.range)
    ⟨h.middle.lo,h.middle.hi⟩ ⟨h.left.lo,h.left.hi⟩) ⟨h.right.lo,h.right.hi⟩

def tipAt (a : Pivot I) := match a.kind with
  | .top => a.middle.highAt | .bottom => a.middle.lowAt

theorem tip_correct {t : I → Bar P} {a : Pivot I} {x : LocalFractal P} (h : FitsPivot t a x) :
    tipAt a = x.extremeAt := by
  simp only [tipAt,LocalFractal.extremeAt,h.kind]
  cases x.kind <;> first | exact h.middle.highAt | exact h.middle.lowAt

def envelope (lo hi : I) : List (Key I) → C I Bool
  | [] => pure true
  | k::ks => do
    if ← cmp .lo .le lo k.lo then
      if ← cmp .hi .le k.hi hi then envelope lo hi ks else pure false
    else pure false

theorem envelope_correct (t : I → Bar P) (lo hi : I) {ks bs} (h : List.Forall₂ (Fits t) ks bs) :
    Prog.run (oracle t) (envelope lo hi ks) = bs.all (fun b =>
      decide ((t lo).lo ≤ b.range.lo) && decide (b.range.hi ≤ (t hi).hi)) := by
  induction h with
  | nil => rfl
  | cons hf _ ih =>
    simp only [envelope,Prog.run_bind,run_ite,Prog.run_pure,cmp,Prog.run_read,oracle,price,
      hf.lo,hf.hi,ih,List.all_cons]
    split <;> (try split) <;> simp_all

/-- a 是底、b 是顶（可不按时间），方向已经排好。只在规则要求时取三根凸包。 -/
def bandsOK (r : PenRule) (bot top : Pivot I) (window : List (Key I)) : C I Bool := do
  if ← upQ bot.middle top.middle then
    let ok ← if r.requireDisjointFractal then do
        let b ← hull bot
        let t ← hull top
        boundsUp b t
      else pure true
    if ok then envelope bot.middle.lo top.middle.hi window else pure false
  else pure false

theorem bands_correct {t : I → Bar P} {a b : Pivot I} {x y : LocalFractal P}
    (ha : FitsPivot t a x) (hb : FitsPivot t b y) (r : PenRule) {ks bs}
    (h : List.Forall₂ (Fits t) ks bs) :
    Prog.run (oracle t) (bandsOK r a b ks) = true ↔
    x.middle.range.strictUp y.middle.range ∧
    (r.requireDisjointFractal = true → x.range.strictUp y.range) ∧
    bs.all (fun z => decide (x.middle.range.lo ≤ z.range.lo) &&
      decide (z.range.hi ≤ y.middle.range.hi)) = true := by
  simp only [bandsOK,Prog.run_bind,run_ite,up_correct ha.middle hb.middle,Prog.run_pure,
    bounds_up_correct (hull_correct ha) (hull_correct hb),envelope_correct t _ _ h,
    ha.middle.lo,hb.middle.hi,decide_eq_true_eq]
  cases r.requireDisjointFractal <;> by_cases h1 : x.middle.range.strictUp y.middle.range <;>
    by_cases h2 : x.range.strictUp y.range <;> simp_all <;> first | exact fun _ => h1 | exact ⟨fun h => ⟨h1,h2,h⟩,fun h => h.2.2⟩

def edgeQ (r : PenRule) (ks : List (Key I)) (a b : Pivot I) : C I Bool :=
  if a.kind ≠ b.kind ∧ a.first + 3 ≤ b.first ∧ a.first + 1 + r.minMergedSpan ≤ b.first + 1 ∧
       tipAt a + 1 + r.minRawSpan ≤ tipAt b then
    let window := (ks.drop (a.first+1)).take ((b.first+1) - (a.first+1) + 1)
    if a.kind = .bottom then bandsOK r a b window else bandsOK r b a window
  else pure false

theorem edge_correct {t : I → Bar P} {a b : Pivot I} {x y : LocalFractal P}
    (ha : FitsPivot t a x) (hb : FitsPivot t b y) (r : PenRule) {ks bs}
    (h : List.Forall₂ (Fits t) ks bs) :
    Prog.run (oracle t) (edgeQ r ks a b) = true ↔ ValidPenPair r bs x y := by
  have hw := List.forall₂_take (y.center - x.center + 1) (List.forall₂_drop x.center h)
  simp only [edgeQ,run_ite,Prog.run_pure,ha.first,hb.first,ha.kind,hb.kind,tip_correct ha,
    tip_correct hb]
  have cx : x.first + 1 = x.center := rfl
  have cy : y.first + 1 = y.center := rfl
  rw [cx,cy]
  by_cases hg : x.kind ≠ y.kind ∧ x.first + 3 ≤ y.first ∧ x.center + r.minMergedSpan ≤ y.center ∧
      x.extremeAt + 1 + r.minRawSpan ≤ y.extremeAt
  · rw [ite_eq_left hg]
    obtain ⟨hk,hf,hm,ht⟩ := hg
    cases hx : x.kind <;> cases hy : y.kind <;> simp_all only [ne_eq,not_true_eq_false,not_false_eq_true]
    all_goals
      simp only [ValidPenPair,ne_eq,hx,hy,reduceCtorEq,not_false_eq_true,hf,hm,ht,true_and,
        ite_true,ite_false,LocalFractal.extreme]
      first
      | rw [bands_correct ha hb r hw]
      | rw [bands_correct hb ha r hw]
      constructor
      · rintro ⟨hu,hd,he⟩
        refine ⟨hu,hd,?_⟩
        first
        | have hl := hu.1.le.trans y.middle.range.ordered
          simpa [min_eq_left hl,max_eq_right hl] using he
        | have hl := hu.1.le.trans x.middle.range.ordered
          simpa [min_eq_right hl,max_eq_left hl] using he
      · rintro ⟨hu,hd,he⟩
        refine ⟨hu,hd,?_⟩
        first
        | have hl := hu.1.le.trans y.middle.range.ordered
          simpa [min_eq_left hl,max_eq_right hl] using he
        | have hl := hu.1.le.trans x.middle.range.ordered
          simpa [min_eq_right hl,max_eq_left hl] using he
  · rw [ite_eq_right hg]
    constructor
    · intro hh; cases hh
    · intro he; exact (hg ⟨he.1,he.2.1,he.2.2.1,he.2.2.2.1⟩).elim

end QCert
