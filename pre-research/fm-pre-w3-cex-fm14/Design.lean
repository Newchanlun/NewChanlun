module
public import Charts
public import Compression
import Mathlib.Tactic.FinCases
public import Chan.Proofs.InterfaceLaws
@[expose] public section
namespace Fm14Review
open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Proofs.SymmetryBasics
universe u v
variable {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]

theorem bar_natural_invariant (Φ : List (Bar P) → Prop) (Ψ : List (Bar Q) → Prop)
    (test : ∀ m, List (Bar (Fin m)) → Prop)
    (hP : ∀ m (cs : List (Bar (Fin m))) (f : OrderEmb (Fin m) P),
      Φ (cs.map (mapBarEmb f)) ↔ test m cs)
    (hQ : ∀ m (cs : List (Bar (Fin m))) (g : OrderEmb (Fin m) Q),
      Ψ (cs.map (mapBarEmb g)) ↔ test m cs)
    {xs : List (Bar P)} {ys : List (Bar Q)} (h : SameOrderType xs ys) :
    Φ xs ↔ Ψ ys := by
  obtain ⟨m, _, cs, ⟨f,rfl⟩, ⟨g,rfl⟩⟩ := common_bar_model.mp h
  exact (hP m cs f).trans (hQ m cs g).symm

theorem small_model_reduction {n : Nat}
    (Φ : List (Bar P) → Prop) (φ : List (Bar (Fin (2*n+1))) → Prop)
    (hΦ : ∀ xs ys, xs.length = n → SameOrderType xs ys → (Φ xs ↔ φ ys))
    (hsmall : ∀ ys, ys.length = n → φ ys) :
    ∀ xs, xs.length = n → Φ xs := by
  intro xs hn
  subst n
  exact (hΦ _ _ rfl (Fm14Review.compress_sameOrderType xs)).mpr
    (hsmall _ (SmallModel.compress xs).length_eq)

def SegImage {m : Nat} (cs : List (Seg (Fin m))) (xs : List (Seg P)) : Prop :=
  ∃ f : OrderEmb (Fin m) P, cs.map (Seg.mapEmb f) = xs

def segShape (xs : List (Seg P)) := xs.map fun s => (s.dir, s.source)

def segPrice (s : Seg P) : Fin 4 → P
  | 0 => s.range.lo
  | 1 => s.range.hi
  | 2 => s.entry
  | 3 => s.exit

def SameSegOrderType (xs : List (Seg P)) (ys : List (Seg Q)) : Prop :=
  segShape xs = segShape ys ∧
  ∀ (i j : Nat) (a b : Seg P) (c d : Seg Q), xs[i]? = some a → xs[j]? = some b →
    ys[i]? = some c → ys[j]? = some d → ∀ k l : Fin 4,
    (segPrice a k ≤ segPrice b l ↔ segPrice c k ≤ segPrice d l)

private theorem price_map (f : OrderEmb P Q) (s : Seg P) (k : Fin 4) :
    segPrice (s.mapEmb f) k = f.apply (segPrice s k) := by
  fin_cases k <;> rfl

private theorem eqSeg {a b : Seg P} (d : a.dir = b.dir) (l : a.range.lo = b.range.lo)
    (u : a.range.hi = b.range.hi) (s : a.source = b.source)
    (e : a.entry = b.entry) (x : a.exit = b.exit) : a = b := by
  cases a; cases b; congr 1
  case e_range => apply Chan.Proofs.InterfaceLaws.bar_ext <;> assumption

theorem common_seg_model {xs : List (Seg P)} {ys : List (Seg Q)} :
    SameSegOrderType xs ys ↔ ∃ m ≤ 4 * xs.length, ∃ cs : List (Seg (Fin m)),
      SegImage cs xs ∧ SegImage cs ys := by
  constructor
  swap
  · rintro ⟨m,_,cs,⟨f,rfl⟩,⟨g,rfl⟩⟩
    refine ⟨by simp [segShape, List.map_map, Function.comp_def, Seg.mapEmb], ?_⟩
    intro i j a b c d ha hb hc hd k l
    simp only [List.getElem?_map] at ha hb hc hd
    cases h1 : cs[i]? <;> simp [h1] at ha hc
    cases h2 : cs[j]? <;> simp [h2] at hb hd
    subst a; subst b; subst c; subst d
    simp only [price_map, f.le_iff, g.le_iff]
  intro h
  have len : xs.length = ys.length := by
    simpa [segShape] using congrArg List.length h.1
  let X (i : Fin xs.length) := xs[i.val]
  let Y (i : Fin xs.length) := ys[i.val]'(len ▸ i.isLt)
  let t := fun (i : Fin xs.length × Fin 4) => segPrice (X i.1) i.2
  let t' := fun (i : Fin xs.length × Fin 4) => segPrice (Y i.1) i.2
  have ord (i j : Fin xs.length × Fin 4) : t i ≤ t j ↔ t' i ≤ t' j :=
    h.2 i.1.val j.1.val _ _ _ _ (List.getElem?_eq_getElem i.1.isLt)
      (List.getElem?_eq_getElem j.1.isLt) (List.getElem?_eq_getElem (len ▸ i.1.isLt))
      (List.getElem?_eq_getElem (len ▸ j.1.isLt)) _ _
  have shapeAt (i : Fin xs.length) : ((X i).dir,(X i).source) = ((Y i).dir,(Y i).source) := by
    have hiy : i.val < ys.length := len ▸ i.isLt
    have hs := congrArg (fun z : List (Dir × Span) => z[i.val]?) h.1
    simpa only [segShape,List.getElem?_map,List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem hiy,Option.map_some,Option.some.injEq] using hs
  obtain ⟨m, hm, r, f, g, hf, hg⟩ := charts t t' ord
  have bound : m ≤ 4 * xs.length := by simpa [Nat.mul_comm] using hm
  let cell (i : Fin xs.length) : Seg (Fin m) :=
    let s := xs[i.val]
    let H (a b : Fin 4) (h : segPrice s a ≤ segPrice s b) : r (i,a) ≤ r (i,b) :=
      (f.le_iff _ _).mp (by rw [hf,hf]; exact h)
    ⟨s.dir, ⟨r (i,0),r (i,1), H 0 1 s.range.ordered⟩, s.source,
      r (i,2),r (i,3), ⟨H 0 2 s.entryInside.1,H 2 1 s.entryInside.2⟩,
      ⟨H 0 3 s.exitInside.1,H 3 1 s.exitInside.2⟩⟩
  let cs := List.ofFn cell
  refine ⟨m, bound, cs, ⟨f, ?_⟩, ⟨g, ?_⟩⟩
  · apply List.ext_getElem (by simp [cs])
    intro i hi hx
    let j : Fin xs.length := ⟨i,hx⟩
    simp only [cs, List.getElem_map, List.getElem_ofFn]
    exact eqSeg rfl (hf (j,0)) (hf (j,1)) rfl (hf (j,2)) (hf (j,3))
  · apply List.ext_getElem (by simpa [cs] using len)
    intro i hi hy
    let j : Fin xs.length := ⟨i,len.symm ▸ hy⟩
    simp only [cs, List.getElem_map, List.getElem_ofFn]
    exact eqSeg (congrArg Prod.fst (shapeAt j)) (hg (j,0)) (hg (j,1))
      (congrArg Prod.snd (shapeAt j)) (hg (j,2)) (hg (j,3))

theorem seg_model_exists (xs : List (Seg P)) :
    ∃ ys : List (Seg (Fin (4 * xs.length))), SameSegOrderType xs ys := by
  have hr : SameSegOrderType xs xs := by
    refine ⟨rfl, ?_⟩
    intro i j a b c d ha hb hc hd k l
    rw [ha] at hc
    rw [hb] at hd
    simp only [Option.some.injEq] at hc hd
    subst c; subst d; rfl
  obtain ⟨m, bound, cs, hx, _⟩ := common_seg_model.mp hr
  let inc : OrderEmb (Fin m) (Fin (4 * xs.length)) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ => Iff.rfl⟩
  exact ⟨cs.map (Seg.mapEmb inc), common_seg_model.mpr ⟨m,bound,cs,hx,⟨inc,rfl⟩⟩⟩

theorem seg_model_reduction (shape : List (Dir × Span))
    (Φ : List (Seg P) → Prop) (φ : List (Seg (Fin (4 * shape.length))) → Prop)
    (hΦ : ∀ xs ys, segShape xs = shape → SameSegOrderType xs ys → (Φ xs ↔ φ ys))
    (hsmall : ∀ ys, segShape ys = shape → φ ys) :
    ∀ xs, segShape xs = shape → Φ xs := by
  intro xs hs
  subst shape
  have len : (segShape xs).length = xs.length := by simp [segShape]
  have rep : ∃ ys : List (Seg (Fin (4 * (segShape xs).length))),
      SameSegOrderType xs ys := by rw [len]; exact seg_model_exists xs
  obtain ⟨ys, hy⟩ := rep
  exact (hΦ xs ys rfl hy).mpr (hsmall ys hy.1.symm)

end Fm14Review

