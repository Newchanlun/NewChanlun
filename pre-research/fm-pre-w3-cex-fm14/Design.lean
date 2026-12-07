module
public import Charts
public import Chan.Proofs.InterfaceLaws
@[expose] public section
namespace Fm14Review
open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Proofs.SymmetryBasics
universe u v
variable {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]

theorem bar_natural_invariant {xs : List (Bar P)} {ys : List (Bar Q)}
    (h : SameOrderType xs ys) (p q : Prop)
    (test : ∀ m, List (Bar (Fin m)) → Prop)
    (left : ∀ m cs, BarImage (m := m) cs xs → (p ↔ test m cs))
    (right : ∀ m cs, BarImage (m := m) cs ys → (q ↔ test m cs)) : p ↔ q := by
  obtain ⟨m, _, cs, hx, hy⟩ := common_bar_model h
  exact (left m cs hx).trans (right m cs hy).symm

theorem small_model_reduction {n : Nat}
    (Φ : List (Bar P) → Prop) (φ : List (Bar (Fin (2*n+1))) → Prop)
    (hΦ : ∀ xs ys, SameOrderType xs ys → (Φ xs ↔ φ ys))
    (hsmall : ∀ ys, ys.length = n → φ ys) :
    ∀ xs, xs.length = n → Φ xs := by
  intro xs hn
  subst n
  exact (hΦ _ _ (compress_sameOrderType xs)).mpr
    (hsmall _ (SmallModel.compress xs).length_eq)

def SegImage {m : Nat} (cs : List (Seg (Fin m))) (xs : List (Seg P)) : Prop :=
  ∃ f : OrderEmb (Fin m) P, cs.map (Seg.mapEmb f) = xs

def SameSegOrderType (xs : List (Seg P)) (ys : List (Seg Q)) : Prop :=
  ∃ m ≤ 4 * xs.length, ∃ cs : List (Seg (Fin m)), SegImage cs xs ∧ SegImage cs ys

def segShape (xs : List (Seg P)) := xs.map fun s => (s.dir, s.source)

private def field (s : Seg P) : Fin 4 → P
  | 0 => s.range.lo
  | 1 => s.range.hi
  | 2 => s.entry
  | 3 => s.exit

theorem seg_model_exists (xs : List (Seg P)) :
    ∃ ys : List (Seg (Fin (4 * xs.length + 1))), SameSegOrderType xs ys := by
  let t := fun (i : Fin xs.length × Fin 4) => field xs[i.1.val] i.2
  obtain ⟨m, hm, r, f, _, hf, _⟩ := charts t t (fun _ _ => Iff.rfl)
  have bound : m ≤ 4 * xs.length := by simpa [Nat.mul_comm] using hm
  let toBound : OrderEmb (Fin m) (Fin (4 * xs.length + 1)) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ => Iff.rfl⟩
  let cell (i : Fin xs.length) : Seg (Fin m) :=
    let s := xs[i.val]
    let H (a b : Fin 4) (h : field s a ≤ field s b) : r (i,a) ≤ r (i,b) :=
      (f.le_iff _ _).mp (by rw [hf,hf]; exact h)
    ⟨s.dir, ⟨r (i,0),r (i,1), H 0 1 s.range.ordered⟩, s.source,
      r (i,2),r (i,3), ⟨H 0 2 s.entryInside.1,H 2 1 s.entryInside.2⟩,
      ⟨H 0 3 s.exitInside.1,H 3 1 s.exitInside.2⟩⟩
  let cs := List.ofFn cell
  refine ⟨cs.map (Seg.mapEmb toBound), m, bound, cs, ⟨f, ?_⟩, ⟨toBound, rfl⟩⟩
  apply List.ext_getElem (by simp [cs])
  intro i hi hx
  let j : Fin xs.length := ⟨i,hx⟩
  simp only [cs, List.getElem_map, List.getElem_ofFn]
  have ext {a b : Seg P} (d : a.dir = b.dir) (l : a.range.lo = b.range.lo)
      (u : a.range.hi = b.range.hi) (s : a.source = b.source)
      (e : a.entry = b.entry) (x : a.exit = b.exit) : a = b := by
    cases a; cases b; congr 1
    case e_range => apply Chan.Proofs.InterfaceLaws.bar_ext <;> assumption
  exact ext rfl (hf (j,0)) (hf (j,1)) rfl (hf (j,2)) (hf (j,3))

theorem seg_model_reduction (shape : List (Dir × Span))
    (Φ : List (Seg P) → Prop) (φ : List (Seg (Fin (4 * shape.length + 1))) → Prop)
    (hΦ : ∀ xs ys, SameSegOrderType xs ys → (Φ xs ↔ φ ys))
    (hsmall : ∀ ys, segShape ys = shape → φ ys) :
    ∀ xs, segShape xs = shape → Φ xs := by
  intro xs hs
  subst shape
  have len : (segShape xs).length = xs.length := by simp [segShape]
  have rep : ∃ ys : List (Seg (Fin (4 * (segShape xs).length + 1))),
      SameSegOrderType xs ys := by rw [len]; exact seg_model_exists xs
  obtain ⟨ys, hy⟩ := rep
  apply (hΦ xs ys hy).mpr
  obtain ⟨_,_,cs,⟨f,hf⟩,⟨g,hg⟩⟩ := hy
  apply hsmall
  calc
    segShape ys = segShape (cs.map (Seg.mapEmb g)) := congrArg _ hg.symm
    _ = segShape (cs.map (Seg.mapEmb f)) := by
      simp [segShape, List.map_map, Function.comp_def, Seg.mapEmb]
    _ = segShape xs := congrArg _ hf

end Fm14Review

