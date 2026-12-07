module
public import Fm14Stmts
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod
@[expose] public section
namespace Fm14Review
open Chan.Defs.Path Chan.Defs.Order Chan.Proofs.SymmetryBasics
universe u v
variable {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]

theorem charts {I : Type} [Fintype I] (x : I → P) (y : I → Q)
    (h : ∀ i j, x i ≤ x j ↔ y i ≤ y j) :
    ∃ m ≤ Fintype.card I, ∃ (r : I → Fin m) (f : OrderEmb (Fin m) P)
      (g : OrderEmb (Fin m) Q), (∀ i, f.apply (r i) = x i) ∧
      (∀ i, g.apply (r i) = y i) := by
  classical
  let s := Finset.univ.image x
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  have origin (a : s) : ∃ i, x i = a.val := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp a.property
    exact ⟨i, hi⟩
  let pick (a : s) := (origin a).choose
  have atPick (a : s) : x (pick a) = a.val := (origin a).choose_spec
  let src (i : I) : s := ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let r (i : I) := e.symm (src i)
  let f : OrderEmb (Fin s.card) P := ⟨fun j => (e j).val, fun _ _ => e.le_iff_le⟩
  let g : OrderEmb (Fin s.card) Q := ⟨fun j => y (pick (e j)), fun a b => by
    rw [← h, atPick, atPick]
    exact e.le_iff_le⟩
  refine ⟨s.card, (Finset.card_image_le.trans (le_of_eq (Finset.card_univ))), r, f, g, ?_, ?_⟩
  · intro i
    simp [f, r, src]
  · intro i
    change y (pick (e (e.symm (src i)))) = y i
    rw [e.apply_symm_apply]
    exact le_antisymm ((h _ _).mp (le_of_eq (atPick (src i))))
      ((h _ _).mp (le_of_eq (atPick (src i)).symm))

private theorem eqBar {a b : Bar P} (l : a.lo = b.lo) (r : a.hi = b.hi) :
    a = b := by cases a; cases b; congr

def BarImage {m : Nat} (cs : List (Bar (Fin m))) (xs : List (Bar P)) : Prop :=
  ∃ f : OrderEmb (Fin m) P, cs.map (mapBarEmb f) = xs

theorem common_bar_model {xs : List (Bar P)} {ys : List (Bar Q)} :
    SameOrderType xs ys ↔
      ∃ m ≤ 2 * xs.length, ∃ cs : List (Bar (Fin m)), BarImage cs xs ∧ BarImage cs ys := by
  constructor
  swap
  · rintro ⟨_, _, cs, ⟨f,rfl⟩, ⟨g,rfl⟩⟩
    refine ⟨by simp, ?_⟩
    intro i j a b c d ha hb hc hd
    simp only [List.getElem?_map] at ha hb hc hd
    cases h1 : cs[i]? <;> simp [h1] at ha hc
    cases h2 : cs[j]? <;> simp [h2] at hb hd
    subst a; subst b; subst c; subst d
    simp [mapBarEmb, f.le_iff, g.le_iff]
  intro h
  let I := Fin xs.length × Bool
  let X (i : Fin xs.length) := xs[i.val]
  let Y (i : Fin xs.length) := ys[i.val]'(h.1 ▸ i.isLt)
  let x (t : I) := if t.2 then (X t.1).hi else (X t.1).lo
  let y (t : I) := if t.2 then (Y t.1).hi else (Y t.1).lo
  have ord (a b : I) : x a ≤ x b ↔ y a ≤ y b := by
    obtain ⟨i,bi⟩ := a
    obtain ⟨j,bj⟩ := b
    have c := h.2 i.val j.val (X i) (X j) (Y i) (Y j)
      (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
      (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
    cases bi <;> cases bj
    · exact c.1
    · exact c.2.1
    · exact c.2.2.1
    · exact c.2.2.2
  obtain ⟨m,hm,r,f,g,hf,hg⟩ := charts x y ord
  let cell (i : Fin xs.length) : Bar (Fin m) := ⟨r (i,false),r (i,true), by
    apply (f.le_iff _ _).mp
    rw [hf,hf]
    exact (X i).ordered⟩
  refine ⟨m, ?_, List.ofFn cell, ⟨f, ?_⟩, ⟨g, ?_⟩⟩
  · simpa [I, Nat.mul_comm] using hm
  · apply List.ext_getElem
    · simp
    · intro i hi hx
      simp only [List.getElem_map, List.getElem_ofFn]
      exact eqBar (hf (⟨i,hx⟩,false)) (hf (⟨i,hx⟩,true))
  · apply List.ext_getElem
    · simpa using h.1
    · intro i hi hy
      simp only [List.getElem_map, List.getElem_ofFn]
      exact eqBar (hg (⟨i,h.1.symm ▸ hy⟩,false)) (hg (⟨i,h.1.symm ▸ hy⟩,true))
end Fm14Review

