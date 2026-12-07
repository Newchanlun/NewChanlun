module

public import Chan.Defs.Alt.Basic
public import Chan.Proofs.SymmetryBasics
public import Chan.Proofs.InterfaceLaws
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod

/-!
# 段表的小模型

本模块定义段表骨架 `segShape`、段价格读取 `segPrice`、段表端点序型关系 `SameSegOrderType`
与小段表像谓词 `SegImage`。模块内给出共同小段表刻画 `common_seg_model`、
`Fin (4 * xs.length)` 代表存在性 `seg_model_exists` 与固定骨架归约 `seg_model_reduction`
三条定理的证明。
-/

namespace Chan.Proofs.SmallModelSegs

open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt

universe u v
variable {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]

@[expose] public section

/-! ## 辅助定义 -/

/-- 段表的方向与来源骨架：逐段取（方向，来源跨度）。 -/
def segShape (xs : List (Seg P)) := xs.map fun s => (s.dir, s.source)

/-- 一段的四个价格，依次是值域低点、值域高点、入口价、出口价。 -/
def segPrice (s : Seg P) : Fin 4 → P
  | 0 => s.range.lo
  | 1 => s.range.hi
  | 2 => s.entry
  | 3 => s.exit

/-- 两张段表端点序型相同：方向与来源骨架相同，且任取两个下标与两个价格位置，比较的结果相同。 -/
def SameSegOrderType (xs : List (Seg P)) (ys : List (Seg Q)) : Prop :=
  segShape xs = segShape ys ∧
  ∀ (i j : Nat) (a b : Seg P) (c d : Seg Q),
    xs[i]? = some a → xs[j]? = some b →
    ys[i]? = some c → ys[j]? = some d → ∀ k l : Fin 4,
    (segPrice a k ≤ segPrice b l ↔ segPrice c k ≤ segPrice d l)

/-- 小段表经一个严格保序嵌入逐项取像得到原段表。 -/
def SegImage {m : Nat} (cs : List (Seg (Fin m))) (xs : List (Seg P)) : Prop :=
  ∃ f : OrderEmb (Fin m) P, cs.map (Seg.mapEmb f) = xs

end

public section

private theorem charts {I : Type} [Fintype I] (x : I → P) (y : I → Q)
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

private theorem price_map (f : OrderEmb P Q) (s : Seg P) (k : Fin 4) :
    segPrice (s.mapEmb f) k = f.apply (segPrice s k) := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

private theorem eqSeg {a b : Seg P} (d : a.dir = b.dir) (l : a.range.lo = b.range.lo)
    (u : a.range.hi = b.range.hi) (s : a.source = b.source)
    (e : a.entry = b.entry) (x : a.exit = b.exit) : a = b := by
  cases a
  cases b
  congr 1
  case e_range => apply Chan.Proofs.InterfaceLaws.bar_ext <;> assumption

/-! ## 段表的小模型 -/

/-- 两张段表端点序型相同，当且仅当它们是同一张 `Fin m` 小段表在两个严格保序嵌入下的像，
其中 `m` 不超过表长的四倍。 -/
theorem common_seg_model {xs : List (Seg P)} {ys : List (Seg Q)} :
    SameSegOrderType xs ys ↔
      ∃ m ≤ 4 * xs.length, ∃ cs : List (Seg (Fin m)),
        SegImage cs xs ∧ SegImage cs ys := by
  constructor
  swap
  · rintro ⟨_, _, cs, ⟨f, rfl⟩, ⟨g, rfl⟩⟩
    refine ⟨by simp [segShape, List.map_map, Function.comp_def, Seg.mapEmb], ?_⟩
    intro i j a b c d ha hb hc hd k l
    simp only [List.getElem?_map] at ha hb hc hd
    cases h1 : cs[i]? <;> simp [h1] at ha hc
    cases h2 : cs[j]? <;> simp [h2] at hb hd
    subst a
    subst b
    subst c
    subst d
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
  have shapeAt (i : Fin xs.length) : ((X i).dir, (X i).source) = ((Y i).dir, (Y i).source) := by
    have hiy : i.val < ys.length := len ▸ i.isLt
    have hs := congrArg (fun z : List (Dir × Span) => z[i.val]?) h.1
    simpa only [segShape, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem hiy, Option.map_some, Option.some.injEq] using hs
  obtain ⟨m, hm, r, f, g, hf, hg⟩ := charts t t' ord
  have bound : m ≤ 4 * xs.length := by simpa [Nat.mul_comm] using hm
  let cell (i : Fin xs.length) : Seg (Fin m) :=
    let s := xs[i.val]
    let H (a b : Fin 4) (h : segPrice s a ≤ segPrice s b) : r (i, a) ≤ r (i, b) :=
      (f.le_iff _ _).mp (by rw [hf, hf]; exact h)
    ⟨s.dir, ⟨r (i, 0), r (i, 1), H 0 1 s.range.ordered⟩, s.source,
      r (i, 2), r (i, 3), ⟨H 0 2 s.entryInside.1, H 2 1 s.entryInside.2⟩,
      ⟨H 0 3 s.exitInside.1, H 3 1 s.exitInside.2⟩⟩
  let cs := List.ofFn cell
  refine ⟨m, bound, cs, ⟨f, ?_⟩, ⟨g, ?_⟩⟩
  · apply List.ext_getElem (by simp [cs])
    intro i _ hx
    let j : Fin xs.length := ⟨i, hx⟩
    simp only [cs, List.getElem_map, List.getElem_ofFn]
    exact eqSeg rfl (hf (j, 0)) (hf (j, 1)) rfl (hf (j, 2)) (hf (j, 3))
  · apply List.ext_getElem (by simpa [cs] using len)
    intro i _ hy
    let j : Fin xs.length := ⟨i, len.symm ▸ hy⟩
    simp only [cs, List.getElem_map, List.getElem_ofFn]
    exact eqSeg (congrArg Prod.fst (shapeAt j)) (hg (j, 0)) (hg (j, 1))
      (congrArg Prod.snd (shapeAt j)) (hg (j, 2)) (hg (j, 3))

/-- 每张段表都有一张 `Fin (4 * xs.length)` 上端点序型相同的段表。 -/
theorem seg_model_exists (xs : List (Seg P)) :
    ∃ ys : List (Seg (Fin (4 * xs.length))), SameSegOrderType xs ys := by
  have hr : SameSegOrderType xs xs := by
    refine ⟨rfl, ?_⟩
    intro i j a b c d ha hb hc hd k l
    rw [ha] at hc
    rw [hb] at hd
    simp only [Option.some.injEq] at hc hd
    subst c
    subst d
    rfl
  obtain ⟨m, bound, cs, hx, _⟩ := common_seg_model.mp hr
  let inc : OrderEmb (Fin m) (Fin (4 * xs.length)) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun _ _ => Iff.rfl⟩
  exact ⟨cs.map (Seg.mapEmb inc), common_seg_model.mpr ⟨m, bound, cs, hx, ⟨inc, rfl⟩⟩⟩

/-- 固定方向与来源骨架 `shape`。若对原域中每张骨架为 `shape` 的段表 `xs` 和小格上每张同端点序型的段表 `ys`，
都有 `Φ xs ↔ φ ys`，且 `φ` 对 `Fin (4 * shape.length)` 上每张骨架为 `shape` 的段表都成立，
则 `Φ` 对原域中每张骨架为 `shape` 的段表都成立。 -/
theorem seg_model_reduction (shape : List (Dir × Span))
    (Φ : List (Seg P) → Prop) (φ : List (Seg (Fin (4 * shape.length))) → Prop)
    (hΦ : ∀ xs ys, segShape xs = shape → SameSegOrderType xs ys → (Φ xs ↔ φ ys))
    (hsmall : ∀ ys, segShape ys = shape → φ ys) :
    ∀ xs, segShape xs = shape → Φ xs := by
  intro xs hs
  subst shape
  have len : (segShape xs).length = xs.length := by simp [segShape]
  have rep : ∃ ys : List (Seg (Fin (4 * (segShape xs).length))),
      SameSegOrderType xs ys := by
    rw [len]
    exact seg_model_exists xs
  obtain ⟨ys, hy⟩ := rep
  exact (hΦ xs ys rfl hy).mpr (hsmall ys hy.1.symm)

end

end Chan.Proofs.SmallModelSegs
