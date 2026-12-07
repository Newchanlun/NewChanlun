module

public import Chan.Defs.Alt.Basic
public import Chan.Proofs.SymmetryBasics

@[expose] public section

namespace Chan.Proofs.SmallModelSegs

open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt

universe u v
variable {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]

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

/-! ## 段表的小模型 -/

/-- 两张段表端点序型相同，当且仅当它们是同一张 `Fin m` 小段表在两个严格保序嵌入下的像，
其中 `m` 不超过表长的四倍。 -/
theorem common_seg_model {xs : List (Seg P)} {ys : List (Seg Q)} :
    SameSegOrderType xs ys ↔
      ∃ m ≤ 4 * xs.length, ∃ cs : List (Seg (Fin m)),
        SegImage cs xs ∧ SegImage cs ys := by sorry

/-- 每张段表都有一张 `Fin (4 * xs.length)` 上端点序型相同的段表。 -/
theorem seg_model_exists (xs : List (Seg P)) :
    ∃ ys : List (Seg (Fin (4 * xs.length))), SameSegOrderType xs ys := by sorry

/-- 固定方向与来源骨架 `shape`。若对原域中每张骨架为 `shape` 的段表 `xs` 和小格上每张同端点序型的段表 `ys`，
都有 `Φ xs ↔ φ ys`，且 `φ` 对 `Fin (4 * shape.length)` 上每张骨架为 `shape` 的段表都成立，
则 `Φ` 对原域中每张骨架为 `shape` 的段表都成立。 -/
theorem seg_model_reduction (shape : List (Dir × Span))
    (Φ : List (Seg P) → Prop) (φ : List (Seg (Fin (4 * shape.length))) → Prop)
    (hΦ : ∀ xs ys, segShape xs = shape → SameSegOrderType xs ys → (Φ xs ↔ φ ys))
    (hsmall : ∀ ys, segShape ys = shape → φ ys) :
    ∀ xs, segShape xs = shape → Φ xs := by sorry

end Chan.Proofs.SmallModelSegs

#check @Chan.Proofs.SmallModelSegs.segShape
#check @Chan.Proofs.SmallModelSegs.segPrice
#check @Chan.Proofs.SmallModelSegs.SameSegOrderType
#check @Chan.Proofs.SmallModelSegs.SegImage
#check @Chan.Proofs.SmallModelSegs.common_seg_model
#check @Chan.Proofs.SmallModelSegs.seg_model_exists
#check @Chan.Proofs.SmallModelSegs.seg_model_reduction
