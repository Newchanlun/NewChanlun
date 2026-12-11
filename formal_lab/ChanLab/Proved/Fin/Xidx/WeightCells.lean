module

public import ChanLab.Proved.Fin.Xidx.TwoCenters
public import Chan.Proofs.SymmetryBasics
import ChanLab.Proved.Signal.OrderInvariance
import Chan.Proofs.InterfaceLaws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Basic

/-! # 甲例：固定两股原带，改变第一股权重

每个权重都重新解析原 K，从第 0 段取最大延伸中枢，保留开放尾段。
身份只记段号窗与各覆盖段的方向、原拍两端；020:58 分支另取原程序的读数。
-/

namespace ChanLab.Fin.Xidx.FixedWeights
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center Chan.Defs.Path
open Chan.Proofs.SymmetryBasics Chan.Proofs.InterfaceLaws ChanLab.Signal

@[expose] public section

def tape (w : ℚ) := mix w (1-w) (P .a) (Q .a)

structure CenterId where
  start : Nat
  stop : Nat
  spans : List (Dir × Nat × Nat)
  deriving DecidableEq

def centerId {α : Type} [LinearOrder α] (z : Center α) : CenterId :=
  ⟨z.start, z.stop, z.cover.map (fun s => (s.dir, s.source.first, s.source.last))⟩

def identities {α : Type} [LinearOrder α] (ss : List (Seg α)) : List CenterId :=
  (greedyCenters .maxExt ss 0 ss.length).map centerId

/-- 固定输入的正式读口；分支沿用 Xidx.branch，只有恰好两枢时才有值。 -/
def read (w : ℚ) : List CenterId × Option RelPos :=
  let ss := parse (tape w)
  (identities ss, branch ss ss.length)

abbrev Line := ℚ × ℚ
def valAt (p : Line) (w : ℚ) := p.1*w+p.2
def tapeOf (xs : List Line) (w : ℚ) := xs.map (valAt · w)
def stockLines : List Line := (P .a).zipWith (fun p q => (p-q,q)) (Q .a)

/-- 斜率相同，或两线交点不在开区间 (l,r) 内。端点另读。 -/
def clears (l r : ℚ) (x y : Line) : Prop :=
  x.1 = y.1 ∨ ¬ (l < (y.2-x.2)/(x.1-y.1) ∧ (y.2-x.2)/(x.1-y.1) < r)

end

public section

/-- 改价格尺度不改段号窗、覆盖段方向及各段来源。 -/
theorem identitiesMap {α β : Type} [LinearOrder α] [LinearOrder β]
    (f : OrderEmb α β) (ss : List (Seg α)) :
    identities (ss.map (Seg.mapEmb f)) = identities ss := by
  simp only [identities, List.length_map, greedyCenters_mapEmb, List.map_map]
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply, centerId, centerMapEmb_start, centerMapEmb_stop,
    centerMapEmb_cover, List.map_map]
  rfl

/-- 原始点 K 的全对弱序相同，则正式解析选出的所有中枢身份逐项相同。 -/
theorem identitiesOfOrder {xs ys : List ℚ} (h : SameOrderType (xs.map point) (ys.map point)) :
    identities (parse xs) = identities (parse ys) := by
  obtain ⟨_,cs,f,g,hx,hy⟩ := ChanLab.Base.segmentBase_sameOrderType ⟨.up⟩ oldPenRule 0 .main h
  have ex := congrArg AltSeq.items hx
  have ey := congrArg AltSeq.items hy
  change parse xs = cs.items.map (Seg.mapEmb f) at ex
  change parse ys = cs.items.map (Seg.mapEmb g) at ey
  rw [ex,ey,identitiesMap,identitiesMap]

theorem affineOrder {l r u v : ℚ} {x y : Line} (h : clears l r x y)
    (hu : l < u ∧ u < r) (hv : l < v ∧ v < r) :
    valAt x u ≤ valAt y u ↔ valAt x v ≤ valAt y v := by
  rcases x with ⟨a,b⟩; rcases y with ⟨c,d⟩
  change a = c ∨ ¬ (l < (d-b)/(a-c) ∧ (d-b)/(a-c) < r) at h
  change a*u+b ≤ c*u+d ↔ a*v+b ≤ c*v+d
  rcases h with h | hn
  · subst c; constructor <;> intro e <;> linarith
  by_cases e : a=c
  · subst c; constructor <;> intro e <;> linarith
  let t := (d-b)/(a-c)
  have outside : t ≤ l ∨ r ≤ t := by
    by_cases h1 : t ≤ l
    · exact Or.inl h1
    · exact Or.inr (le_of_not_gt fun h2 => hn ⟨lt_of_not_ge h1,h2⟩)
  have algebra (w : ℚ) : a*w+b ≤ c*w+d ↔ w*(a-c) ≤ d-b := by constructor <;> intro h <;> linarith
  rw [algebra,algebra]
  rcases lt_or_gt_of_ne e with h | h
  · have hneg : a-c < 0 := sub_neg.mpr h
    rw [← div_le_iff_of_neg hneg, ← div_le_iff_of_neg hneg]
    change t ≤ u ↔ t ≤ v
    rcases outside with h1 | h1 <;> constructor <;> intro h2 <;> linarith [hu.1,hu.2,hv.1,hv.2]
  · have hpos : 0 < a-c := sub_pos.mpr h
    rw [← le_div_iff₀ hpos, ← le_div_iff₀ hpos]
    change u ≤ t ↔ v ≤ t
    rcases outside with h1 | h1 <;> constructor <;> intro h2 <;> linarith [hu.1,hu.2,hv.1,hv.2]

/-- 一张仿射报价表在无交点开区间内保持点 K 的全对弱序。 -/
theorem sameOrderOnCell {xs : List Line} {l r u v : ℚ}
    (hc : ∀ x ∈ xs, ∀ y ∈ xs, clears l r x y)
    (hu : l < u ∧ u < r) (hv : l < v ∧ v < r) :
    SameOrderType ((tapeOf xs u).map point) ((tapeOf xs v).map point) := by
  constructor
  · simp [tapeOf]
  intro i j s t a b hi hj ha hb
  simp only [tapeOf, List.getElem?_map] at hi hj ha hb
  cases ix : xs[i]? with
  | none => simp [ix] at hi
  | some x =>
    cases jy : xs[j]? with
    | none => simp [jy] at hj
    | some y =>
      simp only [ix,jy,Option.map_some,Option.some.injEq] at hi hj ha hb
      subst s; subst t; subst a; subst b
      have e := affineOrder (hc x (List.mem_of_getElem? ix) y (List.mem_of_getElem? jy)) hu hv
      exact ⟨e,e,e,e⟩

theorem inputsAgree (w : ℚ) : tapeOf stockLines w = tape w := by
  simp only [tapeOf,stockLines,tape,ChanLab.Fin.Xidx.mix,List.map_zipWith]
  congr 1
  funext p q
  change (p-q)*w+q = w*p+(1-w)*q
  ring

/-- 甲例固定行情：两权重均在同一无根开区间时，两份实选中枢身份相同。 -/
theorem identitiesOnCell {l r u v : ℚ}
    (hc : ∀ x ∈ stockLines, ∀ y ∈ stockLines, clears l r x y)
    (hu : l < u ∧ u < r) (hv : l < v ∧ v < r) :
    identities (parse (tape u)) = identities (parse (tape v)) := by
  apply identitiesOfOrder
  simpa only [inputsAgree] using sameOrderOnCell hc hu hv

end
end ChanLab.Fin.Xidx.FixedWeights
