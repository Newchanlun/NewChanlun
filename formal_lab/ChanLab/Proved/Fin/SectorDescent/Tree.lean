module

public import ChanLab.Proved.Fin.SectorDescent.Gate

/-! 非空有限分叉；股票由名字取行情，节点行情只由固定正权算得。Route 逐层核对，不能只看端点。 -/

@[expose] public section

namespace ChanLab.Fin.SectorDescent
open ChanLab.Base.SegmentCut

inductive Tree (N : Type) (F : Type := ℚ) [Field F] [LinearOrder F] [IsStrictOrderedRing F] where
  | leaf (name : N)
  | node {n : Nat} (w : Fin (n+1) → F) (positive : ∀ i, 0 < w i) (kids : Fin (n+1) → Tree N F)

namespace Tree
variable {N I F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
def quote (v : N → Tape I F) : Tree N F → Tape I F
  | .leaf a => v a
  | .node w _ kids => basket w (fun i => quote v (kids i))

def All (P : N → Prop) : Tree N F → Prop
  | .leaf a => P a
  | .node _ _ kids => ∀ i, All P (kids i)

def Route (good : Tree N F → Prop) (a : N) : Tree N F → Prop
  | .leaf b => good (.leaf b) ∧ b=a
  | .node w h kids => good (.node w h kids) ∧ ∃ i, Route good a (kids i)

def EveryNode (P : Tree N F → Prop) : Tree N F → Prop
  | t@(.leaf _) => P t
  | t@(.node _ _ kids) => P t ∧ ∀ i, EveryNode P (kids i)

variable {m : Nat} (s : PassSpec m) (v : N → Tape (Fin m) F)
theorem lifted (t : Tree N F) (ha : t.All (fun name => s.Accept (v name))) : s.Accept (t.quote v) := by
  induction t with
  | leaf => exact ha
  | node w pos kids ih => exact s.closed pos _ (fun i => ih i (ha i))

theorem positiveQuotes (t : Tree N F) (ha : t.All (fun name => ∀ i, 0 < v name i)) :
    ∀ i, 0 < t.quote v i := by
  induction t with
  | leaf => exact ha
  | node w pos kids ih =>
    exact fun k => Finset.sum_pos (fun i _ => mul_pos (pos i) (ih i (ha i) k)) Finset.univ_nonempty

theorem matchingChild {n : Nat} {w : Fin (n+1) → F} (hw : ∀ i,0<w i) (f : Fin (n+1) → Tape (Fin m) F) :
    ∃ i, (0 ≤ s.delta (f i) ↔ 0 ≤ s.delta (basket w f)) := by
  by_cases hp : 0 ≤ s.delta (basket w f)
  · by_contra none
    have h : ∀ i, f i s.x < f i s.y := fun i => by
      by_contra! ge
      exact none ⟨i,iff_of_true (sub_nonneg.mpr ge) hp⟩
    exact (not_lt_of_ge (sub_nonneg.mp hp)) (keepLT hw f h)
  · by_contra none
    have h : ∀ i, f i s.y ≤ f i s.x := fun i => by
      by_contra! lt
      exact none ⟨i,iff_of_false (not_le_of_gt (sub_neg.mpr lt)) hp⟩
    exact hp (sub_nonneg.mpr (keepLE hw f h))

theorem namedBudget {n : Nat} (w : Fin (n+1) → F) (hw : ∀ i,0<w i) (f : Fin (n+1) → Tape (Fin m) F) (k : Fin (n+1)) :
    let rest := ∑ i ∈ Finset.univ.erase k, w i * s.delta (f i)
    (0 ≤ s.delta (f k) ↔ rest ≤ s.delta (basket w f)) ∧
    (s.delta (f k) < 0 ↔ s.delta (basket w f) < rest) := by
  dsimp only
  rw [s.deltaBasket, ← Finset.sum_erase_add Finset.univ (fun i => w i * s.delta (f i)) (Finset.mem_univ k)]
  generalize (∑ i ∈ Finset.univ.erase k, w i * s.delta (f i)) = R
  have pos : 0 ≤ s.delta (f k) ↔ R ≤ R + w k * s.delta (f k) := by
    rw [le_add_iff_nonneg_right,mul_nonneg_iff_of_pos_left (hw k)]
  exact ⟨pos, by simpa only [not_le] using pos.not⟩

theorem nativeEqIff (ne : s.lo ≠ s.hi) {u z : Tape (Fin m) F} (hu : s.Accept u) (hz : s.Accept z) :
    s.nativeSig u = s.nativeSig z ↔ (0 ≤ s.delta u ↔ 0 ≤ s.delta z) := by
  rw [s.authentic hu,s.authentic hz]
  by_cases a : 0 ≤ s.delta u <;> by_cases b : 0 ≤ s.delta z <;> simp [PassSpec.pick,a,b,ne,Ne.symm ne]

theorem namedRouteIff (ne : s.lo ≠ s.hi) {ref : Tape (Fin m) F} (hr : s.Accept ref) (name : N)
    (t : Tree N F) (ha : t.All (fun a => s.Accept (v a))) :
    t.Route (fun u => s.nativeSig (quote v u) = s.nativeSig ref) name ↔
    t.Route (fun u => (0 ≤ s.delta (quote v u) ↔ 0 ≤ s.delta ref)) name := by
  have root := nativeEqIff s ne (lifted s v t ha) hr
  induction t with
  | leaf a => exact and_congr_left (fun _ => root)
  | node w hw kids ih =>
    change (_ ∧ ∃ i, _) ↔ (_ ∧ ∃ i, _)
    exact and_congr root (exists_congr (fun i => ih i (ha i) (nativeEqIff s ne (lifted s v _ (ha i)) hr)))

def Side (closed : Bool) (d : F) := if closed then 0 ≤ d else d < 0
theorem commonSide (closed : Bool) (t : Tree N F) (ha : t.All (fun a => Side closed (s.delta (v a)))) :
    Side closed (s.delta (t.quote v)) := by
  induction t with
  | leaf => exact ha
  | node w hw kids ih =>
    cases closed
    · apply sub_neg.mpr
      exact keepLT hw _ (fun i => sub_neg.mp (ih i (ha i)))
    · apply sub_nonneg.mpr
      exact keepLE hw _ (fun i => sub_nonneg.mp (ih i (ha i)))

theorem allNative (closed : Bool) (t : Tree N F)
    (ha : t.All (fun a => s.Accept (v a))) (hs : t.All (fun a => Side closed (s.delta (v a)))) :
    t.EveryNode (fun u => s.nativeSig (quote v u) = if closed then s.hi else s.lo) := by
  have root : s.nativeSig (quote v t) = if closed then s.hi else s.lo := by
    rw [s.authentic (lifted s v t ha)]
    have h := commonSide s v closed t hs
    cases closed with
    | false => exact ite_eq_right (not_le_of_gt h)
    | true => exact ite_eq_left h
  cases t with
  | leaf => exact root
  | node w hw kids => exact ⟨root, fun i => allNative closed (kids i) (ha i) (hs i)⟩
end Tree
end ChanLab.Fin.SectorDescent
