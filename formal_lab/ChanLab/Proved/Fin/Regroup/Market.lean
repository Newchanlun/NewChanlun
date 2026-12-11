module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! 同一批正数量与两拍正价。组倍率以期初金额加权，父子比价比较两拍的相对报价。 -/

@[expose] public section

namespace ChanLab.Fin.Regroup
variable {I K : Type} [DecidableEq I] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
structure Market (I K : Type) [Zero K] [LT K] where
  units : I → K
  start : I → K
  finish : I → K
  hu : ∀ i, 0 < units i
  hs : ∀ i, 0 < start i
  hf : ∀ i, 0 < finish i
namespace Market
variable (m : Market I K)
def gross (i : I) := m.finish i / m.start i
def weight (i : I) := m.units i * m.start i
def mass (s : Finset I) := ∑ i ∈ s, m.weight i
def value (s : Finset I) := ∑ i ∈ s, m.units i * m.finish i
def rate (s : Finset I) := m.value s / m.mass s
/-- 已知期初持仓金额而非数量时，按原始初价还原固定数量。 -/
def ofAmounts (amount start finish : I → K) (ha : ∀ i, 0 < amount i)
    (hs : ∀ i, 0 < start i) (hf : ∀ i, 0 < finish i) : Market I K :=
  ⟨fun i => amount i / start i,start,finish,fun i => div_pos (ha i) (hs i),hs,hf⟩

omit [DecidableEq I] in
theorem ofAmounts_weight (amount start finish : I → K) (ha : ∀ i, 0 < amount i)
    (hs : ∀ i, 0 < start i) (hf : ∀ i, 0 < finish i) (i : I) :
    (ofAmounts amount start finish ha hs hf).weight i = amount i :=
  div_mul_cancel₀ _ (hs i).ne'

omit [DecidableEq I] in
theorem pos (i : I) : 0<m.weight i := mul_pos (m.hu i) (m.hs i)
omit [DecidableEq I] in
theorem massPos {s : Finset I} (hs : s.Nonempty) : 0<m.mass s :=
  Finset.sum_pos (fun i _ => m.pos i) hs
omit [DecidableEq I] in
theorem ratePos {s : Finset I} (hs : s.Nonempty) : 0<m.rate s :=
  div_pos (Finset.sum_pos (fun i _ => mul_pos (m.hu i) (m.hf i)) hs) (m.massPos hs)
omit [DecidableEq I] [IsStrictOrderedRing K] in
theorem leaf (i : I) : m.rate {i}=m.gross i := by
  simp only [rate,value,mass,Finset.sum_singleton,weight,gross]
  field_simp [ne_of_gt (m.hu i),ne_of_gt (m.hs i)]
omit [DecidableEq I] in
theorem divisor {s : Finset I} (hs : s.Nonempty) {d : K} (hd : 0<d) :
    (m.value s/d)/(m.mass s/d)=m.rate s := by
  unfold rate; field_simp [ne_of_gt (m.massPos hs),hd.ne']
theorem quoteEdge {a₀ a₁ b₀ b₁ : K} (ha₀ : 0<a₀) (ha₁ : 0<a₁) (hb₀ : 0<b₀) :
    (b₀/a₀ < b₁/a₁ ↔ a₁/a₀ < b₁/b₀) ∧ (b₀/a₀ ≤ b₁/a₁ ↔ a₁/a₀ ≤ b₁/b₀) := by
  constructor
  · rw [div_lt_div_iff₀ ha₀ ha₁,div_lt_div_iff₀ ha₀ hb₀,mul_comm b₀ a₁]
  · rw [div_le_div_iff₀ ha₀ ha₁,div_le_div_iff₀ ha₀ hb₀,mul_comm b₀ a₁]
def excess (s : Finset I) (r : K) := ∑ i ∈ s, m.weight i * (m.gross i-r)
omit [DecidableEq I] [IsStrictOrderedRing K] in
theorem exValue (s : Finset I) (r : K) : m.excess s r = m.value s - m.mass s*r := by
  unfold excess value mass
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  simp only [mul_sub,weight,gross]; field_simp [(m.hs i).ne']
omit [DecidableEq I] in
theorem exRate {s : Finset I} (hs : s.Nonempty) (r : K) :
    m.excess s r = m.mass s * (m.rate s-r) := by
  rw [m.exValue]; unfold rate; field_simp [(m.massPos hs).ne']
omit [DecidableEq I] in
theorem exSelf {s : Finset I} (hs : s.Nonempty) : m.excess s (m.rate s)=0 := by rw [m.exRate hs]; simp
omit [IsStrictOrderedRing K] in
theorem exSplit {a b : Finset I} (sub : a ⊆ b) (r : K) :
    m.excess (b \ a) r + m.excess a r = m.excess b r := Finset.sum_sdiff sub
end Market
inductive Mode where | strict | weak deriving DecidableEq, Repr
def cmp {α : Type} [LT α] [LE α] (mode : Mode) (a b : α) : Prop :=
  match mode with | .strict => a<b | .weak => a≤b
omit [Field K] [IsStrictOrderedRing K] in
theorem trans (mode : Mode) {a b c : K} (h : cmp mode a b) (k : cmp mode b c) : cmp mode a c := by
  cases mode
  exacts [lt_trans h k, le_trans h k]
namespace Market
variable (m : Market I K)
omit [DecidableEq I] in
theorem exSigns (mode : Mode) {s : Finset I} (hs : s.Nonempty) (r : K) :
    (cmp mode (m.rate s) r ↔ cmp mode (m.excess s r) 0) ∧
    (cmp mode r (m.rate s) ↔ cmp mode 0 (m.excess s r)) := by
  rw [m.exRate hs]
  have hp := m.massPos hs
  have a := (mul_lt_mul_iff_right₀ (b:=m.rate s-r) (c:=0) hp)
  have b := (mul_le_mul_iff_right₀ (b:=m.rate s-r) (c:=0) hp)
  simp only [mul_zero,sub_neg,sub_nonpos] at a b
  cases mode <;> simp [cmp,hp,a,b]
theorem edges (mode : Mode) {p c : Finset I} (hc : c.Nonempty) (sub : c ⊂ p) :
    cmp mode (m.rate p) (m.rate c) ↔ cmp mode (m.rate (p \ c)) (m.rate p) := by
  have hd : (p \ c).Nonempty := Finset.sdiff_nonempty.mpr sub.not_ge
  have e := m.exSplit sub.le (m.rate p)
  rw [m.exSelf (hc.mono sub.le)] at e
  rw [(m.exSigns mode hc _).2,(m.exSigns mode hd _).1]
  cases mode <;> change (_ ↔ _) <;> simp only [cmp] <;> constructor <;> intro <;> linarith
omit [DecidableEq I] in
theorem below (mode : Mode) {s : Finset I} (hs : s.Nonempty) (r : K)
    (h : ∀ j ∈ s, cmp mode (m.gross j) r) : cmp mode (m.rate s) r := by
  apply (m.exSigns mode hs r).1.mpr
  cases mode with
  | strict => exact Finset.sum_neg (fun i hi => mul_neg_of_pos_of_neg (m.pos i) (sub_neg.mpr (h i hi))) hs
  | weak => exact Finset.sum_nonpos (fun i hi => mul_nonpos_of_nonneg_of_nonpos (m.pos i).le (sub_nonpos.mpr (h i hi)))
end Market
end ChanLab.Fin.Regroup
