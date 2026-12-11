import Descent
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Multi.Criterion
open SectorTree
variable {F I A : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
abbrev V (I F : Type) := I → F
/-- Finite positive sums; no implicit sum-to-one assumption. -/
def Closed (S : V I F → Prop) : Prop := ∀ {n} (w : Fin (n+1) → F), (∀ i, 0 < w i) →
  ∀ f : Fin (n+1) → V I F, (∀ i, S (f i)) → S (basket w f)
def Hit (D : V I F → Prop) (c : V I F → A) (k : A) : Prop :=
  ∀ {n} (w : Fin (n+1) → F), (∀ i, 0<w i) → ∀ f : Fin (n+1) → V I F,
    (∀ i, D (f i)) → c (basket w f)=k → ∃ i, c (f i)=k

omit [IsStrictOrderedRing F] in
theorem hitIff (D : V I F → Prop) (d : Closed D) (c : V I F → A) (k : A) :
    Hit D c k ↔ Closed (fun v => D v ∧ c v ≠ k) := by
  constructor
  · intro h n w hw f all
    refine ⟨d w hw f (fun i => (all i).1),?_⟩
    intro hp; obtain ⟨i,e⟩ := h w hw f (fun i => (all i).1) hp; exact (all i).2 e
  · intro h n w hw f all hp
    by_contra! hn
    exact (h w hw f (fun i => ⟨all i,hn i⟩)).2 hp

theorem lifted {N} (D : V I F → Prop) (d : Closed D) (v : N → V I F) (t : Tree N F) (h : t.All (D ∘ v)) :
    D (t.quote v) := by
  induction t with
  | leaf => exact h
  | node w hw kids ih => exact d w hw _ (fun i => ih i (h i))

def Down (D : V I F → Prop) (c : V I F → A) (k : A) : Prop :=
  ∀ (N : Type) (v : N → V I F) (t : Tree N F), t.All (D ∘ v) → c (t.quote v)=k →
    ∃ name, t.Route (fun u => c (u.quote v)=k) name

theorem downIffHit (D : V I F → Prop) (d : Closed D) (c : V I F → A) (k : A) :
    Down D c k ↔ Hit D c k := by
  constructor
  · intro h n w hw f hf hp
    let t : Tree (Fin (n+1)) F := .node w hw Tree.leaf
    obtain ⟨_,_,i,more⟩ := h _ f t hf hp
    exact ⟨i,more.1⟩
  · intro h N v t
    induction t with
    | leaf a => intro _ hp; exact ⟨a,hp,rfl⟩
    | node w hw kids ih =>
      intro ha hp
      obtain ⟨i,e⟩ := h w hw (fun j => (kids j).quote v) (fun j => lifted D d v _ (ha j)) hp
      obtain ⟨name,more⟩ := ih i (ha i) e
      exact ⟨name,hp,i,more⟩

theorem descentCriterion (D : V I F → Prop) (d : Closed D) (c : V I F → A) (k : A) :
    Down D c k ↔ Closed (fun v => D v ∧ c v ≠ k) := (downIffHit D d c k).trans (hitIff D d c k)

/-- Unanimity in the forward direction tests the fibre itself, rather than its complement. -/
def Unanimous (D : V I F → Prop) (c : V I F → A) (k : A) :=
  ∀ {n} (w : Fin (n+1) → F), (∀ i,0<w i) → ∀ f : Fin (n+1) → V I F,
    (∀ i, D (f i) ∧ c (f i)=k) → c (basket w f)=k
omit [IsStrictOrderedRing F] in
theorem unanimityIff (D : V I F → Prop) (d : Closed D) (c : V I F → A) (k : A) :
    Unanimous D c k ↔ Closed (fun v => D v ∧ c v=k) := by
  exact ⟨fun h _ w hw f hh => ⟨d w hw f (fun i => (hh i).1),h w hw f hh⟩,
    fun h _ w hw f hh => (h w hw f hh).2⟩

def UnitClosed (S : V I F → Prop) : Prop := ∀ {n} (w : Fin (n+1) → F), (∀ i,0<w i) →
  (∑ i,w i)=1 → ∀ f : Fin (n+1) → V I F, (∀ i,S (f i)) → S (basket w f)
def ScaleClosed (S : V I F → Prop) : Prop := ∀ (r : F), 0<r → ∀ v, S v → S (fun i => r*v i)

theorem normalize {n} (w : Fin (n+1) → F) (hw : ∀ i, 0<w i) (f : Fin (n+1) → V I F) :
    let m := ∑ i,w i
    0<m ∧ (∀ i,0<w i/m) ∧ (∑ i,w i/m)=1 ∧ basket w f = fun t => m*basket (fun i => w i/m) f t := by
  dsimp only
  have hm := Finset.sum_pos (fun i (_ : i ∈ Finset.univ) => hw i) Finset.univ_nonempty
  refine ⟨hm,fun i => div_pos (hw i) hm,?_,?_⟩
  · rw [← Finset.sum_div, div_self hm.ne']
  · funext t
    simp only [basket,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    field_simp [hm.ne']

theorem closedIffUnitScale (S : V I F → Prop) : Closed S ↔ UnitClosed S ∧ ScaleClosed S := by
  constructor
  · intro h
    refine ⟨fun w hw _ f hf => h w hw f hf,?_⟩
    intro r hr v hv
    have H := h (n:=0) (fun _ => r) (fun _ => hr) (fun _ => v) (fun _ => hv)
    have e : basket (n:=0) (fun _ => r) (fun _ => v) = (fun i => r*v i) := by funext i; simp [basket]
    rw [e] at H; exact H
  · rintro ⟨h,g⟩ n w hw f hf
    obtain ⟨pos,p,total,e⟩ := normalize w hw f
    rw [e]
    exact g _ pos _ (h _ p total _ hf)
end Multi.Criterion
