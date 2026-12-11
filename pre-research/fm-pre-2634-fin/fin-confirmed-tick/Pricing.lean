module
public import Market
import Mathlib.Tactic
namespace NewClockTree
@[expose] public section

theorem other_current (i : Pre) (w : Leaf) : node i.castSucc (other i w) = node i.castSucc w := by
  revert i w; decide +kernel

def book (D : ℚ) (c s a b : ℚ) (t : Time) (w : Leaf) :=
  c+s*stock D t w+a*call D 17 t w+b*call D 18 t w

theorem fairBook (D c s a b : ℚ) : Fair (book D c s a b) := by
  intro i w
  unfold book call
  rw [fairStock D i w,fairPrice (claim D 17) i w,fairPrice (claim D 18) i w] ; ring

/-- 节点上用同一持仓覆盖所有后继。期满的索偿随后按现金记。 -/
def Financed (D : ℚ) (W : Time → Leaf → ℚ) := ∀ i : Pre, ∀ w : Leaf,
  ∃ c s a b : ℚ, W i.castSucc w=book D c s a b i.castSucc w ∧
    ∀ v : Leaf, node i.castSucc v=node i.castSucc w → W i.succ v=book D c s a b i.succ v

theorem financedFair {D W} (h : Financed D W) : Fair W := by
  intro i w
  obtain ⟨c,s,a,b,now,nxt⟩ := h i w
  rw [now,nxt w rfl,nxt _ (other_current i w)]; exact fairBook D c s a b i w

theorem noArbitrage {D W} (h : Financed D W) (init : ∀ w, W 0 w=0)
    (noLoss : ∀ w, 0 ≤ W 18 w) : ∀ w, W 18 w=0 := by
  have fair := financedFair h
  have allNN (t : Time) : ∀ w, 0 ≤ W t w := by
    induction t using Fin.reverseInduction with
    | last => exact noLoss
    | cast i ih => intro w; rw [fair i w]; exact div_nonneg (add_nonneg (ih _) (ih _)) (by decide)
  have stays (t : Time) (w : Leaf) : W t w = 0 := by
    induction t using Fin.induction with
    | zero => exact init w
    | succ i ih =>
      have e:=fair i w; have lhs:=allNN i.succ w; have rhs:=allNN i.succ (other i w)
      linarith
  exact stays 18

def raw (D : ℚ) (m : Time) (w : Leaf) : List ℚ := List.ofFn (fun t : Time => call D m t w)
def quote (x : ℚ) : ℚ := (⌊100*x+1/2⌋ : ℤ)
def tape (D : ℚ) (m : Time) (w : Leaf) := (raw D m w).map quote

theorem undNonnegative : ∀ (t : Time) (w : Leaf), 0 ≤ stock width t w := by decide +kernel

theorem settled : ∀ (m : Fin 2) (t : Time) (w : Leaf), 17+m.val ≤ t.val →
    call width ⟨17+m.val,by omega⟩ t w = claim width ⟨17+m.val,by omega⟩ w := by
  decide +kernel

/-- 同一时刻沿一条真实原始股价历史分组，与节点编号等价。 -/
theorem observableOf (D : ℚ) (entryDiff : ∀ i : Pre, frozen D i.val ≠ live D (i.val+1))
    (t : Time) (v w : Leaf) :
    history D t v = history D t w ↔ node t v=node t w := by
  let T (j : Fin (t.val+1)) : Time := ⟨j.val,by have := t.isLt; omega⟩
  constructor
  · intro eq
    have atTime (j : Fin (t.val+1)) : stock D (T j) v = stock D (T j) w := by
      exact congrFun (List.ofFn_inj.mp eq) j
    by_contra ne
    by_cases lt : v.val < w.val
    · have a : v.val < t.val := by unfold node at ne; omega
      have q := atTime ⟨v.val+1,by omega⟩
      have d := entryDiff ⟨v.val,by omega⟩
      simp [T,stock,show ¬ w.val ≤ v.val by omega,d] at q
    · have a : w.val < t.val := by unfold node at ne; omega
      have b : w.val < v.val := by unfold node at ne; omega
      have q := atTime ⟨w.val+1,by omega⟩
      have d := entryDiff ⟨w.val,by omega⟩
      simp [T,stock,show ¬ v.val ≤ w.val by omega] at q
      exact d q.symm
  · intro eq; unfold history; congr 1; funext j
    change min t.val v.val=min t.val w.val at eq
    by_cases e : v=w
    · subst w; rfl
    · have ne : v.val ≠ w.val := fun z => e (Fin.ext z)
      have u : ¬ v.val < j.val := by omega
      have v' : ¬ w.val < j.val := by omega
      simp [stock,u,v']

theorem distinguish (D : ℚ) (d : 0 < D) (i : Pre) : frozen D i.val ≠ live D (i.val+1) := by
  by_cases h : i=17
  · subst i; change 2*122-(122+D) ≠ 122+D; linarith
  · have a : i.val < 17 := by simp only [Fin.ext_iff] at h; omega
    have same (d₁ d₂ : ℚ) (j : Nat) (hj : j < 18) : live d₁ j = live d₂ j := by simp [live,show j≠18 by omega]
    unfold frozen; rw [same D width i.val (by omega),same D width (i.val+1) (by omega)]
    have e : ∀ j : Pre, frozen width j.val ≠ live width (j.val+1) := by decide +kernel
    exact e i

theorem observable (t : Time) (v w : Leaf) :
    history width t v = history width t w ↔ node t v=node t w :=
  observableOf width (distinguish width (by decide +kernel)) t v w

theorem validStock (D : ℚ) (lo : 0 ≤ D) (hi : D ≤ 122) (t : Time) (w : Leaf) : 0 ≤ stock D t w := by
  by_cases e : t=18
  · subst t
    by_cases h : w=18
    · subst w; change 0 ≤ 122+D; linarith
    · by_cases j : w=17
      · subst w; change 0 ≤ 2*122-(122+D); linarith
      · have a : w.val < 17 := by simp only [Fin.ext_iff] at h j; omega
        have eq : stock D 18 w=stock width 18 w := by
          simp [stock,frozen,live,show w.val < 18 by omega,show w.val ≠ 18 by omega,show w.val+1 ≠ 18 by omega]
        rw [eq]; exact undNonnegative .. 
  · have a : t.val < 18 := by simp only [Fin.ext_iff] at e; omega
    have eq : stock D t w=stock width t w := by
      unfold stock; split
      · rename_i lt; simp [frozen,live,show w.val ≠ 18 by omega,show w.val+1 ≠ 18 by omega]
      · simp [live,show t.val ≠ 18 by omega]
    rw [eq]; exact undNonnegative ..

theorem fromHistory (t : Time) (w : Leaf) (F : Leaf → ℚ) :
    price F t w = observe width t w F / observe width t w (fun _ => 1) := by
  simpa [observe,weighted,observable] using price_is_cond t w F

end
end NewClockTree
