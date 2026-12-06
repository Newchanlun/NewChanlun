import ChanExplore.Units2493.WitnessEval
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanExplore.Units2493 ChanExplore.Units2493.Design1
namespace UnitsAudit
universe u
variable {P : Type u} [LinearOrder P]
def pureConn (es : List UnitEdge) := ∀ e ∈ es, e.kind = .conn
def Room (r : UnitRule.{u}) : Prop :=
  ∀ {A : Type u} [LinearOrder A] (k : Nat) (xs : List (Seg A)) (p : List UnitEdge)
    (i j sc : Nat), pureConn p → r.rank k xs p i j .conn = some sc → i+3 ≤ xs.length

private theorem pureRoom {r : UnitRule.{u}} (h : Room r) {k} {xs : List (Seg P)}
    {p i es} (w : WalkUnit r k xs p i es) (hp : pureConn p) (he : pureConn es) (hn : es ≠ []) :
    i + es.length + 2 ≤ xs.length := by
  induction w with
  | stop => contradiction
  | @step p i j kd rest hw _ ih =>
    have hk := he _ (List.mem_cons_self ..)
    change kd = .conn at hk
    subst kd
    obtain ⟨sc,hm⟩ := winner_mem_unit r hw
    obtain ⟨hij,_,hr⟩ := mem_ends_unit r hm
    have ha := h k xs p i j sc hp hr
    cases rest with
    | nil => simp; omega
    | cons e tl =>
      have ht := ih (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx; rfl; exact hp _ hx)
        (by intro x hx; exact he _ (List.mem_cons_of_mem _ hx)) (by simp)
      simp only [List.length_cons] at ht ⊢
      omega

theorem shrinks {r : UnitRule.{u}} (hmin : UnitMinBounds r) (room : Room r)
    {xs : List (Seg P)} {k e es} (w : WalkUnit r k xs [] 0 (e::es)) :
    (e::es).length < xs.length := by
  by_cases hc : (e::es).any (fun x => x.kind == .center) = true
  · have h := walkUnit_size_center r k xs hmin w (Nat.zero_le _)
    simp [hc] at h; simp; omega
  · have he : pureConn (e::es) := by
      intro x hx
      cases hh : x.kind with
      | conn => rfl
      | center => exact False.elim (hc (List.any_eq_true.mpr ⟨x,hx,by simp [hh]⟩))
    have hh := pureRoom room w (by simp [pureConn]) he (by simp)
    omega

private theorem histories {xs : List (Seg P)} (p : List UnitEdge) (hp : pureConn p) :
    evalD1CarryState xs p = .fresh ∨ evalD1CarryState xs p = .invalid := by
  induction p with
  | nil => exact Or.inl rfl
  | cons e tl ih =>
    have hk := hp e (List.mem_cons_self ..)
    have hh := ih (by intro x hx; exact hp x (List.mem_cons_of_mem _ hx))
    simp only [evalD1CarryState,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change stepD1CarryHistory xs (evalD1CarryState xs tl) e = .fresh ∨ stepD1CarryHistory xs (evalD1CarryState xs tl) e = .invalid
    rcases hh with h | h <;> rw [h] <;> simp [stepD1CarryHistory,d1CarryStep,hk] <;> split_ifs <;> simp_all

theorem roomCarry : Room d1CarryRule.{u} := by
  intro A _ k xs p i j sc hp hr
  rcases histories (xs := xs) p hp with h | h <;>
    by_contra bad <;> simp [d1CarryRule,h,d1CarryStep,bad] at hr

private theorem historiesN {A : Type} [LinearOrder A] {xs : List (Seg A)} (p : List UnitEdge) (hp : pureConn p) :
    evalD1NoCapState xs p = .fresh ∨ evalD1NoCapState xs p = .invalid := by
  induction p with
  | nil => exact Or.inl rfl
  | cons e tl ih =>
    have hk := hp e (List.mem_cons_self ..)
    have hh := ih (by intro x hx; exact hp x (List.mem_cons_of_mem _ hx))
    simp only [evalD1NoCapState,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change stepD1NoCapHistory xs (evalD1NoCapState xs tl) e = .fresh ∨ stepD1NoCapHistory xs (evalD1NoCapState xs tl) e = .invalid
    rcases hh with h | h <;> rw [h] <;> simp [stepD1NoCapHistory,d1NoCapStep,hk] <;>
      (repeat' first | split | progress simp_all)
theorem roomNoCap : Room d1NoCapRule := by
  intro A _ k xs p i j sc hp hr
  rcases historiesN (xs := xs) p hp with h | h <;>
    by_contra bad <;> simp [d1NoCapRule,h,d1NoCapStep,bad] at hr
theorem roomSame (sub : UnitRule.{u}) : Room (d1SameLevelRule 0 sub) := by
  intro A _ k xs p i j sc hp hr
  by_contra bad
  by_cases h : k = 0 <;> simp [d1SameLevelRule,h,d1SameLevelStep,bad] at hr
end UnitsAudit
