import Chan.Proofs.CanonicalTowerBase
import Chan.Proofs.CenterBasics
import Chan.Proofs.TrendTypeBasics

namespace R2.Interval
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics
variable {P : Type _} [LinearOrder P]
abbrev Inside (xs : List (Seg P)) (a b : Nat) (z : Center P) :=
  a ≤ z.start ∧ z.stop ≤ b ∧ xs.extract z.start z.stop = z.cover
abbrev Touch (i : Nat) (z : Center P) := i < z.stop ∧ z.start < i+3
abbrev Ordered (cs : List (Center P)) := cs.Pairwise (fun z w => z.stop ≤ w.start)
abbrev Account (xs : List (Seg P)) (a b : Nat) (cs : List (Center P)) :=
  ∀ i, a ≤ i → i+3 ≤ b → CanSeedCenter xs i = true → ∃ z ∈ cs, Touch i z

theorem three (z : Center P) : z.start + 3 ≤ z.stop := by simp [Center.stop,Center.cover]

theorem recover (xs : List (Seg P)) (z : Center P) (hj : z.stop ≤ xs.length)
    (hc : xs.extract z.start z.stop = z.cover) : Center.window? xs z.start z.stop = some z := by
  cases z with
  | mk n a b c t hs he =>
    simp only [Center.window?, ite_eq_right (Nat.not_lt.mpr hj), hc, Center.cover, dite_eq_left hs, dite_eq_left he]

def coord (a b : Nat) := List.range' a (b+1-a)
theorem mem_coord (a b i : Nat) : i ∈ coord a b ↔ a ≤ i ∧ i ≤ b := by
  simp [coord,List.mem_range'_1]; omega

def vertices (xs : List (Seg P)) (a b : Nat) :=
  (coord a b).flatMap fun i => (coord (i+3) b).filterMap (Center.window? xs i)

theorem mem_vertices {xs : List (Seg P)} {a b : Nat} (hb : b ≤ xs.length) (z : Center P) :
    z ∈ vertices xs a b ↔ Inside xs a b z := by
  constructor
  · intro h
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,win⟩ := List.mem_filterMap.mp h
    obtain ⟨s,e⟩ := window?_cover win
    obtain ⟨_,len,bound⟩ := win_fields win
    have t : z.stop = j := by
      have n := congrArg List.length e
      simp [List.extract] at n
      unfold Center.stop; omega
    exact ⟨s ▸ ((mem_coord _ _ _).mp hi).1, t ▸ ((mem_coord _ _ _).mp hj).2, by simpa [s,t] using e.symm⟩
  · rintro ⟨low,hi,cov⟩
    have sz := three z
    refine List.mem_flatMap.mpr ⟨z.start,(mem_coord _ _ _).mpr ⟨low,by omega⟩,?_⟩
    exact List.mem_filterMap.mpr ⟨z.stop,(mem_coord _ _ _).mpr ⟨sz,hi⟩,recover _ _ (by omega) cov⟩

/-- 在半开空隙 [a,b) 内没有整个落入的可成核三段。 -/
def quiet (xs : List (Seg P)) (a b : Nat) : Bool :=
  (List.range' a (b+1-(a+3))).all fun i => !CanSeedCenter xs i

theorem quiet_iff (xs : List (Seg P)) (a b : Nat) : quiet xs a b = true ↔
    ∀ i, a ≤ i → i+3 ≤ b → CanSeedCenter xs i = true → False := by
  unfold quiet
  rw [List.all_eq_true]
  constructor
  · intro h i lo hi seed
    have hm : i ∈ List.range' a (b+1-(a+3)) := List.mem_range'_1.mpr ⟨lo,by omega⟩
    simpa [seed] using h i hm
  · intro h i hm
    obtain ⟨lo,hi⟩ := List.mem_range'_1.mp hm
    cases e : CanSeedCenter xs i with
    | false => rfl
    | true => exact False.elim (h i lo (by omega) e)

def Layout (xs : List (Seg P)) (b : Nat) : Nat → List (Center P) → Prop
  | a,[] => quiet xs a b = true
  | a,z::cs => Inside xs a b z ∧ quiet xs a z.start = true ∧ Layout xs b z.stop cs

theorem layout_iff (xs : List (Seg P)) (a b : Nat) (cs : List (Center P)) :
    Layout xs b a cs ↔
    (∀ z ∈ cs, Inside xs a b z) ∧ Ordered cs ∧ Account xs a b cs := by
  induction cs generalizing a with
  | nil => simp [Layout,Account,quiet_iff]
  | cons z cs ih =>
    have z3 := three z
    rw [Layout,ih]
    constructor
    · rintro ⟨iz,q,inside,ord,acc⟩
      obtain ⟨zs,zt,zc⟩ := iz
      refine ⟨?_,List.pairwise_cons.mpr ⟨fun y hy => (inside y hy).1,ord⟩,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|h
        · exact ⟨zs,zt,zc⟩
        · have iy := inside y h; exact ⟨by have := iy.1; omega,iy.2⟩
      · intro i lo hi seed
        by_cases first : i+3 ≤ z.start
        · exact False.elim ((quiet_iff _ _ _).mp q i lo first seed)
        by_cases last : z.stop ≤ i
        · obtain ⟨v,hv,hit⟩ := acc i last hi seed; exact ⟨v,List.mem_cons_of_mem _ hv,hit⟩
        · exact ⟨z,by simp,by omega,by omega⟩
    · rintro ⟨inside,order,acc⟩
      obtain ⟨ord,chain⟩ := List.pairwise_cons.mp order
      have iz := inside z List.mem_cons_self
      refine ⟨iz,?_,fun y hy => ⟨ord y hy,(inside y (List.mem_cons_of_mem _ hy)).2⟩,chain,?_⟩
      · apply (quiet_iff _ _ _).2
        intro i lo hi seed
        obtain ⟨y,hy,hit⟩ := acc i lo (by have := iz.2.1; omega) seed
        rcases List.mem_cons.mp hy with rfl|h
        · have := hit.2; omega
        · have := ord y h; have := hit.2; omega
      · intro i lo hi seed
        obtain ⟨y,hy,hit⟩ := acc i (by have := iz.1; omega) hi seed
        rcases List.mem_cons.mp hy with rfl|h
        · have := hit.1; omega
        · exact ⟨y,h,hit⟩

theorem layoutLen {xs : List (Seg P)} {cs : List (Center P)} {a b : Nat}
    (ha : a ≤ b) (h : Layout xs b a cs) : 3*cs.length ≤ b-a := by
  induction cs generalizing a with
  | nil => simp
  | cons z cs ih =>
    obtain ⟨iz,_,rest⟩ := h
    have n := ih iz.2.1 rest
    have dx := three z
    simp only [List.length_cons]
    have := iz.1; omega

end R2.Interval
