import SectorPrices.Model

namespace R2.SectorPrices
open R2.Move

theorem current (h : Hits) (k : ℕ) : ever h k k = fun i => h i k := by
  funext i; apply Bool.eq_iff_iff.2; rw [ever_true]
  constructor
  · rintro ⟨x,l,r,p⟩
    have : x=k := by omega
    simpa [this] using p
  · intro p; exact ⟨k,le_rfl,le_rfl,p⟩

theorem two (h : Hits) (k : ℕ) : ever h k (k+1) = fun i => h i k || h i (k+1) := by
  funext i; apply Bool.eq_iff_iff.2; rw [ever_true,Bool.or_eq_true]
  constructor
  · rintro ⟨x,l,r,p⟩; have e : x=k ∨ x=k+1 := by omega
    rcases e with rfl|rfl; exact Or.inl p; exact Or.inr p
  · rintro (p|p); exact ⟨k,le_rfl,by omega,p⟩; exact ⟨k+1,by omega,le_rfl,p⟩

def flag (i j line time : ℕ) : Bool := up (fast i j) (path i j) (period line) time

theorem hit_flag (i j : ℕ) : hits (path i j) = flag i j := by
  funext line time; simp only [hits,flag,up,prefix_fast]

def shortPoint (i j : ℕ) : Row :=
  ((1+run 8 (fun line => flag i j line 233) : ℕ),
   (1+run 8 (fun line => flag i j line 233 || flag i j line 234) : ℕ))

theorem point_fast (i j : ℕ) : point (path i j) = shortPoint i j := by
  simp only [point,grade,current,two,shortPoint,hit_flag]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2500000 in
theorem table : ∀ i j : Fin 9, i ≤ j →
     shortPoint i j = ((i.val:ℤ)+1,(j.val:ℤ)+1) := by decide +kernel

theorem allPairs (u v : ℕ) (h : 1 ≤ u ∧ u ≤ v ∧ v ≤ 9) :
    point (path (u-1) (v-1)) = ((u:ℤ),(v:ℤ)) := by
  let i : Fin 9 := ⟨u-1,by omega⟩
  let j : Fin 9 := ⟨v-1,by omega⟩
  have p := table i j (show i≤j from by change u-1 ≤ v-1; omega)
  rw [point_fast]; change shortPoint i j = _
  rw [p]; apply Prod.ext <;> dsimp [i,j] <;> omega

/-- 连续两拍都高于 5 期线，第二拍不构成新的上穿。 -/
theorem noRepeat : hits (path 8 8) 0 233 = true ∧ hits (path 8 8) 0 234 = false ∧
    (point (path 8 8) = (9,9)) := by
  rw [hit_flag,point_fast]; decide +kernel

end R2.SectorPrices
