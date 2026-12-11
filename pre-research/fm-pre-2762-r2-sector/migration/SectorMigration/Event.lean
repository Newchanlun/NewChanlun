import SectorMigration.Cell

namespace R2.Move
/-- 依周期从短到长编号，原始时间按同一时间轴排序；只读前八个周期。 -/
abbrev Hits := ℕ → ℕ → Bool

def ever (hit : Hits) (s a i : ℕ) : Bool :=
  (List.range (a+1)).any fun j => decide (s ≤ j) && hit i j

theorem ever_true (hit : Hits) (s a i : ℕ) :
  ever hit s a i = true ↔ ∃ j, s ≤ j ∧ j ≤ a ∧ hit i j = true := by
  simp [ever,List.any_eq_true]; aesop

def run : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => if f 0 then (run n (fun i => f (i+1)))+1 else 0

def grade (hit : Hits) (s a : ℕ) : ℕ := 1+run 8 (ever hit s a)

theorem run_bound (n : ℕ) (f : ℕ → Bool) : run n f ≤ n := by
  induction n generalizing f with
  | zero => simp [run]
  | succ n ih => simp only [run]; split <;> first | exact Nat.succ_le_succ (ih _) | omega

theorem run_mono (n : ℕ) (f g : ℕ → Bool) (h : ∀ i, f i = true → g i = true) :
    run n f ≤ run n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    by_cases hf : f 0 = true
    · simp [run,hf,h 0 hf]; exact ih _ _ (fun i u => h (i+1) u)
    · simp [run,hf]

theorem grade_mono (hit : Hits) (s a b : ℕ) (hab : a ≤ b) :
    grade hit s a ≤ grade hit s b := by
  simp only [grade,Nat.add_le_add_iff_left]; apply run_mono
  intro i hi; obtain ⟨j,hj,hk,hh⟩ := (ever_true _ _ _ _).1 hi
  exact (ever_true _ _ _ _).2 ⟨j,hj,hk.trans hab,hh⟩

theorem run_cut (n k : ℕ) : run n (fun i => decide (i < k)) = min n k := by
  induction n generalizing k with
  | zero => simp [run]
  | succ n ih =>
    cases k with
    | zero => simp [run]
    | succ k =>
      simp only [run, Nat.zero_lt_succ, decide_true, ↓reduceIte, Nat.succ_lt_succ_iff]
      rw [ih]; omega

/-- 两次脉冲是未约束的突破事件证人，不是原始价格序列。 -/
def pulses (a b u v : ℕ) : Hits :=
  fun i j => decide ((j=a ∧ i<u-1) ∨ (j=b ∧ i<v-1))

theorem realise {s a b u v : ℕ} (hs : s ≤ a) (ha : a < b) (hp : 1 ≤ u ∧ u ≤ v ∧ v ≤ 9) :
    grade (pulses a b u v) s a = u ∧ grade (pulses a b u v) s b = v := by
  have eqA : ever (pulses a b u v) s a = fun i => decide (i<u-1) := by
    funext i; apply Bool.eq_iff_iff.2; rw [ever_true]; simp only [pulses,decide_eq_true_eq]
    constructor
    · rintro ⟨j,_,hj,h⟩; omega
    · intro h; exact ⟨a,hs,le_rfl,Or.inl ⟨rfl,h⟩⟩
  have eqB : ever (pulses a b u v) s b = fun i => decide (i<v-1) := by
    funext i; apply Bool.eq_iff_iff.2; rw [ever_true]; simp only [pulses,decide_eq_true_eq]
    constructor
    · rintro ⟨j,_,_,h⟩; omega
    · intro h; exact ⟨b,by omega,le_rfl,Or.inr ⟨rfl,h⟩⟩
  simp only [grade,eqA,eqB,run_cut]; omega

def readings (s a b : ℕ) (hh : List Hits) : List Row :=
  hh.map fun hit => ((grade hit s a : ℤ),(grade hit s b : ℤ))

theorem realRows {s a b : ℕ} (hs : s ≤ a) (ha : a < b) (ps : List Row) :
   (∃ hits, readings s a b hits = ps) ↔ ∀ p ∈ ps, valid p := by
  constructor
  · rintro ⟨hh,rfl⟩ p hp
    rcases List.mem_map.mp hp with ⟨f,_,rfl⟩
    have hm := grade_mono f s a b ha.le
    have h9 := run_bound 8 (ever f s b)
    simp only [valid,grade] at *; omega
  · intro hp
    let mk := fun p : Row => pulses a b p.1.toNat p.2.toNat
    refine ⟨ps.map mk,?_⟩
    simp only [readings, List.map_map]
    conv_rhs => rw [← List.map_id ps]
    apply List.map_congr_left
    intro p h
    have hv := hp p h
    have u : (p.1.toNat : ℤ) = p.1 := Int.toNat_of_nonneg (by unfold valid at hv; omega)
    have v : (p.2.toNat : ℤ) = p.2 := Int.toNat_of_nonneg (by unfold valid at hv; omega)
    obtain ⟨e₀,e₁⟩ := realise (u:=p.1.toNat) (v:=p.2.toNat) hs ha (by unfold valid at hv; omega)
    simp only [Function.comp_apply,mk,e₀,e₁,u,v,Prod.mk.eta,id_eq]

end R2.Move
