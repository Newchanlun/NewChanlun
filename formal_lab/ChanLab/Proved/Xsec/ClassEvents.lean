module

public import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Prod.Basic

/-! # 在同一反弹窗口内读两次个股类别

106:30 取最短的未曾攻克周期；这里把每拍、每周期是否攻克作为输入。
两次读数来自同一股票同一窗口，故类别不降；反过来，任意合法配对均有事件历史。
本模块不为“攻克”指定价格算法。
-/

namespace ChanLab.Xsec.SectorMigration

@[expose] public section

abbrev Row := ℤ × ℤ

def valid (p : Row) : Prop := 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 9

/-- 第一维从短周期到长周期，第二维是时间；每格只记本拍的攻克事件。 -/
abbrev Hits := ℕ → ℕ → Bool

def ever (hit : Hits) (s a i : ℕ) : Bool :=
  (List.range (a+1)).any fun j => decide (s ≤ j) && hit i j

theorem ever_true (hit : Hits) (s a i : ℕ) :
  ever hit s a i = true ↔ ∃ j, s ≤ j ∧ j ≤ a ∧ hit i j = true := by
  simp only [ever,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,hs,h⟩; exact ⟨j,hs,by omega,h⟩
  · rintro ⟨j,hs,hj,h⟩; exact ⟨j,by omega,hs,h⟩

def prefixLength : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => if f 0 then (prefixLength n (fun i => f (i+1)))+1 else 0

theorem prefixLength_cut (n k : ℕ) : prefixLength n (fun i => decide (i < k)) = min n k := by
  induction n generalizing k with
  | zero => simp [prefixLength]
  | succ n ih =>
    cases k with
    | zero => simp [prefixLength]
    | succ k =>
      simp only [prefixLength, Nat.zero_lt_succ, decide_true, ↓reduceIte, Nat.succ_lt_succ_iff]
      rw [ih]; omega

/-- 第 106 课的九类：从最短周期起连续曾攻克的条数加一。 -/
def grade (hit : Hits) (s a : ℕ) : ℕ := 1+prefixLength 8 (ever hit s a)

theorem grade_mono (hit : Hits) (s a b : ℕ) (hab : a ≤ b) :
    grade hit s a ≤ grade hit s b := by
  have run_mono (n : ℕ) (f g : ℕ → Bool) (h : ∀ i, f i = true → g i = true) :
      prefixLength n f ≤ prefixLength n g := by
    induction n generalizing f g with
    | zero => rfl
    | succ n ih =>
      by_cases hf : f 0 = true
      · simp [prefixLength,hf,h 0 hf]; exact ih _ _ (fun i u => h (i+1) u)
      · simp [prefixLength,hf]
  simp only [grade,Nat.add_le_add_iff_left]; apply run_mono
  intro i hi; obtain ⟨j,hj,hk,hh⟩ := (ever_true _ _ _ _).1 hi
  exact (ever_true _ _ _ _).2 ⟨j,hj,hk.trans hab,hh⟩

/-- 一基类别始终落在 1…9。 -/
theorem grade_bounds (hit : Hits) (s a : ℕ) : 1 ≤ grade hit s a ∧ grade hit s a ≤ 9 := by
  have run_bound (n : ℕ) (f : ℕ → Bool) : prefixLength n f ≤ n := by
    induction n generalizing f with
    | zero => simp [prefixLength]
    | succ n ih => simp only [prefixLength]; split <;> first | exact Nat.succ_le_succ (ih _) | omega
  have := run_bound 8 (ever hit s a)
  unfold grade
  omega

/-- 零基的九类索引；对外展示、计算板块均值用一基的 grade。 -/
def classOf (hit : Hits) (s a : ℕ) : Fin 9 :=
  ⟨grade hit s a - 1, by have := grade_bounds hit s a; omega⟩

theorem everAtStart (h : Hits) (k : ℕ) : ever h k k = fun i => h i k := by
  funext i; apply Bool.eq_iff_iff.2; rw [ever_true]
  constructor
  · rintro ⟨x,l,r,p⟩
    have : x=k := by omega
    simpa [this] using p
  · intro p; exact ⟨k,le_rfl,le_rfl,p⟩

theorem everAtNext (h : Hits) (k : ℕ) : ever h k (k+1) = fun i => h i k || h i (k+1) := by
  funext i; apply Bool.eq_iff_iff.2; rw [ever_true,Bool.or_eq_true]
  constructor
  · rintro ⟨x,l,r,p⟩; have e : x=k ∨ x=k+1 := by omega
    rcases e with rfl|rfl; exact Or.inl p; exact Or.inr p
  · rintro (p|p); exact ⟨k,le_rfl,by omega,p⟩; exact ⟨k+1,by omega,le_rfl,p⟩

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
  simp only [grade,eqA,eqB,prefixLength_cut]; omega

def readings (s a b : ℕ) (hh : List Hits) : List Row :=
  hh.map fun hit => ((grade hit s a : ℤ),(grade hit s b : ℤ))

theorem realRows {s a b : ℕ} (hs : s ≤ a) (ha : a < b) (ps : List Row) :
   (∃ hits, readings s a b hits = ps) ↔ ∀ p ∈ ps, valid p := by
  constructor
  · rintro ⟨hh,rfl⟩ p hp
    rcases List.mem_map.mp hp with ⟨f,_,rfl⟩
    have hm := grade_mono f s a b ha.le
    have h9 := grade_bounds f s b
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
    simp only [Function.comp_apply,mk,e₀,e₁,u,v,id_eq]

end

end ChanLab.Xsec.SectorMigration
