import SectorPrices.Panel
namespace R2.SectorPrices
open R2.Move

/-- 实际两步都反弹，不借反复报同一个价制造类别。 -/
theorem rebounds : ∀ i j : Fin 9, i≤j → path i j 232 < path i j 233 ∧ path i j 233 < path i j 234 := by
  decide +kernel

theorem constSum (p : Quotes) (q : ℚ) (hc : ∀ d<233, p d=q) (n : ℕ) (hn : n≤233) :
    cumul p n = (n:ℚ)*q := by
  induction n with
  | zero => simp [cumul]
  | succ n ih => rw [cumul,ih (by omega),hc n (by omega),Nat.cast_succ]; ring

theorem constHit (p : Quotes) (q : ℚ) (hc : ∀ d<233, p d=q) (L : ℕ) (hl : 2≤L ∧ L≤233) :
    up (cumul p) p L 233 = true ↔ q < p 233 := by
  have h₀ := constSum p q hc
  have hb : (0:ℚ)<(L:ℚ)-1 := by
    apply sub_pos.mpr; exact_mod_cast (show 1<L from by omega)
  have prior : p (233-1)=q := hc _ (by decide)
  have next : cumul p (233+1) = (233:ℚ)*q+p 233 := by rw [cumul,h₀ 233 le_rfl]; norm_num
  simp only [up,decide_eq_true_eq]
  rw [prior,next,h₀ 233 le_rfl,h₀ (233-L) (by omega),h₀ (233+1-L) (by omega),
      Nat.cast_sub (show L≤233 from hl.2),Nat.cast_sub (show L≤233+1 from by omega)]
  push_cast
  have old : q*(L:ℚ) ≤ 233*q-(233-L)*q := by apply le_of_eq; ring
  have rhs : p 233*(L:ℚ)-(233*q+p 233-(234-L)*q) = (p 233-q)*((L:ℚ)-1) := by ring
  constructor
  · intro h
    have pos : 0<(p 233-q)*((L:ℚ)-1) := by linarith only [rhs,h.2.2.2]
    exact sub_pos.mp ((mul_pos_iff_of_pos_right hb).1 pos)
  · intro h
    have pos := mul_pos (sub_pos.mpr h) hb
    refine ⟨by omega,hl.2,old,?_⟩; linarith only [rhs,pos]

/-- 换成横盘预热：首个观察只会是第1或9类，中间类一个也不可能。 -/
theorem flatOpen (p : Quotes) (q : ℚ) (hc : ∀ d<233, p d=q) :
    grade (hits p) 233 233 = if q < p 233 then 9 else 1 := by
  have m : (fun i => hits p i 233) = fun i => decide (i<8 ∧ q<p 233) := by
    funext i; apply Bool.eq_iff_iff.2
    simp only [hits,decide_eq_true_eq]
    by_cases hi : i<8
    · have bounds : 2≤period i ∧ period i≤233 := by interval_cases i <;> decide +kernel
      rw [constHit p q hc _ bounds]; simp [hi]
    · have he : periods[i]? = none := List.getElem?_eq_none (by change 8 ≤ i; omega)
      simp [period,he,up,hi]
  simp only [grade,current,m]
  by_cases h : q<p 233
  · simp only [h,and_true,↓reduceIte,run_cut]; decide
  · simp only [h,and_false,decide_false,↓reduceIte]; rfl

/- 除了类别，再逐线核两拍是否真的新穿。 -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem allMasks : ∀ a b : Fin 9, a ≤ b → ∀ k : Fin 8,
    flag a b k 233 = decide (k.val<a.val) ∧
    flag a b k 234 = decide (a.val≤k.val ∧ k.val<b.val) := by decide +kernel

theorem bothAbove : sma (path 8 8) 234 5 = some (5124/5) ∧
    sma (path 8 8) 235 5 = some (41913/40) ∧
    5124/5 < path 8 8 233 ∧ 41913/40 < path 8 8 234 := by
  simp only [sma,prefix_fast]; decide +kernel

#print axioms allMasks
#print axioms bothAbove
#print axioms windowSum
#print axioms up_iff
#print axioms prefix_fast
#print axioms rebounds
#print axioms allPairs
#print axioms named
#print axioms marketRange
#print axioms marketEnds
#print axioms flatOpen
#print axioms noRepeat
end R2.SectorPrices
