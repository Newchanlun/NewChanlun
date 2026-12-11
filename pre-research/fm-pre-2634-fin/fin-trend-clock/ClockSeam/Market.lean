module
public import ClockSeam.Price

/-! # 加入同树的近月合约后，支持集与无套利约束不变。 -/
namespace ClockSeam
open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.CallReplication ChanLab.Fin.GreeksTwoRows
@[expose] public section
noncomputable section
set_option maxRecDepth 10000

theorem condEqOn (t : Time) (w : Leaf) {F G : Leaf → ℝ}
    (h : ∀ v, seen t v = seen t w → F v = G v) : cond t w F = cond t w G := by
  suffices e : atomSum t w F = atomSum t w G by rw [ChanLab.Fin.FiniteCallMarket.cond,e,ChanLab.Fin.FiniteCallMarket.cond]
  unfold atomSum
  apply Finset.sum_congr rfl; intro v _
  by_cases hv : seen t v = seen t w <;> simp [hv,h v]

/-- 同一已知历史选定现金、股票、远月、近月，下一拍对全体相容后继按相同持仓计价。 -/
def basket (m t : Time) (c s l a : ℝ) (w : Leaf) :=
  c + s*stock t w + l*call t w + a*nearPrice m t w

theorem fairBook (m : Time) (t : Pre) (w : Leaf) (c s l a : ℝ) :
    cond t.castSucc w (basket m t.succ c s l a) = basket m t.castSucc c s l a w := by
  have h₀ := condLinear t.castSucc w (fun _ => 1) (stock t.succ) c s
  have h₁ := condLinear t.castSucc w (fun v => c+s*stock t.succ v) (call t.succ) 1 l
  have h₂ := condLinear t.castSucc w (fun v => c+s*stock t.succ v+l*call t.succ v)
    (nearPrice m t.succ) 1 a
  simp only [condOne,mul_one,(allMartingales t w).1] at h₀
  simp only [one_mul,h₀,(allMartingales t w).2] at h₁
  change cond t.castSucc w (fun v => c+s*stock t.succ v+l*call t.succ v+a*nearPrice m t.succ v) = _
  simpa only [basket,one_mul,h₁,fairNear] using h₂

/-- 两个近月可与远月同时交易；下一拍任一相容后继都用本拍的同一组头寸。 -/
def multi (m n t : Time) (c s l a b : ℝ) (w : Leaf) :=
  basket m t c s l a w + b * nearPrice n t w
def Financed (m n : Time) (W : Time → Leaf → ℝ) : Prop := ∀ (t : Pre) (w : Leaf),
  ∃ c s l a b : ℝ, W t.castSucc w = multi m n t.castSucc c s l a b w ∧
    ∀ v, seen t.castSucc v = seen t.castSucc w → W t.succ v = multi m n t.succ c s l a b v

theorem fairMulti (m n : Time) (t : Pre) (w : Leaf) (c s l a b : ℝ) :
    cond t.castSucc w (multi m n t.succ c s l a b) = multi m n t.castSucc c s l a b w := by
  change cond t.castSucc w (fun v => basket m t.succ c s l a v + b*nearPrice n t.succ v) = _
  simpa only [one_mul,multi,fairBook,fairNear] using
    condLinear t.castSucc w (basket m t.succ c s l a) (nearPrice n t.succ) 1 b

private theorem posAt (t : Time) (w : Leaf) (F : Leaf → ℝ) (hn : ∀ v, 0 ≤ F v)
    (hp : 0 < F w) : 0 < cond t w F := by
  apply div_pos _ (atomPositive _ _)
  unfold atomSum
  apply Finset.sum_pos'
  · intro v _; split
    · exact mul_nonneg (massPos v).le (hn v)
    · exact le_rfl
  · exact ⟨w,Finset.mem_univ _,by simp [mul_pos (massPos w) hp]⟩

/-- 近月到期后只作现金；没有把合约图的生造跳变当作自融资财富。 -/
theorem expandedNoArb {m n : Time} {W : Time → Leaf → ℝ} (hf : Financed m n W)
    (h0 : W 0 none = 0) (nn : ∀ w, 0 ≤ W 81 w) : ¬ ∃ w, 0 < W 81 w := by
  have fair (t : Pre) (w : Leaf) : cond t.castSucc w (W t.succ) = W t.castSucc w := by
    obtain ⟨c,s,l,a,b,h,e⟩ := hf t w
    exact (condEqOn _ _ e).trans ((fairMulti ..).trans h.symm)
  have step (t : Time) : (∀ w, 0 ≤ W t w) ∧ (∀ w, 0 < W 81 w → 0 < W t w) := by
    induction t using Fin.reverseInduction with
    | last => exact ⟨nn,fun _ h => h⟩
    | cast t ih =>
      constructor
      · intro w
        rw [←fair t w]
        have e := condMono t.castSucc w (F:=fun _ => 0) (G:=W t.succ) ih.1
        rw [condKnown t.castSucc w _ (fun _ _ => rfl)] at e
        exact e
      · intro w h; rw [←fair t w]; exact posAt _ _ _ ih.1 (ih.2 w h)
  rintro ⟨v,h⟩
  have he (w : Leaf) : seen 0 w = none := by cases w <;> simp [seen]
  have eq0 : cond 0 v (W 1) = cond 0 none (W 1) := by
    simp only [ChanLab.Fin.FiniteCallMarket.cond,atomSum,he]
  have e := (step 0).2 v h
  rw [←show cond 0 v (W 1) = W 0 v from fair (0:Pre) v] at e
  change 0 < cond 0 v (W 1) at e
  rw [eq0,show cond 0 none (W 1) = W 0 none from fair (0:Pre) none,h0] at e
  exact lt_irrefl _ e

end
end
end ClockSeam
