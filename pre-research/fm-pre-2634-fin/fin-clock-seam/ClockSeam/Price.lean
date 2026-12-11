module
public import ChanLab.Proved.Fin.Pricing.FiniteCallMarket
public import ChanLab.Proved.Fin.Pricing.CallReplication.Market

/-! # 同树同行权价的提前到期：缩短期限究竟从每个报价中拿走多少？ -/
namespace ClockSeam
open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.CallReplication ChanLab.Fin.GreeksTwoRows
@[expose] public section
noncomputable section

/-- 同一树、同一 K=900。到期收到的钱以后留作零利率现金。 -/
def claim (m : Time) (w : Leaf) := payoff (stock m w)
def nearPrice (m t : Time) (w : Leaf) := historyMean t w (claim m)
def farPrice (t : Time) := pricedAlong t
def timeValue (m : Time) := farPrice m - claim m none

theorem condKnown (t : Time) (w : Leaf) (F : Leaf → ℝ)
    (h : ∀ v, seen t v = seen t w → F v = F w) : cond t w F = F w := by
  rw [ChanLab.Fin.FiniteCallMarket.cond, div_eq_iff (atomPositive _ _).ne',mul_comm]
  unfold atomSum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : seen t v = seen t w <;> simp [hv, h v]

theorem settled (m t : Time) (w : Leaf) (h : m ≤ t) :
    nearPrice m t w = claim m w := by
  rw [nearPrice,historyMean_eq_cond]
  apply condKnown
  intro v hv
  exact congrArg payoff ((rawHistory t v w).mp hv m h)

theorem survivalGapStep (m : Time) (t : Pre) (h : t.val < m.val) :
    farPrice t.castSucc - nearPrice m t.castSucc none =
        stay * (farPrice t.succ - nearPrice m t.succ none) := by
  have e := (allBackward (claim m)).2 t
  have side (z : Side) : claim m (some (t,z)) = sideCall z := by
    simp [claim,stock,value,seen,h,sideCall]
  simp_rw [side] at e
  simp only [farPrice,recovered,nearPrice,historyMean_eq_cond]
  linarith only [callStep t,e]

theorem exactGap (m t : Time) (h : t ≤ m) :
    farPrice t - nearPrice m t none = stay^(m.val-t.val)*timeValue m := by
  induction t using Fin.reverseInduction with
  | last =>
    obtain rfl := le_antisymm (Fin.le_last m) h
    simp [settled,timeValue]
  | cast i ih =>
    by_cases he : i.castSucc = m
    · subst m; simp [settled,timeValue]
    · have hi : i.val < m.val := (show i.castSucc < m from lt_of_le_of_ne h he)
      have hn : i.succ ≤ m := hi
      rw [survivalGapStep _ _ hi,ih hn]
      have hp : m.val-i.castSucc.val = (m.val-i.succ.val)+1 := by
        change m.val-i.val=(m.val-(i.val+1))+1; omega
      rw [hp,pow_succ]; ring

/-- 保住两拍严格上升的充要条件。等号为打平；右侧保留真实的时钟差。 -/
theorem rise_iff (m i j : Time) (hi : i ≤ m) (hj : j ≤ m) :
    nearPrice m i none < nearPrice m j none ↔
      (stay^(m.val-j.val)-stay^(m.val-i.val))*timeValue m < farPrice j - farPrice i := by
  have a := exactGap m i hi
  have b := exactGap m j hj
  constructor <;> intro e <;> linarith

theorem tv_bounds (m : Time) : 0 ≤ timeValue m ∧ timeValue m ≤ 806 := by
  rw [timeValue,farPrice,recovered]
  change 0 ≤ actual m - payoff (stockR m) ∧ actual m - payoff (stockR m) ≤ 806
  exact ⟨sub_nonneg.mpr (marketBounds m).1,
    sub_le_self _ (le_max_right _ _) |>.trans (pathCap m).2.2⟩

/-- 差额恰等于期限损耗的增量时，逐拍近月报价打平。 -/
theorem tie_iff (m i j : Time) (hi : i ≤ m) (hj : j ≤ m) :
    nearPrice m i none = nearPrice m j none ↔
      (stay^(m.val-j.val)-stay^(m.val-i.val))*timeValue m = farPrice j - farPrice i := by
  have a := exactGap m i hi
  have b := exactGap m j hj
  constructor <;> intro e <;> linarith

/-- 只查远月两拍的价差、剩余拍数和已知全树常数，毋须代入 m 拍的股价。 -/
theorem safeRise (m i j : Time) (hij : i ≤ j) (hj : j ≤ m)
    (margin : stay^(m.val-j.val)*806 < farPrice j-farPrice i) :
    nearPrice m i none < nearPrice m j none := by
  apply (rise_iff m i j (hij.trans hj) hj).2
  have h₀ := (tv_bounds m).1
  have h₁ := (tv_bounds m).2
  have hq : 0 ≤ stay := by norm_num [stay]
  calc
    _ ≤ stay^(m.val-j.val)*timeValue m :=
      mul_le_mul_of_nonneg_right (sub_le_self _ (pow_nonneg hq _)) h₀
    _ ≤ stay^(m.val-j.val)*806 := mul_le_mul_of_nonneg_left h₁ (pow_nonneg hq _)
    _ < _ := margin

/-- 在第 m 拍以前，两次条件定价满足同一个全支撑测度下的一步公平条件；
m 拍起，近月支付已定，财富上的解释是现金。 -/
theorem fairNear (m : Time) (t : Pre) (w : Leaf) :
    cond t.castSucc w (nearPrice m t.succ) = nearPrice m t.castSucc w := by
  have point (u : Time) (v : Leaf) : nearPrice m u v = cond u v (claim m) :=
    historyMean_eq_cond .. 
  by_cases hm : m ≤ t.succ
  · have hs : nearPrice m t.succ = claim m := funext (fun v => settled m t.succ v hm)
    rw [hs,point]
  · have ht : t.succ < m := lt_of_not_ge hm
    let live := fun u => cond u none (claim m)
    have rec0 (i : Pre) (hi : i.val < m.val) :
        live i.castSucc = stay*live i.succ + ∑ z:Side,residual i z*sideCall z := by
      have e := (allBackward (claim m)).2 i
      simpa [live,claim,stock,value,seen,hi,sideCall] using e
    have align (u : Time) (hu : u ≤ m) (v : Leaf) :
        nearPrice m u v = value live sideCall u v := by
      rw [point,atAllNodes (allBackward _)]
      cases h : seen u v with
      | none => simp [value,h,live]
      | some p =>
        obtain ⟨j,z⟩ := p
        have hj : j.val < u.val := by
          cases v with
          | none => simp [seen] at h
          | some p =>
            obtain ⟨a,b⟩ := p
            simp only [seen] at h
            split at h
            · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
              assumption
            · contradiction
        have hjm := lt_of_lt_of_le hj (show u.val ≤ m.val from hu)
        simp only [value,h]; simp [claim,stock,value,seen,hjm,sideCall]
    rw [funext (align t.succ ht.le),align _ (Fin.castSucc_lt_succ.trans ht).le w]
    exact onePeriod t (rec0 t (Fin.castSucc_lt_succ.trans ht)) w

end
end
end ClockSeam
