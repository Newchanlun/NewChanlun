import Full.Book
namespace Cap
/-- 从实际仓位计算函数推出：正报价且买得起整笔容量时，全额股数无需另作假设。 -/
theorem cashOrder {c p cap : ℚ} (cash : 0 < c) (price : 0 < p) (liquid : c/p ≤ cap) :
    size .fractional c p cap = some (c/p) ∧ c - (c/p)*p = 0 := by
  have paid : (c/p)*p = c := div_mul_cancel₀ c price.ne'
  constructor
  · simp [size, proposal, cash, price, div_pos cash price, liquid, paid]
  · simp [paid]

/-- 对已实现的无费实际资金递推，下一轮可动用的现金为当轮结余加实际净回款，
只有全额时才简化为终价/进价倍率。 -/
theorem reInvest {c p cap b : ℚ} (cash : 0<c) (price : 0<p) (liquid : c/p ≤ cap) :
    (size .fractional c p cap).map (fun q => c-q*p+q*b) = some (c*(b/p)) := by
  obtain ⟨q,z⟩ := cashOrder cash price liquid
  simp only [q, Option.map_some, z, zero_add]
  congr 1
  simp [div_eq_mul_inv, mul_assoc, mul_comm p⁻¹ b]

/-- 用反例确实触碰的两道门：任何执行模式中，零股与超出公开容量均不可能成交。 -/
theorem actualSize {m : Mode} {c p d q : Rat} (fill : size m c p d = some q) :
    0 < q ∧ q ≤ d ∧ q*p ≤ c := by
  by_cases h : 0 < p ∧ 0 < c
  · cases r : proposal m c p with
    | none => simp [size,h.1,h.2,r] at fill
    | some v =>
      by_cases hv : 0 < v ∧ v ≤ d ∧ v*p ≤ c
      · have : v = q := by simpa [size,h.1,h.2,r,hv.1,hv.2.1,hv.2.2] using fill
        exact this ▸ hv
      ·
        by_cases hv0 : 0 < v
        · by_cases hv1 : v ≤ d
          · have hg : ¬ v*p ≤ c := fun v2 => hv ⟨hv0,hv1,v2⟩
            simp [size,h.1,h.2,r,hv0,hv1,hg] at fill
          · simp [size,h.1,h.2,r,hv0,hv1] at fill
        · simp [size,h.1,h.2,r,hv0] at fill
  · by_cases p0 : 0<p
    · have c0 : ¬ 0<c := fun v => h ⟨p0,v⟩
      simp [size,p0,c0] at fill
    · simp [size,p0] at fill
#print axioms actualSize
#print axioms cashOrder
#print axioms reInvest
end Cap
