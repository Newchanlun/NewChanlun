module

public import Chan.Defs.Base.Pen
public import Chan.Audit.Literal.OrderAndCenter

/-!
# B-8：容差传递性反例与合成行情精度对照（#2627）

合成行情以百分之一点为刻度。量化规则在读取前统一选定。
-/

@[expose] public section

namespace Chan.Audit.Math.PrecisionRefutation

open Chan.Defs.Base Chan.Defs.Order Chan.Audit.Literal

def point (x : Int) : Bar Int := ⟨x, x, le_refl _⟩

def exactQuote : Quantizer Int Int := ⟨id, fun h => h⟩

def wholePoint : Quantizer Int Int :=
  ⟨fun x => x / 100, fun {a b} h => by change a / 100 ≤ b / 100; omega⟩

def price (x : Int) : Int := (exactQuote.mapBar (point x)).lo

/-- B-8：三个精确读取的点价在 0.50 点容差下，邻对接近而首尾不接近。 -/
theorem approxEq_three_quotes :
    b8_approxEqLiteral 50 (price 530000) (price 530040) ∧
    b8_approxEqLiteral 50 (price 530040) (price 530080) ∧
    ¬ b8_approxEqLiteral 50 (price 530000) (price 530080) := by
  decide

/-- B-8：这三点价否定容差为 0.50 点时的额外传递性要求。 -/
theorem refute_b8_approxEqEquivalenceTransitivityRequirement :
    ¬ b8_approxEqEquivalenceTransitivityRequirement 50 := by
  intro h
  exact approxEq_three_quotes.2.2
    (h (by decide) _ _ _ approxEq_three_quotes.1 approxEq_three_quotes.2.1)

/-- B-8：对任一正整数容差，精确读取点价 0、tol、2 × tol 均给出同一形状的反例。 -/
theorem refute_b8_for_every_positive_tol (tol : Int) (hpos : 0 < tol) :
    ¬ b8_approxEqEquivalenceTransitivityRequirement tol := by
  intro h
  have h01 : b8_approxEqLiteral tol (price 0) (price tol) := by
    change intAbsDiff 0 tol ≤ tol
    simp [intAbsDiff, show (0 : Int) ≤ tol by omega]
  have h12 : b8_approxEqLiteral tol (price tol) (price (2 * tol)) := by
    change intAbsDiff tol (2 * tol) ≤ tol
    simp [intAbsDiff, show tol ≤ 2 * tol by omega]
    omega
  have h02 := h hpos (price 0) (price tol) (price (2 * tol)) h01 h12
  change intAbsDiff 0 (2 * tol) ≤ tol at h02
  simp [intAbsDiff, show (0 : Int) ≤ 2 * tol by omega] at h02
  omega

def bars : List (Bar Int) :=
  ([200, 100, 300, 500, 700, 708, 650] : List Int).map point

def readBars (q : Quantizer Int Int) := klineNormalize ⟨.up⟩ (bars.map q.mapBar)

/-- B-8：合成序列中的 7.00、7.08 在整点映射下同价，主干消包含后少一根；
老笔口径由一笔变零笔。这不是历史行情或中枢的回放。 -/
theorem precision_changes_pen_on_synthetic_quotes :
    (readBars exactQuote).length = 7 ∧
    (readBars wholePoint).length = 6 ∧
    (parsePens oldPenRule (readBars exactQuote)).map
      (fun p => (p.start.pivot.extreme, p.stop.pivot.extreme)) = [(100, 708)] ∧
    (parsePens oldPenRule (readBars wholePoint)).length = 0 := by
  decide +kernel

end Chan.Audit.Math.PrecisionRefutation
