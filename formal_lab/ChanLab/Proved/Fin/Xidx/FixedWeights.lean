module

public import ChanLab.Proved.Fin.Xidx.WeightCells
import Mathlib.Tactic.Linarith

/-! # 固定 P/Q 的实际报价比较与身份边界（#2634、#2762）

`read w` 从甲例原行情同时读段界和分支。以下定理分别核证原报价比较及若干具体
身份；整段权重分类的代表实算见同目录的复算说明。
-/

namespace ChanLab.Fin.Xidx.FixedWeights

public section
theorem tapeLength (w : ℚ) : (tape w).length = 242 := by
  simp [tape, mix, (sync .a).1, (sync .a).2.1]
end

@[expose] public section
def quote (w : ℚ) (i : Fin 242) : ℚ :=
  (tape w)[i.val]'(by rw [tapeLength]; exact i.isLt)

end

public section
theorem quoteAt (w : ℚ) (i : Fin 242) (a b : ℚ)
    (hp : (P .a)[i.val]? = some a) (hq : (Q .a)[i.val]? = some b) :
    quote w i = w*a+(1-w)*b := by
  have ht : (tape w)[i.val]? = some (w*a+(1-w)*b) := by
    simp [tape, mix, List.getElem?_zipWith, hp, hq]
  rw [List.getElem?_eq_getElem (by rw [tapeLength]; exact i.isLt)] at ht
  exact Option.some.inj ht
set_option maxRecDepth 200000

theorem quoteGuards (w : ℚ) :
    (quote w 100 < quote w 92 ↔ 9/25 < w) ∧
    (quote w 72 < quote w 56 ↔ w < 3/5) ∧
    (quote w 68 ≤ quote w 60 ↔ w ≤ 19/25) ∧
    (quote w 68 ≤ quote w 69 ↔ w ≤ 1/3) := by
  rw [quoteAt w 100 (118/5) (118/5) (by decide +kernel) (by decide +kernel),
      quoteAt w 92 30 20 (by decide +kernel) (by decide +kernel),
      quoteAt w 72 20 16 (by decide +kernel) (by decide +kernel),
      quoteAt w 56 (92/5) (92/5) (by decide +kernel) (by decide +kernel),
      quoteAt w 68 24 14 (by decide +kernel) (by decide +kernel),
      quoteAt w 60 (108/5) (108/5) (by decide +kernel) (by decide +kernel),
      quoteAt w 69 23 (29/2) (by decide +kernel) (by decide +kernel)]
  constructor <;> [skip; constructor <;> [skip; constructor]] <;> constructor <;> intro h <;> linarith

/-- 等权轨迹中第 3699 个事件比较这两拍相等；这里证明的是报价等式。 -/
theorem equalQuote72_8 (w : ℚ) : quote w 72 = quote w 8 ↔ w = 1/2 := by
  rw [quoteAt w 72 20 16 (by decide +kernel) (by decide +kernel),
      quoteAt w 8 18 18 (by decide +kernel) (by decide +kernel)]
  constructor <;> intro h <;> linarith

/-- 等权两枢的有向段界在 3/5 已经改变；从 3/5 到 19/25 两个边界点却同身份。 -/
theorem boundaryIdentities :
    identities (parse (tape (1/2))) ≠ identities (parse (tape (3/5))) ∧
    identities (parse (tape (3/5))) = identities (parse (tape (19/25))) ∧
    identities (parse (tape (19/25))) ≠ identities (parse (tape (4/5))) := by
  decide +kernel

end
end ChanLab.Fin.Xidx.FixedWeights
