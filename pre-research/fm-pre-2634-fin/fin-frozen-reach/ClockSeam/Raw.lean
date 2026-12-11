module
public import ClockSeam.Reads
import Mathlib.Analysis.Convex.Slope

namespace ClockSeam
open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.GreeksTwoRows
@[expose] public section
noncomputable section

/-- 不经整分：m=5 的后窗比前窗少 0.009 至 0.012 元，量化不是翻转的原因。 -/
theorem rawWeakens :
    let q := fun t => nearPrice 5 t none
    9/1000 < (q 1-q 0) - (q 3-q 2) ∧ (q 1-q 0) - (q 3-q 2) < 12/1000 := by
  dsimp only
  have a := abs_lt.mp (shortBand 5 0 (by decide) (by decide +kernel) (by decide +kernel))
  have b := abs_lt.mp (shortBand 5 1 (by decide) (by decide +kernel) (by decide +kernel))
  have c := abs_lt.mp (shortBand 5 2 (by decide) (by decide +kernel) (by decide +kernel))
  have d := abs_lt.mp (shortBand 5 3 (by decide) (by decide +kernel) (by decide +kernel))
  norm_num [shortRef,farRef,stockQ,codeQ,tauQ,Fin.isValue] at a b c d
  constructor <;> linarith

/-- 远月原始价格的两窗也算过：固定曲面的严格凸性给出不减的等宽割线。 -/
theorem farDoesNotWeaken : farPrice 1 - farPrice 0 ≤ farPrice 3 - farPrice 2 := by
  let f := fun s : ℝ => surface.price s 0 1
  have hc : ConvexOn ℝ Set.univ f := (actualConvex 0 1).convexOn
  have h₁ := hc.secant_mono_aux1 (x:=(1405:ℝ)) (y:=1626) (z:=1628)
    (Set.mem_univ _) (Set.mem_univ _) (by norm_num) (by norm_num)
  have h₂ := hc.secant_mono_aux1 (x:=(1405:ℝ)) (y:=1407) (z:=1628)
    (Set.mem_univ _) (Set.mem_univ _) (by norm_num) (by norm_num)
  have E (t : Time) : farPrice t = f ((codeQ t:ℝ)+900) := by
    rw [farPrice,recovered,codeToPrice]
    change lift (codeQ t) = lift (((codeQ t:ℝ)+900)-900+5*0)
    congr 1; ring
  rw [E,E,E,E]
  norm_num [codeQ,stockQ,tauQ,Fin.isValue]
  linarith only [h₁,h₂]

/-- 已观察到前四次留在主路径的整个原子都得到这份回执，不必等到第 81 拍。 -/
theorem observedAtom (w : Leaf) (hw : seen 4 w = none) :
    stockTape w tape5 = stockTape none tape5 ∧ farTape w tape5 = farTape none tape5 ∧
    nearTape w 3 tape4 = nearTape none 3 tape4 ∧ nearTape w 5 tape4 = nearTape none 5 tape4 ∧
    rolled w tape5 = rolled none tape5 := by
  have eq (t : Time) (h : t ≤ 4) : seen t w = seen t none :=
    (rawHistory t w none).mpr (fun i hi => (rawHistory 4 w none).mp hw i (hi.trans h))
  have q (t : Time) (h : t ≤ 4) (F : Leaf → ℝ) : historyMean t w F = historyMean t none F := by
    simp only [historyMean_eq_cond,ChanLab.Fin.FiniteCallMarket.cond,atomSum,eq t h]
  have a (t : Time) (h : t ≤ 4) : stock t w = stock t none := (rawHistory 4 w none).mp hw t h
  simp only [nearTape,farTape,stockTape,rolled,nearPrice,tape4,tape5,List.map_cons,List.map_nil]
  simp only [a 0 (by decide),a 1 (by decide),a 2 (by decide),a 3 (by decide),a 4 (by decide),
             q 0 (by decide),q 1 (by decide),q 2 (by decide),q 3 (by decide),q 4 (by decide),
             and_self]

theorem atomMass : (∑ w : Leaf, if seen 4 w = none then (treeLaw w).toReal else 0) =
    1/1600000000 := by
  calc
    _ = atomSum 4 none (fun _ => 1) := by simp only [atomSum,show seen 4 none = none from rfl,treeLawAt,mul_one]
    _ = _ := (spineMass (4:Time)).trans (by norm_num [stay,Fin.isValue])

end
end
end ClockSeam
