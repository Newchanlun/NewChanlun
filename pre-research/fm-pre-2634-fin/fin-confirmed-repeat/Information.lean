module
public import MarketRows
import Mathlib.Analysis.Convex.Slope
namespace FinClockInfo
open FinClockMarket ChanLab.Fin.FiniteCallMarket ClockSeam ChanLab.Fin.GreeksTwoRows
@[expose] public section
noncomputable section

/-- 第5拍在线断言只需截至5的股价信息，连下一拍是否继续留在主路径也不用知道。 -/
theorem observedFive (v : Leaf) (hv : seen 5 v = none) :
    (short v).take 6 = A.take 6 ∧ (long v).take 6 = L.take 6 := by
  have eq (t : Time) (h : t ≤ 5) : seen t v = seen t none :=
    (rawHistory t v none).mpr (fun i hi => (rawHistory 5 v none).mp hv i (hi.trans h))
  have q (t : Time) (h : t ≤ 5) (F : Leaf → ℝ) : historyMean t v F = historyMean t none F := by
    simp only [historyMean_eq_cond,ChanLab.Fin.FiniteCallMarket.cond,atomSum,eq t h]
  rw [←marketRows.1,←marketRows.2.1]
  simp only [short,long,nearTape,farTape,nearPrice,times,List.map_cons,List.map_nil,List.take_succ_cons,List.take_zero]
  simp only [q 0 (by decide),q 1 (by decide),q 2 (by decide),q 3 (by decide),q 4 (by decide),q 5 (by decide),and_self]

/-- 上游已证该远月曲面严格凸；同宽两段的割线斜率不减。 -/
theorem rawLong : farPrice 3 - farPrice 2 ≤ farPrice 5 - farPrice 4 := by
  let f := fun s : ℝ => surface.price s 0 1
  have hc : ConvexOn ℝ Set.univ f := (actualConvex 0 1).convexOn
  have h₁ := hc.secant_mono_aux1 (x:=(1407:ℝ)) (y:=1628) (z:=1630)
    (Set.mem_univ _) (Set.mem_univ _) (by norm_num) (by norm_num)
  have h₂ := hc.secant_mono_aux1 (x:=(1407:ℝ)) (y:=1409) (z:=1630)
    (Set.mem_univ _) (Set.mem_univ _) (by norm_num) (by norm_num)
  have E (t : Time) : farPrice t = f ((codeQ t:ℝ)+900) := by
    rw [farPrice,recovered,codeToPrice]
    change lift (codeQ t) = lift (((codeQ t:ℝ)+900)-900+5*0)
    congr 1; ring
  rw [E,E,E,E]
  norm_num [codeQ,stockQ,tauQ,Fin.isValue]
  linarith only [h₁,h₂]

theorem sideAtSix (z : Side) (m : Time) (hm : 5 < m.val) :
    historyMean 6 (some (5,z)) (claim m) = sideCall z := by
  have hh : seen 6 (some (5,z)) = some (5,z) := by simp [seen,Fin.isValue]
  rw [historyMean_eq_cond,ChanLab.Fin.FiniteCallMarket.cond,sideAtom hh,sideAtom hh]
  simp only [mul_one]
  rw [mul_div_cancel_left₀ _ (massPos _).ne']
  simp [claim,stock,value,seen,hm,sideCall]

theorem tails (z : Side) :
    (short (some (5,z))).drop 6 = [(cents (sideCall z):ℚ)] ∧
    (long (some (5,z))).drop 6 = [(cents (sideCall z):ℚ)] := by
  simp [short,long,nearTape,farTape,times,nearPrice,sideAtSix z 7 (by decide),sideAtSix z 81 (by decide)]

theorem sideQuotes : (cents (sideCall 0),cents (sideCall 1),cents (sideCall 2)) =
    (0,0,510000) := by norm_num [cents,sideCall,payoff,underlying,Fin.isValue,Matrix.cons_val]

end
end
end FinClockInfo
