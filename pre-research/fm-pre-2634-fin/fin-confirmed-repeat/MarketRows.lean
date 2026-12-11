module
public import ClockSeam.Raw
public import ClockSeam.Market

namespace FinClockMarket
open ChanLab.Fin.FiniteCallMarket ClockSeam
@[expose] public section
noncomputable section
def times : List Time := [0,1,2,3,4,5,6]
def short (v : Leaf) := nearTape v 7 times
def long (v : Leaf) := farTape v times
def equity (v : Leaf) := stockTape v times
def A : List ℚ := [65249,76520,65351,76622,65453,76723,65352]
def L : List ℚ := [65249,76520,65351,76622,65453,76724,65555]
def S : List ℚ := [100000,122600,101200,123800,102400,125000,103600]

theorem marketRows : short none = A ∧ long none = L ∧ equity none = S := by
  have a0 : cents (nearPrice 7 0 none) = 65249 := by apply nearTick <;> decide +kernel
  have l0 : cents (farPrice 0) = 65249 := by apply farTick <;> decide +kernel
  have a1 : cents (nearPrice 7 1 none) = 76520 := by apply nearTick <;> decide +kernel
  have l1 : cents (farPrice 1) = 76520 := by apply farTick <;> decide +kernel
  have a2 : cents (nearPrice 7 2 none) = 65351 := by apply nearTick <;> decide +kernel
  have l2 : cents (farPrice 2) = 65351 := by apply farTick <;> decide +kernel
  have a3 : cents (nearPrice 7 3 none) = 76622 := by apply nearTick <;> decide +kernel
  have l3 : cents (farPrice 3) = 76622 := by apply farTick <;> decide +kernel
  have a4 : cents (nearPrice 7 4 none) = 65453 := by apply nearTick <;> decide +kernel
  have l4 : cents (farPrice 4) = 65453 := by apply farTick <;> decide +kernel
  have a5 : cents (nearPrice 7 5 none) = 76723 := by apply nearTick <;> decide +kernel
  have l5 : cents (farPrice 5) = 76724 := by apply farTick <;> decide +kernel
  have a6 : cents (nearPrice 7 6 none) = 65352 := by apply nearTick <;> decide +kernel
  have l6 : cents (farPrice 6) = 65555 := by apply farTick <;> decide +kernel
  refine ⟨?_,?_,?_⟩
  · simp [short,nearTape,times,A,a0,a1,a2,a3,a4,a5,a6]
  · simp [long,farTape,fairFar,times,L,l0,l1,l2,l3,l4,l5,l6]
  · norm_num [equity,stockTape,times,S,cents,stock,value,seen,
      ChanLab.Fin.GreeksTwoRows.stockR,ChanLab.Fin.GreeksTwoRows.stockQ,Fin.isValue]

theorem rowsOnAtom (v : Leaf) (hv : seen 6 v = none) : short v = A ∧ long v = L ∧ equity v = S := by
  have eq (t : Time) (h : t ≤ 6) : seen t v = seen t none :=
    (rawHistory t v none).mpr (fun i hi => (rawHistory 6 v none).mp hv i (hi.trans h))
  have q (t : Time) (h : t ≤ 6) (F : Leaf → ℝ) : historyMean t v F = historyMean t none F := by
    simp only [historyMean_eq_cond,ChanLab.Fin.FiniteCallMarket.cond,atomSum,eq t h]
  have a (t : Time) (h : t ≤ 6) : stock t v = stock t none := (rawHistory 6 v none).mp hv t h
  rw [←marketRows.1,←marketRows.2.1,←marketRows.2.2]
  simp only [short,long,equity,nearTape,farTape,stockTape,nearPrice,times,List.map_cons,List.map_nil]
  simp only [q 0 (by decide), q 1 (by decide), q 2 (by decide), q 3 (by decide), q 4 (by decide), q 5 (by decide), q 6 (by decide),
             a 0 (by decide), a 1 (by decide), a 2 (by decide), a 3 (by decide), a 4 (by decide), a 5 (by decide), a 6 (by decide), and_self]

theorem atomMass : (∑ v : Leaf, if seen 6 v = none then (treeLaw v).toReal else 0) =
    1/64000000000000 := by
  calc
    _ = atomSum 6 none (fun _ => 1) := by simp only [atomSum,show seen 6 none = none from rfl,treeLawAt,mul_one]
    _ = _ := (spineMass (6:Time)).trans (by norm_num [stay,Fin.isValue])

/-- 未舍入的模型价：近月在相同两窗的减弱超过九厘、不足十二厘。 -/
theorem rawShort :
    let q := fun t => nearPrice 7 t none
    9/1000 < (q 3-q 2)-(q 5-q 4) ∧ (q 3-q 2)-(q 5-q 4) < 12/1000 := by
  dsimp only
  have a2 := abs_lt.mp (shortBand 7 2 (by decide) (by decide +kernel) (by decide +kernel))
  have a3 := abs_lt.mp (shortBand 7 3 (by decide) (by decide +kernel) (by decide +kernel))
  have a4 := abs_lt.mp (shortBand 7 4 (by decide) (by decide +kernel) (by decide +kernel))
  have a5 := abs_lt.mp (shortBand 7 5 (by decide) (by decide +kernel) (by decide +kernel))
  open ChanLab.Fin.GreeksTwoRows in
    norm_num [shortRef,farRef,stockQ,codeQ,tauQ,Fin.isValue] at a2 a3 a4 a5
  constructor <;> linarith

end
end
end FinClockMarket
