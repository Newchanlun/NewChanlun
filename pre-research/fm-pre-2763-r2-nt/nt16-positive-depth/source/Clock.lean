import SignalChecks
import Chan.Proofs.LivenessBasics
namespace NT16Clock
open Chan.Defs Chan.Defs.Limits Chan.Proofs.LivenessBasics T2763

/-- 已知前 n 笔；对不加限制的每条延拓，原坐标 p 之后都会出现严格更高的价。 -/
def ForcedHigher (x : InfPath ℚ) (n p : Nat) : Prop :=
  ∀ y, prefixOf y n = prefixOf x n → ∃ e, p < e ∧ y p < y e

/-- 价格子句的精确边界，转折并未被定义成价格上升。 -/
theorem forced_iff_seen (x : InfPath ℚ) {p n : Nat} (hp : p < n) :
    ForcedHigher x n p ↔ ∃ e, p < e ∧ e < n ∧ x p < x e := by
  constructor
  · intro h
    let y : InfPath ℚ := fun t => if t < n then x t else x p
    have hy : prefixOf y n = prefixOf x n := (prefixOf_eq_iff _ _ _).2 (by
      intro i hi; simp [y,hi])
    obtain ⟨e,he,higher⟩ := h y hy
    by_cases lt : e < n
    · exact ⟨e,he,lt,by simpa [y,hp,lt] using higher⟩
    · simp [y,lt] at higher
  · rintro ⟨e,he,hen,higher⟩ y hy
    have agree := (prefixOf_eq_iff _ _ _).1 hy
    exact ⟨e,he,by simpa [agree p hp, agree e hen] using higher⟩

theorem not_forced_at_last (x : InfPath ℚ) (p : Nat) : ¬ ForcedHigher x (p+1) p := by
  rw [forced_iff_seen x (by omega)]
  rintro ⟨e,ha,hb,_⟩; omega

def qs : List ℚ := [4,1,2,1,4,3]
def qs7 : List ℚ := qs ++ [7/2]
def six := baseOf qs (by decide +kernel)
def seven := baseOf qs7 (by decide +kernel)
def tape (i : Nat) : ℚ := qs[i]?.getD (if i%2 = 0 then 5/2 else 2)
def rebound (i : Nat) : ℚ := qs7[i]?.getD (7/2)
theorem prefixes : prefixOf tape 6 = qs ∧ prefixOf rebound 6 = qs ∧ prefixOf rebound 7 = qs7 := by decide +kernel

theorem positive_live_tail (i : Nat) (hi : 6 ≤ i) :
    0 < tape i ∧ tape i < tape 5 ∧ tape i ≠ tape (i+1) := by
  have a : qs.length ≤ i := by simpa [qs] using hi
  have b : qs.length ≤ i+1 := by omega
  have val : tape 5 = 3 := by decide +kernel
  rw [val]
  simp only [tape,List.getElem?_eq_none a,List.getElem?_eq_none b,Option.getD_none]
  rcases Nat.mod_two_eq_zero_or_one i with he|he <;>
    simp [he,Nat.add_mod] <;> norm_num

theorem real_thirds :
    (getC six 0 5 = some 5 ∧ ((getD six .maxExt 0 0).map (fun d => Chan.Defs.Signal.thirdPoint d .up 5)) = some true) ∧
    (getC seven 0 5 = some 5 ∧ ((getD seven .maxExt 0 0).map (fun d => Chan.Defs.Signal.thirdPoint d .up 5)) = some true) := by decide +kernel

theorem signal_of_third {b : Chan.Defs.Alt.AltSeq ℚ} (j : Judge)
    (h : getC b 0 5 = some 5 ∧ ((getD b .maxExt 0 0).map (fun d => Chan.Defs.Signal.thirdPoint d .up 5)) = some true) :
    SignalAt (getD b .maxExt) (getC b) j 0 5 .up := by
  obtain ⟨hc,ht⟩ := h
  cases hd : getD b .maxExt 0 0 with
  | none => simp [hd] at ht
  | some d => exact ⟨0,d,5,hd,hc,Or.inr (Or.inr (by simpa [hd] using ht))⟩

/-- 收益必要条件不成立，就不必选定一种“下跌→非下跌”定义。 -/
theorem six_refutes_safety (j : Judge) (turn : InfPath ℚ → Nat → Prop) :
    SignalAt (getD six .maxExt) (getC six) j 0 5 .up ∧
    ¬ (∀ y : InfPath ℚ, prefixOf y 6 = qs → turn y 5 ∧ ∃ e, 5 < e ∧ y 5 < y e) := by
  refine ⟨signal_of_third j real_thirds.1, ?_⟩
  intro h
  obtain ⟨e,he,hh⟩ := (h tape prefixes.1).2
  exact (not_lt_of_ge (positive_live_tail e (by omega)).2.1.le) hh

/-- 对定名的可许可族，反例确实属于族才破坏全延拓合同。 -/
theorem admitted_counterpath (j : Judge) (H : InfPath ℚ → Prop) (admit : H tape)
    (turn : InfPath ℚ → Nat → Prop) :
    SignalAt (getD six .maxExt) (getC six) j 0 5 .up ∧
    ¬ (∀ y : InfPath ℚ, prefixOf y 6 = qs → H y → turn y 5 ∧ ∃ e, 5 < e ∧ y 5 < y e) := by
  refine ⟨signal_of_third j real_thirds.1, ?_⟩
  intro h
  obtain ⟨e,he,hh⟩ := (h tape prefixes.1 admit).2
  exact (not_lt_of_ge (positive_live_tail e (by omega)).2.1.le) hh

/-- 第七笔是 7/2，已高于第六笔的 3；从更晚的前缀问同一坐标 p。 -/
theorem seven_retrospective (j : Judge) :
    SignalAt (getD seven .maxExt) (getC seven) j 0 5 .up ∧ ForcedHigher rebound 7 5 := by
  refine ⟨signal_of_third j real_thirds.2, (forced_iff_seen _ (by decide)).2 ?_⟩
  exact ⟨6,by decide,by decide,by decide +kernel⟩

#print axioms forced_iff_seen
#print axioms admitted_counterpath
#print axioms six_refutes_safety
#print axioms seven_retrospective
end NT16Clock
