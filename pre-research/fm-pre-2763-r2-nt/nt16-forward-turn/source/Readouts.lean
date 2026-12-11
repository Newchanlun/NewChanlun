import ClockBoundary
namespace Forward
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal ChanLab.Signal Reversal
set_option maxRecDepth 200000
def desc (ps : List ℚ) :=
  (decompAtDepth? pol R dir 1 0 (extract ps)).map fun d =>
    d.ledger.completed.map fun c => (c.first,c.stop,trendText (classifyTrend c))
def lowFuture := extendWith history (fun _ => 1)
def highFuture := extendWith history (fun _ => 100)
theorem positiveTails :
    Compatible lowFuture history ∧ Compatible highFuture history ∧
    (∀ n, 0 < lowFuture n ∧ 0 < highFuture n) ∧
    (∀ n ≥ 143, lowFuture n = 1 ∧ highFuture n = 100) ∧
    lowFuture 71 = 2 ∧ lowFuture 72 = 16 ∧ lowFuture 142 = 32 := by
  have pos : ∀ q ∈ history, 0 < q := by decide +kernel
  refine ⟨fullCylinder _ _,fullCylinder _ _,?_,?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  · intro n
    by_cases hn : n < history.length
    · simpa [lowFuture,highFuture,extendWith,List.getElem?_eq_getElem hn] using pos _ (List.getElem_mem hn)
    · simp [lowFuture,highFuture,extendWith,List.getElem?_eq_none (Nat.le_of_not_gt hn)]; decide
  · intro n hn
    have h : history.length ≤ n := by rwa [historyLen]
    simp [lowFuture,highFuture,extendWith,List.getElem?_eq_none h]

/-- 相同的 143 笔以后延续末价；所有未来重建的塔均无此点，
    甚至允许每次读取另挑一个力度函数。 -/
theorem foreverBlind :
    ∃ x, Compatible x history ∧ (∀ n, 0 < x n) ∧
      ∀ n ≥ 143, TurnAt (extract (Chan.Defs.Limits.prefixOf x n)) 1 71 ∧
        ∀ J : StrengthJudge ℚ, ¬ BuyAt (extract (Chan.Defs.Limits.prefixOf x n)) J 71 := by
  let pre := left ++ right
  have eq : pre ++ [32] = history := rfl
  have len : pre.length+1 = 143 := by decide +kernel
  let x := stopped pre 32
  have adm : Compatible x history := fullCylinder (pre ++ [32]) (fun _ => 32)
  refine ⟨x,adm,?_,?_⟩
  · intro n
    by_cases hn : n < history.length
    · rw [seenValue adm n hn]
      exact (show ∀ q ∈ history, 0 < q by decide +kernel) _ (List.getElem_mem hn)
    · change 0 < (history[n]?).getD 32
      rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)]; decide
  · intro n hn
    refine ⟨(uniform adm n hn).1,?_⟩
    rw [show extract (Chan.Defs.Limits.prefixOf x n) = extract history from stoppedBase pre 32 n (len ▸ hn)]
    exact blind

#print axioms foreverBlind
#print axioms positiveTails
#eval (history.length,desc history)
#eval (history.length+left.length,desc (history ++ left))
#eval (2*history.length,desc (history ++ history))
end Forward
