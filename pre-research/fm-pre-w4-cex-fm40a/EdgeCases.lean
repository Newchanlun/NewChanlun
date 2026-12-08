module
public import Chan.Proxy.Macd
@[expose] public section
open Chan.Proxy
namespace FM40aEdge
def x (k : ℕ) : ℚ := 1 + 2 * k
def p (s : EmaSeed) := EmaParams.ofPeriod 3 s
def M (s : EmaSeed) : MacdParams := ⟨1,3,3,by decide,.firstValue,.firstValue,s⟩
def six (s : EmaSeed) : List ℚ :=
  [x 0 - emaSeq (p s) x 0,
   emaSeq (p s) (fun _ => 2) 0 - 2,
   emaSeq (p s) (fun k => x k + 2) 0 - (emaSeq (p s) x 0 + 2),
   emaSeq (p s) (fun k => 2 * x k) 0 - 2 * emaSeq (p s) x 0,
   (p s).alpha * emaSeq (p s) x 0 - (p s).alpha * x 0,
   (macdSeq (M s) x 0).hist]
example : six .firstValue = [0,0,0,0,0,0] := by decide +kernel
example : six (.atZero 11) = [-10,9,-2,-11,5,-22] := by decide +kernel
example : six (.priorState (-13)) = [7,-15/2,-1,13/2,-7/2,13] := by decide +kernel
-- 无旧价且 n=10 时，atZero 只经历九次更新，带距1仍不够。
def z : ZeroAxisBoundData := ⟨fun _ => 0,0,10,by decide,0,0,by decide,by intros; simp⟩
example : ¬ z.SeedWithinDelta (.atZero 1) 1 ∧ z.bound 1 < |z.dif (.atZero 1)| := by decide +kernel
def z9 : ZeroAxisBoundData := { z with n := 9, nine_le := by decide, recent_mem := by intros; simp [z] }
example : ¬ z9.SeedWithinDelta (.atZero 1) 1 ∧ |z9.dif (.atZero 1)| < z9.bound 1 := by decide +kernel
end FM40aEdge
