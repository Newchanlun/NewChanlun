from pathlib import Path
d=Path(__file__).resolve().parent
s=(d/'KernelChecks.lean').read_text()
s=s.replace('[1, -1, 2, 0, -2, 3] : List ℚ).getD t 0','[-2, 1, -3, 2, 2, -1] : List ℚ).getD t (-1)')
s=s.replace('[0, 1, 4, -1, 0, 2] : List ℚ).getD t 2','[3, -2, 1, 0, -1, 1] : List ℚ).getD t 0')
s=s.replace('def pp : EmaParams := EmaParams.ofPeriod 3','def pp : EmaParams := EmaParams.ofPeriod 2')
s=s.replace('⟨1, 3, 3, by decide, .atZero 7, .priorState (-5), .firstValue⟩','⟨2, 5, 2, by decide, .priorState (-8), .atZero 13, .firstValue⟩')
s=s.replace('fun k => if k = 0 then 19 else 2, 1, 9','fun k => if k = 0 then -13 else 2, 1, 9')
s=s.replace('(fun k : ℕ => (k : ℚ))','(fun k : ℕ => (k : ℚ)^2)')
(d/'SecondChecks.lean').write_text(s)

