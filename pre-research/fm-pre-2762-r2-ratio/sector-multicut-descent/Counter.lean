import Link
import Mathlib.Tactic.Ring
open QSC QCert
namespace Multi.Fast
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def iA := patched left 2480 2880
def iB := patched right 2640 2880
def iP := patched avg 2560 2880
theorem mixA (i : Tick) : money (iA i)=p₁ i := by
  simpa only [iA,p₁,show money 2480 = 31 by decide +kernel,show money 2880 = 36 by decide +kernel] using patchEq leftEq 2480 2880 i
theorem mixB (i : Tick) : money (iB i)=q₁ i := by
  simpa only [iB,q₁,show money 2640 = 33 by decide +kernel,show money 2880 = 36 by decide +kernel] using patchEq rightEq 2640 2880 i
theorem mixP (i : Tick) : money (iP i)=mid p₁ q₁ i := by
  rw [show money (iP i) = quote (19/40) (money 2560) (money 2880) i from patchEq avgEq _ _ i]
  unfold mid p₁ q₁ quote
  by_cases e : i=180 <;> by_cases d : i=228 <;> simp only [e,d,ite_true,ite_false]
  all_goals first | decide +kernel | unfold tape; ring
theorem nativeBr {v : Tape} {z : Tick → ℤ} (h : ∀ i,money (z i)=v i) : br v = (gener times z).full.branch := by
  have hh := congrArg (fun (x : Signature) => x.full.branch) (model h)
  simpa only [sig,native_branch,br] using hh
theorem caseA : (gener times iA).full.branch = some .separatedUp := by decide +kernel
theorem caseB : (gener times iB).full.branch = some .separatedUp := by decide +kernel
theorem caseP : (gener times iP).full.branch = some .expansionUp := by decide +kernel
theorem failure : br p₁ = some .separatedUp ∧ br q₁ = some .separatedUp ∧ br (mid p₁ q₁) = some .expansionUp :=
  ⟨(nativeBr mixA).trans caseA,(nativeBr mixB).trans caseB,(nativeBr mixP).trans caseP⟩
end Multi.Fast
