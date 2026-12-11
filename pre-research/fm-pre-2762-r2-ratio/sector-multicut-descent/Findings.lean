import Profiles
import Family
import ExampleTree
open SectorTree QSC QCert
namespace Multi.Result
open Fast Criterion Permit Patch
attribute [local irreducible] tall short
theorem rubric {v : Tape} (h : Cone v) : sig v = if strict v then tall else short := twoGates gridValid h
theorem shortDescends : Down Cone sig short := fullSignatureDownTree gridValid
theorem nativeIdentity : sig a₀ = short ∧ sig b₀ = short ∧ sig c₀ = tall := by
  unfold a₀ b₀; rw [midShape]
  rw [classify gridValid (by norm_num [near]) (by norm_num [near]),
    classify gridValid (by norm_num [near]) (by norm_num [near]),
    classify gridValid (by norm_num [near]) (by norm_num [near])]
  norm_num [cls]
theorem excluded {D : Tape → Prop} (d : Closed D) {K} {c : Tape → K} {k : K} {a b : Tape}
    (ha : D a) (hb : D b) (ea : c a ≠ k) (eb : c b ≠ k) (e : c (mid a b)=k) :
    ¬ Down D c k := by
  intro down
  have h (i : Fin 2) : D (duo a b i) := by unfold duo; split <;> assumption
  obtain ⟨i,hh⟩ := (downIffHit D d c k).mp down _ (fun _ : Fin 2 => by decide +kernel) _ h
    ((congrArg c (pairMid a b)).trans e)
  unfold duo at hh; split at hh
  · exact ea hh
  · exact eb hh
theorem tallCannot : ¬ Down Cone sig tall :=
  excluded coneClosed (inside (by norm_num [near]) (by norm_num [near]) : Cone a₀)
    (inside (by norm_num [near]) (by norm_num [near]) : Cone b₀)
    (nativeIdentity.1 ▸ distinct.symm) (nativeIdentity.2.1 ▸ distinct.symm) nativeIdentity.2.2
theorem neitherBranch :
    (¬ Down Domain br (some .expansionUp)) ∧ (¬ Down Domain br (some .separatedUp)) := by
  obtain ⟨l,r⟩ := case1Gate
  obtain ⟨a,b,p⟩ := failure
  constructor
  · exact excluded domainClosed l r (by rw [a]; decide) (by rw [b]; decide) p
  · have x : Cone a₀ := inside (by norm_num [near]) (by norm_num [near])
    have y : Cone b₀ := inside (by norm_num [near]) (by norm_num [near])
    exact excluded domainClosed (coneAdmitted x) (coneAdmitted y)
      (by rw [exactTriple.1]; decide) (by rw [exactTriple.2.1]; decide) exactTriple.2.2
/-- One pair tests signature vs branch on the same full window. -/
def ctrl := quote (3/5) 31 36
def ictrl := patched right 2480 2880
theorem ctrlEq (i : Tick) : money (ictrl i) = ctrl i := by
  simpa only [ictrl,ctrl,show money 2480=31 by decide +kernel,show money 2880=36 by decide +kernel] using patchEq rightEq 2480 2880 i
theorem ctrlSigned : Domain ctrl := endpoint (by simp [sources,ictrl]) ctrlEq
def iRoot := patched avg 2480 2880
theorem ctrlMid (i : Tick) : money (iRoot i) = mid p₁ ctrl i := by
  rw [show money (iRoot i) = quote (19/40) (money 2480) (money 2880) i from patchEq avgEq _ _ i]
  unfold mid p₁ ctrl quote
  by_cases e : i=180 <;> by_cases d : i=228 <;> simp only [e,d,ite_true,ite_false]
  all_goals first | decide +kernel | unfold tape; ring
set_option maxRecDepth 160000
set_option maxHeartbeats 0
private theorem ctrlFacts₁ : (gener times ictrl).full.branch = some .expansionUp := by decide +kernel
private theorem ctrlFacts₂ : (gener times iRoot).full.branch = some .expansionUp := by decide +kernel
private theorem ctrlCount₁ : (gener times iA).trace.length = 8 := by decide +kernel
private theorem ctrlCount₂ : (gener times ictrl).trace.length = 8 := by decide +kernel
private theorem ctrlCount₃ : (gener times iRoot).trace.length = 10 := by decide +kernel
theorem projections : br (mid p₁ ctrl) = br ctrl ∧
    (sig (mid p₁ ctrl)).trace.length = 10 ∧ (sig p₁).trace.length = 8 ∧ (sig ctrl).trace.length = 8 := by
  refine ⟨((nativeBr ctrlMid).trans ctrlFacts₂).trans ((nativeBr ctrlEq).trans ctrlFacts₁).symm,?_,?_,?_⟩
  · rw [model ctrlMid]; exact ctrlCount₃
  · rw [model mixA]; exact ctrlCount₁
  · rw [model ctrlEq]; exact ctrlCount₂
end Multi.Result
