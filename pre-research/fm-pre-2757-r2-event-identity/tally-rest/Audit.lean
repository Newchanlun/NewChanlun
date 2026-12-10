import WF1R60RevMTally
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open Chan.Audit.Separation.Fm60bLegacyTally
namespace R2.FM60Audit
/-- 末段没有价幅，但是真实的回试：方向标记向上，整段严格在核下。 -/
def flatBack : List (Seg Nat) := prices [0,3,2,3,0] ++
 [mkSegE .up 0 0 0 0 4 (by decide) (by decide) (by decide)]
def flatZig : Zigzag Nat := ⟨⟨flatBack,by decide +kernel⟩,by decide +kernel⟩

theorem flatBack_counts :
 zigzagB flatBack=true ∧ strictPriceDirB flatBack=false ∧
 (flatBack[4]?.map (fun s=>(s.range.lo,s.range.hi,s.dir)))=some (0,0,.up) ∧
 extRun flatBack 0=4 ∧ extRun flatBack 1=3 ∧
 eventClasses flatBack (3,.down)=[.formal,.fourSeg] ∧
 legacyTally flatBack=(1,1,0) ∧ eventTally flatBack=(1,0,0) ∧ mainlineViolations flatBack=0 := by
 decide +kernel
/-- 原件 E04 的读数不变，两个种子，只有一个向下的正式离开。 -/
theorem E04_inputs :
 let xs:=prices [4130,4087,4122,4015,4122,4050,4077]
 eventClasses xs (4,.down)=[.formal,.formal] ∧ legacyTally xs=(2,0,0) ∧ eventTally xs=(1,0,0) := by
 decide +kernel
end R2.FM60Audit
#print axioms legacy_formal_iff_departure
#print axioms fourSeg_iff_shape
#print axioms mainlineAgrees_of_hit
#print axioms mainlineViolations_eq_zero
#print axioms eventClass_formal_iff
#print axioms zigzag_legacyHit_eq
#print axioms zigzag_no_nonCandidate
#print axioms zigzag_tally_eq_extRun
#print axioms nonZigzag_nonCandidate_at_depth0
#print axioms R2.FM60Audit.flatBack_counts
#print axioms R2.FM60Audit.E04_inputs
