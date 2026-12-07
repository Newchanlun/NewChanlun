import StepAudit
namespace AuditSteps
open Chan.Defs.Base
open Fm2560Witness (exClimb14 exClimb24)
theorem climb14Increases : rankChange oldPenRule exClimb14 0 = some ([4], [2,6], 2,3) := by decide
theorem climb24Increases : rankChange sixBarPenRule exClimb24 8 = some ([6,13,18], [3,8,13,18], 3,4) := by decide
#print axioms climb14Increases
#print axioms climb24Increases
end AuditSteps
