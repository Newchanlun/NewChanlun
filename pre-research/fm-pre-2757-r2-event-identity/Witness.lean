import Event
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Audit.Separation.Fm60bLegacyTally
namespace R2.Event60
/-- 原件 Kernel E04 已写定的六段输入与两种计数；这里把两种子和同一个离开事件对起来。 -/
theorem E04_two_seeds_one_event :
 let xs:=prices [4130,4087,4122,4015,4122,4050,4077]
 eventClasses xs (4,.down)=[.formal,.formal] ∧
 ((legacyScanHit? xs 0).map triple)=some (4,.down,.formal) ∧
 ((legacyScanHit? xs 1).map triple)=some (4,.down,.formal) ∧
 ((Center.window? xs 0 (extRun xs 0)).bind fun z=>z.departureIndex? .down xs)=some 4 ∧
 ((Center.window? xs 1 (1+extRun xs 1)).bind fun z=>z.departureIndex? .down xs)=some 4 ∧
 legacyTally xs=(2,0,0) ∧ eventTally xs=(1,0,0) := by decide +kernel
#print axioms E04_two_seeds_one_event
end R2.Event60
