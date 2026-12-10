import Event
namespace Chan.Audit.Separation.Fm60bLegacyTally
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
variable {P : Type _} [LinearOrder P]

theorem legacy_formal_iff_departure (xs : List (Seg P)) (n k : Nat) (d : Dir) :
    ((legacyScanHit? xs n).map fun h => (h.k, h.side, classifyHit h.z h.k)) =
        some (k, d, .formal) ↔
      ((Center.window? xs n (n + extRun xs n)).bind fun z => z.departureIndex? d xs) = some k := by
  exact R2.Event60.legacy_formal_iff_departure xs n k d
#print axioms legacy_formal_iff_departure

theorem eventClass_formal_iff (xs : List (Seg P)) (k : Nat) (d : Dir) :
    ((k, d) ∈ legacyEvents xs ∧ eventClass xs (k, d) = .formal) ↔
      ∃ n < xs.length,
        ((Center.window? xs n (n + extRun xs n)).bind fun z => z.departureIndex? d xs) = some k := by
  exact R2.Event60.eventClass_formal_iff xs k d
#print axioms eventClass_formal_iff
end Chan.Audit.Separation.Fm60bLegacyTally
