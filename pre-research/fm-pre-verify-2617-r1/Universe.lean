import Lean
import Chan.Proofs.AltBasics
open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Proofs.SymmetryBasics
namespace Chan.Proofs.AltBasics
universe u v w
variable {P : Type u} {Q : Type v} {R : Type w} [LinearOrder P] [LinearOrder Q] [LinearOrder R]
theorem audit_frozen (xs : List (Seg P)) (f : Seg P → Span)
    (h : xs.IsChain (fun a b => a.dir ≠ b.dir)) :
    (xs.map fun s => Seg.withSource s (f s)).IsChain (fun a b => a.dir ≠ b.dir) := by sorry
set_option pp.universes true in
#check @audit_frozen
set_option pp.universes true in
#check @withSource_alternating
example : @audit_frozen = @withSource_alternating := rfl
end Chan.Proofs.AltBasics
