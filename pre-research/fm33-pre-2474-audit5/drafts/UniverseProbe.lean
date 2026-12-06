module
public import Chan.Defs.Base.Segment
@[expose] public section
namespace AuditUniverse
universe u
def mixedBind {P : Type _} (p : P) : Option (Nat × P) := do
  let i ← (some 1 : Option Nat)
  pure (i,p)
def byMatch {P : Type u} (p : P) : Option (Nat × P) :=
  match (some 1 : Option Nat) with
  | none => none
  | some i => some (i,p)
set_option pp.universes true in
#check @mixedBind
set_option pp.universes true in
#check @byMatch
end AuditUniverse
