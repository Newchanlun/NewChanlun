module
public import Chan.Defs.Order.IntervalAlg
public import Chan.Defs.Path.Symmetry
@[expose] public section
namespace FM12
open Chan.Defs.Order Chan.Defs.Path
def bars {P : Type} [LinearOrder P] (ps : List P) : List (Bar P) := do
  let lo ← ps
  let hi ← ps
  if h : lo ≤ hi then return ⟨lo, hi, h⟩ else []
def cores {P : Type} [LinearOrder P] (bs : List (Bar P)) : List (CoreHull P) := do
  let c ← bs
  let u ← bs
  if h : u.contains c then return ⟨c,u,h⟩ else []
def lists {α : Type} (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => [] :: (xs.flatMap (fun x => (lists xs n).map (x :: ·)))
def permutations {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: as => (permutations as).flatMap fun l => (List.range (l.length+1)).map fun i => l.insertIdx i a
def labels : List RelPos := [.separatedUp,.separatedDown,.expansionUp,.expansionDown,.coresOverlap]
def swap : RelPos → RelPos
  | .separatedUp => .separatedDown
  | .separatedDown => .separatedUp
  | .expansionUp => .expansionDown
  | .expansionDown => .expansionUp
  | .coresOverlap => .coresOverlap
def mkQ {n : Nat} (f : Fin n → Fin n) (h : ∀ a b, a ≤ b → f a ≤ f b) : Quantizer (Fin n) (Fin n) :=
  ⟨f, fun {a b} => h a b⟩
def dualQ {P Q : Type} [LinearOrder P] [LinearOrder Q] (q : Quantizer P Q) :
    Quantizer (OrderDual P) (OrderDual Q) := ⟨q.apply, fun {a b} h => q.monotone h⟩
def dualF {P Q : Type} [LinearOrder P] [LinearOrder Q] (f : OrderEmb P Q) :
    OrderEmb (OrderDual P) (OrderDual Q) := ⟨f.apply, fun a b => f.le_iff b a⟩
end FM12

