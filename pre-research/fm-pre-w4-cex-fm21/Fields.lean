import Fm21Witnesses
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanTest.LevelTowerWitnesses
namespace FM21Review.Fields
def p (i : Nat) (n : Nat) : Seg Nat :=
 let d := if i%2 == 0 then Dir.up else .down
 match n with
 | 0 => Seg.ofBounds d ⟨0,1,by decide⟩ ⟨4,8,by decide⟩ 1 1 (by decide) (by decide)
 | 1 => Seg.ofBounds d ⟨1,4,by decide⟩ ⟨0,0,by decide⟩ 3 1 (by decide) (by decide)
 | _ => Seg.ofBounds d ⟨0,4,by decide⟩ ⟨2,3,by decide⟩ 0 3 (by decide) (by decide)
def words : Nat → List (List Nat)
| 0 => [[]]
| n+1 => (words n).flatMap fun w => (List.range 3).map (·::w)
def subsets : List Nat → List (List Nat)
| [] => [[]]
| a::as => let s := subsets as; s++s.map (a::·)
def here (base : List (Seg Nat)) (st : Stage Nat) : Nat × Nat :=
  (st.items.length, (st.items.zipIdx.filter fun (s,i) =>
      BlockRule.coarsen base st.raw[i]! st.raw[i+1]! .firstSegment != some s).length)
def walk (base : List (Seg Nat)) : Nat → Stage Nat → Nat × Nat
| 0, st => here base st
| m+1, st =>
  ((subsets st.raw.tail).filterMap (fun rs => (st.ascend .firstSegment (0::rs)).map Prod.snd)).foldl
    (fun (ct,errs) u => let (a,b) := walk base m u; (ct+a,errs+b)) (here base st)
def runFields := Id.run do
 let mut c := 0
 let mut e := 0
 for n in List.range 6 do
  for w in words n do
   let xs := w.zipIdx.map (fun (a,i) => p i a)
   let (u,v) := walk xs 2 ⟨xs,List.range (n+1)⟩
   c := c+u
   e := e+v
 return (c,e)
#eval runFields
def dirs {r : BlockRule.{0}} (t : LevelTower r policy alternating12) :=
 t.stages?.bind fun (ls,_) => ls[1]?.map (fun q => q.1.items.map Seg.dir)
example : dirs groupedThree = some [.up,.down,.up] ∧ dirs groupedFour = some [.up,.up,.up] ∧
  (MultiAddress groupedThree.partition ⟨3,by decide⟩) = [some 1,some 0] ∧
  (MultiAddress groupedFour.partition ⟨3,by decide⟩) = [some 0,some 0] := by decide +kernel
end FM21Review.Fields
