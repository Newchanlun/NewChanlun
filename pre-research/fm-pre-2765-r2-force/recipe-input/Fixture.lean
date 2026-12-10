import Chan.Proofs.ForceSpecBasics
import Chan.Audit.Separation.Fm82ThirdPoints
import Chan.Proofs.CanonicalTowerHistory
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Audit.Separation.Fm82ThirdPoints Chan.Proofs.CanonicalTower
namespace Q1
def p : List ℚ := [3,0,3,0,3,0,3,0,3,0,10,6,9,7,20,16,19,17,21,19,22,19,20,18,37/2]
def xs:=legs p
def r : BlockRule.{0}:=carryNineRule CarryNineParams.default
def b : AltSeq ℚ:=⟨xs,by decide +kernel⟩
def marks (a:Bool):List Nat := if a then [0,9,14,23] else [0,9,18,23]
def row (a:Bool):CutChain b.items.length:=⟨marks a,by cases a <;> decide,by cases a <;> decide,by cases a <;> decide⟩
def tw (a:Bool):LevelTower r .firstSegment b:=
  ⟨⟨[row a],by cases a <;> decide⟩,by cases a <;> decide,by cases a <;> decide +kernel⟩
theorem towerChecks :
 ValidDecomp (tw true)=true ∧ ValidDecomp (tw false)=true ∧
 IsLocalCanonical (tw true)=false ∧ IsLocalCanonical (tw false)=false := by decide +kernel
end Q1
