import Chan.Defs.Base.Segment

namespace FM33.Eval
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
def point (x : Int) (n : Nat) : MergedBar Int := .singleton ⟨x,x,le_rfl⟩ n
def vertex (d : Dir) (x : Int) (i : Nat) : LocalFractal Int :=
  match d with
  | .up => ⟨i,point (x+1) i, point x (i+1), point (x+1) (i+2), .bottom, by
      simp [point, MergedBar.singleton, classifyTriple, Bar.strictUp, Bar.strictDown]; split_ifs <;> first | rfl | omega⟩
  | .down => ⟨i,point (x-1) i, point x (i+1), point (x-1) (i+2), .top, by
      simp [point, MergedBar.singleton, classifyTriple, Bar.strictUp, Bar.strictDown]; split_ifs <;> first | rfl | omega⟩

def vertices (d : Dir) (i : Nat) : List Int → List (LocalFractal Int)
  | [] => []
  | x::xs => vertex d x i :: vertices d.flip (i+4) xs
def fromDir (d : Dir) (xs : List Int) : List (Pen Int) :=
  match vertices d 0 xs with
  | [] => []
  | a::as => connectPivots ⟨a,none,by simp⟩ as

def pens (xs : List Int) : List (Pen Int) := fromDir (if xs[0]! < xs[1]! then .up else .down) xs

def loyal (xs : List Int) (ps : List (Pen Int)) : Bool := Id.run do
  if ps.length + 1 != xs.length then return false
  for (p,i) in ps.zipIdx do
    let x := xs[i]!; let y := xs[i+1]!
    unless p.start.pivot.extreme == x && p.stop.pivot.extreme == y &&
      decide (p.dir = if x < y then .up else .down) &&
      p.range.lo == min x y && p.range.hi == max x y do return false
  return decide (ps.IsChain (fun p q => p.dir ≠ q.dir ∧ p.stop.pivot = q.start.pivot))

def configs : List SegRuleConfig := [.main,⟨.thirdPenBreaksFirst,.extremeVertex⟩,
   ⟨.anyThreePens,.eachTurningPoint⟩,⟨.anyThreePens,.extremeVertex⟩]
def closed (cfg : SegRuleConfig) (ps : List (Pen Int)) :=
  (segmentTrace cfg ps 0).filter fun s => s.endedBy.isSome

def summary (c : SegRuleConfig) (vs : List Int) :=
  (segmentTrace c (pens vs) 0).map fun s => (s.firstPen, s.firstPen+3+s.more.length, s.endedBy.map fun k => if k = .noGap then "N" else "F")
def pCases : List (List Int) := [[0,1,0,2,0,2,1,2,0], [0,1,0,3,2,3,0,2,1,4], [2,4,2,8,6,7,4,8,3,6,1,5,4,6]]
#eval pCases.map fun v => configs.map fun c => summary c v
end FM33.Eval
