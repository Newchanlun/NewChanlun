import ChanExplore.Leading2487.UpperAndCleanSplit
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level ChanExplore.Leading2487
namespace Audit2487
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def xs (ps : List Nat) : List (Seg Nat) := segsOfPrices ps
def row (r : BlockRule.{0}) (ps : List Nat) (cs : List (List Nat)) : Bool :=
  let s : Stage Nat := ⟨xs ps, List.range ((xs ps).length + 1)⟩
  match realize .firstSegment s cs with
  | none => false
  | some (ls,t) =>
    ls.zipIdx.all (fun ((v,lc),k) => DeterministicBlocks r k v.items lc) &&
    (r.ends ls.length t.items [] 0).isEmpty

def up (ps cs : List Nat) : List (Seg Nat) :=
  ((Stage.mk (xs ps) (List.range ((xs ps).length+1))).ascend .firstSegment cs).map
    (fun p => p.2.items) |>.getD []
def dirRanges (ss : List (Seg Nat)) := ss.map fun s => (s.dir,s.range.lo,s.range.hi)
def bn (e : EntryPolicy) (q : Bool) : BlockRule := carryNineRule ⟨.seeded,.afterNine,e,q⟩
def four := [1,0,3,2,3]
def seed3 := [0,2,1,2]
def no3 := [1,0,3,2]
def aa := ruleA0 0 noCapRule
def bb := ruleB1 0 noCapRule
def aRules : List BlockRule := [aa,ruleA1]
def bRules : List BlockRule := [bb,ruleB2 0 noCapRule,ruleB3 0 noCapRule,ruleB4]
def cRules : List BlockRule := [ruleC1a 0 noCapRule,ruleC1b 0 noCapRule,ruleC1c 0 noCapRule,ruleC1aAll,ruleC1bAll]

example : (xs four).map (fun s => (s.entry,s.exit,s.source.first,s.source.last)) =
  [(1,0,0,0),(0,3,1,1),(3,2,2,2),(2,3,3,3)] ∧
  firstSeedFrom (xs four) 0 = some 1 ∧
  aRules.all (fun r => row r four []) ∧ bRules.all (fun r => row r four [[0,4]]) ∧
  cRules.all (fun r => row r four [[0,1,4]]) ∧ opScanWindows (xs four) = [(1,4)] ∧
  opScanTagged (xs four) = [.link 0,.center 1 4] := by decide +kernel

example : (aRules ++ bRules).all (fun r => row r no3 [] && row r seed3 [[0,3]]) ∧
  [ruleC1a 0 noCapRule,ruleC1aAll].all (fun r => row r [0,1,0] [] && row r four [[0,1,4]]) ∧
  [ruleC1b 0 noCapRule,ruleC1bAll].all (fun r => row r no3 [] && row r four [[0,1,4]]) ∧
  row (ruleC1c 0 noCapRule) [] [] ∧ row (ruleC1c 0 noCapRule) [0,1] [[0,1]] ∧
  row ruleC1cAll [] [] := by decide +kernel

example : row (bn .mayIncludeFirst false) four [] ∧ row (bn .mayIncludeFirst true) four [[0,4]] ∧
  row (bn .requireEntry false) four [[0,4]] ∧ row (bn .requireEntry true) four [[0,4]] ∧
  row (bn .mayIncludeFirst false) seed3 [[0,3]] ∧ row (bn .mayIncludeFirst true) seed3 [[0,3]] ∧
  row (bn .requireEntry false) seed3 [] ∧ row (bn .requireEntry true) seed3 [] ∧
  row cleanSplitRule four [] ∧ row noCapRule four [] ∧
  (bn .mayIncludeFirst true).confirmed 0 (xs four) [] 0 4 = false ∧
  bb.confirmed 0 (xs four) [] 0 4 = true := by decide +kernel

example : let ss := altGap5.items
          let mono := xs [0,1,2,3,4]
          CanSeedCenter ss 0 = false ∧ CanSeedCenter ss 1 = false ∧ firstSeedFrom ss 0 = some 2 ∧
          (mono.zip mono.tail).all (fun (a,b) => a.zigEnd == b.zigStart) ∧
          CanSeedCenter mono 0 = false ∧ CanSeedCenter mono 1 = false ∧
          opScanWindows (xs [1,0,2,1]) = [(0,3)] ∧
          ((Center.window? (xs [1,0,2,1]) 0 3).map fun z => (z.core.lo,z.core.hi)) = some (1,1) := by decide +kernel

def seven := [1,0,3,2,3,2,3,2]
def ten := [1,0,3,2,3,2,3,2,3,2,3]
example : row bb seven [[0,4,7]] ∧ row (ruleC1b 0 noCapRule) seven [[0,1,4,7]] ∧
  (up seven [0,4,7]).map Seg.dir = [.down,.down] ∧
  (up seven [0,1,4,7]).map Seg.dir = [.down,.up,.down] ∧
  row aa ten [] ∧ row bb ten [[0,4,7,10]] ∧ row cleanSplitRule ten [[0,4,7,10]] ∧
  row (ruleC1b 0 noCapRule) ten [[0,1,4,7,10]] ∧
  cleanNineAt (xs ten) 1 = true ∧
  dirRanges (up ten [0,4,7,10]) = [(.down,0,3),(.down,2,3),(.up,2,3)] ∧
  dirRanges (up ten [0,1,4,7,10]) = [(.down,0,1),(.up,0,3),(.down,2,3),(.up,2,3)] ∧
  firstSeedFrom (up ten [0,4,7,10]) 0 = some 0 ∧
  firstSeedFrom (up ten [0,1,4,7,10]) 0 = some 1 := by decide +kernel

example : let p := [1,0,3,2,3,2,5,4,5,4,7,6,7,6,7,6,7,6,7]
          DeterministicBlocks ruleB4 0 (xs p) [0,4,8,12,15,18] ∧
          firstSeedFrom (up p [0,4,8,12,15,18]) 0 = some 2 := by decide +kernel

example : (Stage.bottom alt10323).ascend .firstSegment [1,4] |>.isSome := by decide +kernel
example : DeterministicBlocks aa 0 (xs four) [1,4] = false ∧
  row aa [0,3,2,3] [[0,3]] := by decide +kernel
example : let p := [1,0,3,2,3,0,5,4,5]
          opScanTagged (xs p) = [.link 0,.center 1 4,.link 4,.center 5 8] ∧
          dirRanges (up p [0,1,4,5,8]) = [(.down,0,1),(.up,0,3),(.down,0,3),(.up,0,5)] ∧
          CanSeedCenter (up p [0,1,4,5,8]) 0 = true ∧
          row ruleC1aAll p [[0,1,4,5,8],[0,5]] ∧ row ruleC1bAll p [[0,1,4,5,8],[0,5]] := by
  decide +kernel
example : let p := [1,0,3,2,3,0,1]
          firstSeedFrom (xs p) 0 = some 1 ∧ row bb p [[0,4]] ∧
          row noCapRule p [[0,5]] ∧ row cleanSplitRule p [[0,5]] := by decide +kernel

example : let p := [0,1,0,1,0,1,0,1,0,1]
          row aa p [[0,3,6,9]] ∧ row bb p [[0,3,6,9]] ∧
          row ruleA1 p [[0,3,6,9],[0,9]] ∧ row ruleB4 p [[0,3,6,9],[0,9]] ∧
          row (bn .mayIncludeFirst true) p [[0,9]] ∧
          row (bn .mayIncludeFirst false) p [[0,9]] := by decide +kernel
end Audit2487
