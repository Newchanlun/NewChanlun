import Chan.Proofs.CanonicalTowerHistory
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
namespace Independent
abbrev carry : BlockRule.{0} := carryNineRule .default
abbrev same0 : BlockRule.{0} := sameLevelRule 0 noCapRule
abbrev same1 : BlockRule.{0} := sameLevelRule 1 carry
def shift (r : BlockRule.{0}) (k : Nat) : BlockRule where
  rank j := r.rank (k+j)
  confirmed j := r.confirmed (k+j)
def small : BlockRule.{0} where
  rank k xs past i j := if k < 2 && j == i+1 && j ≤ xs.length then some (i+past.length) else none
  confirmed _ _ _ _ _ := false

def submarks : List Nat → List (List Nat)
| [] => [[]]
| x::xs => let ss := submarks xs; ss ++ ss.map (x :: ·)
def tries (raw : List Nat) : Nat → List (List (List Nat))
| 0 => [[]]
| k+1 => 
   [[]] ++ ((submarks raw.tail).filter (!·.isEmpty)).flatMap (fun b =>
    let row := 0::b
    (tries row k).map (row :: ·))
def check (r : BlockRule.{0}) (k : Nat) (st : Stage Nat) (rows : List (List Nat)) : Bool :=
  match realize .firstSegment st rows with
  | none => false
  | some (ls,top) =>
    ((ls.zipIdx k).all fun ((s,c),i) => DeterministicBlocks r i s.items c) &&
      (r.ends (k+ls.length) top.items [] 0).isEmpty

def group (r : BlockRule.{0}) (re : Nat → BlockRule.{0}) (inputs : List (List (Seg Nat))) :
    Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut pre := 0
  let mut tests := 0
  let mut non := 0
  let mut pos := 0
  let mut fail := 0
  for xs in inputs do
    let st : Stage Nat := ⟨xs,List.range (xs.length+1)⟩
    let orig := (tries st.raw 2).filter (check r 0 st)
    if orig.length != 1 then panic! "缺或多塔"
    for rows in orig do
      for k in List.range (rows.length+1) do
        let some (_,u) := realize .firstSegment st (rows.take k) | panic! "前缀"
        pre := pre+1
        if k>0 then pos := pos+1
        if k>0 && !(rows.drop k).isEmpty then non := non+1
        for rs in tries u.raw 2 do
          tests := tests+1
          if check (re k) 0 u rs != (rs == rows.drop k) then fail := fail+1
  return (pre,tests,pos,non,fail)

def field (i a : Nat) (f : Bool) : Seg Nat :=
  let d := if (i%2 == 0) == f then Dir.up else .down
  match a with
  | 0 => Seg.ofBounds d ⟨0,0,by decide⟩ ⟨9,9,by decide⟩ 0 0 (by decide) (by decide)
  | 1 => Seg.ofBounds d ⟨0,2,by decide⟩ ⟨1,7,by decide⟩ 2 0 (by decide) (by decide)
  | _ => Seg.ofBounds d ⟨2,2,by decide⟩ ⟨0,0,by decide⟩ 2 2 (by decide) (by decide)
def words : Nat → List (List Nat)
| 0 => [[]]
| n+1 => (words n).flatMap fun ws => (List.range 3).map (· :: ws)
def xsSmall := [[]] ++ ((List.range 4).flatMap fun n => (words (n+1)).flatMap (fun w =>
  [true,false].map (fun f => w.zipIdx.map fun (a,i) => field i a f)))
#eval group carry (fun _ => carry) xsSmall
#eval group noCapRule (fun _ => noCapRule) xsSmall
#eval group same0 (fun k => if k = 0 then same0 else silentRule) xsSmall
#eval group same1 (fun k => if k = 0 then same1 else if k = 1 then sameLevelRule 0 carry else silentRule) xsSmall
#eval group small (shift small) xsSmall

def whole (n : Nat) : Stage Nat := ⟨prices ((List.range (n+1)).map (·%2)),List.range (n+1)⟩
def restartAt (st : Stage Nat) (row : List Nat) := ((st.ascend .firstSegment row).map Prod.snd)
def checkAt (u : Option (Stage Nat)) (r : BlockRule.{0}) (k : Nat) (rows : List (List Nat)) :=
  u.any (fun st => check r k st rows)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
example : check same0 0 (whole 9) [[0,3,6,9]] = true ∧
  checkAt (restartAt (whole 9) [0,3,6,9]) same0 0 [[0,9]] = true ∧
  checkAt (restartAt (whole 9) [0,3,6,9]) silentRule 0 [] = true := by decide +kernel
example : check same1 0 (whole 27) [[0,9,18,27],[0,27]] = true ∧
  checkAt (restartAt (whole 27) [0,9,18,27]) same1 0 [] = true ∧
  checkAt (restartAt (whole 27) [0,9,18,27]) (sameLevelRule 0 carry) 0 [[0,27]] = true := by decide +kernel
end Independent
