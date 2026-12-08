import Chan.Proofs.CanonicalTowerHistory
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower
namespace Independent

def paths (n : Nat) : List (List Nat) :=
  match n with
  | 0 => [[]]
  | 1 => (List.range 4).map ([·])
  | n+2 => (paths (n+1)).flatMap fun ps =>
    (List.range 4).filterMap fun p =>
      if p = ps.head! || (ps.length ≥ 2 && ((p < ps.head!) == (ps.head! < ps[1]!)))
      then none else some (p :: ps)

def field (d : Dir) (a : Nat) : Seg Nat :=
  match a with
  | 0 => Seg.ofBounds d ⟨0,0,by decide⟩ ⟨4,4,by decide⟩ 0 0 (by decide) (by decide)
  | 1 => Seg.ofBounds d ⟨0,2,by decide⟩ ⟨1,5,by decide⟩ 2 0 (by decide) (by decide)
  | _ => Seg.ofBounds d ⟨2,2,by decide⟩ ⟨0,1,by decide⟩ 2 2 (by decide) (by decide)

def words (n : Nat) : List (List Nat) :=
  match n with
  | 0 => [[]]
  | n+1 => (words n).flatMap fun w => (List.range 3).map (· :: w)

def fieldSeq (flip : Bool) (w : List Nat) : List (Seg Nat) :=
  w.zipIdx.map fun (a,i) => field (if (i%2 == 0) == flip then .up else .down) a

abbrev carry : BlockRule.{0} := carryNineRule .default
def rules : List (String × BlockRule.{0}) := [("九段",carry),("同0",sameLevelRule 0 noCapRule),
  ("无上限",noCapRule),("同1",sameLevelRule 1 carry)]

def legalOne (r : BlockRule.{0}) (xs : List (Seg Nat)) (j : Nat) : Bool := Id.run do
  let st : Stage Nat := ⟨xs, List.range (xs.length+1)⟩
  if let some (ls,_) := realize .firstSegment st [[0,j]] then
    return ls.zipIdx.all fun ((s,cuts),k) =>
      (cuts.zip cuts.tail).zipIdx.all fun ((a,b),i) => (r.rank k s.items (cuts.take i).reverse a b).isSome
  return false

def countGroup (label : String) (samples : List (List (Seg Nat))) : IO Unit := do
  for (name,r) in rules do
    let mut empty := 0
    let mut clash := 0
    let mut interior := 0
    for xs in samples do
      let zero := (r.ends 0 xs [] 0).isEmpty
      let nonempty := (List.range xs.length).any (fun j => legalOne r xs (j+1))
      if !zero && !nonempty then throw (IO.userError "有尾却无单块合法塔")
      if zero then
        empty := empty + 1
        if nonempty then clash := clash+1
        if (List.range xs.length).any (fun i => !(r.ends 0 xs [] i).isEmpty) then interior := interior+1
    IO.println s!"{label} {name} 总数={samples.length} 空={empty} 非空合法与空规范并存={clash} 空而非零起点有尾={interior}"

def allCounts : IO Unit := do
  for n in List.range 8 do
    countGroup s!"实价{n}" (if n = 0 then [[]] else (paths (n+1)).map prices)
  for n in List.range 6 do
    countGroup s!"字段{n}" (if n = 0 then [[]] else (words n).flatMap fun w => [fieldSeq true w, fieldSeq false w])
#eval allCounts
end Independent
