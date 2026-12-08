import Chan.Proofs.CanonicalTowerHistory
import Chan.Proofs.CutChainBasics

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center
open Chan.Proofs.CanonicalTower

abbrev carry := carryNineRule CarryNineParams.default
abbrev same := sameLevelRule 1 carry

def cutWalk (r : BlockRule.{0}) (k : Nat) (xs : List (Seg Nat)) :
    Nat → List Nat → Nat → Option (List Nat)
  | 0, _, _ => none
  | fuel+1, past, i =>
    match winners r k xs past i with
    | [] => if (r.ends k xs past i).isEmpty then some [i] else none
    | [j] => (cutWalk r k xs fuel (i :: past) j).map (i :: ·)
    | _ => none

def unfoldTower (r : BlockRule.{0}) : Nat → Nat → Stage Nat →
    Option (List (List Nat) × List (Stage Nat))
  | 0, _, _ => none
  | fuel+1, k, s => do
    let cuts ← cutWalk r k s.items (s.items.length+2) [] 0
    match cuts with
    | [0] => some ([], [s])
    | _ =>
      let raw := cuts.map (fun i => s.raw[i]?.getD 0)
      let (_, up) ← s.ascend .firstSegment raw
      let (rows, stages) ← unfoldTower r fuel (k+1) up
      some (raw :: rows, s :: stages)

def stage (xs : List (Seg Nat)) : Stage Nat := ⟨xs, List.range (xs.length+1)⟩

def zig (ps : List Nat) : Bool :=
  let edges := ps.zip ps.tail
  edges.all (fun p => p.1 != p.2) &&
    (edges.zip edges.tail).all (fun p => (p.1.1 < p.1.2) != (p.2.1 < p.2.2))

def extend (ps : List (List Nat)) : List (List Nat) :=
  ps.flatMap (fun p => [0,1,2].filterMap (fun x => if zig (p ++ [x]) then some (p ++ [x]) else none))

def allZigs (n : Nat) : List (List Nat) :=
  match n with
  | 0 => [[], [0], [1], [2]]
  | n+1 => allZigs n ++ (Nat.iterate extend (n+1) [[0],[1],[2]])

def defaultAlt (s : Stage Nat) : Bool :=
  (s.items.zip s.items.tail).all (fun (a,b) => a.dir != b.dir)

def sameItemLists (a b : List (Stage Nat)) : Bool := decide (a.map Stage.items = b.map Stage.items)

structure Count where
  cases : Nat := 0
  rows : Nat := 0
  maxRows : Nat := 0
  validRestarts : Nat := 0
  liveRestarts : Nat := 0
  unequal : Nat := 0
  nonAlt : Nat := 0
  shiftedUnequal : Nat := 0
  absorptionFails : Nat := 0
  firstUnequal : Option (List Nat × Nat × List (List Nat) × List (List Nat)) := none
  firstNonAlt : Option (List Nat × Nat × List (List Nat)) := none
  firstAbsorption : Option (List Nat × Nat × Nat × Nat) := none
  deriving Repr

def inspect (r : BlockRule.{0}) (shiftedRule : Nat → BlockRule.{0}) (xs : List (Seg Nat))
    (label : List Nat) (c : Count) : IO Count := do
  let some (rows, stages) := unfoldTower r 12 0 (stage xs)
    | throw (IO.userError s!"运行未终止或占优不唯一：{label}")
  let mut c := { c with cases := c.cases+1, rows := c.rows+rows.length, maxRows := max c.maxRows rows.length }
  for (s,k) in stages.zipIdx do
    let suffix := rows.drop k
    if k > 0 then
      let some (fresh, sFresh) := unfoldTower r 12 0 (stage s.items)
        | throw (IO.userError s!"重起失败：{label}，层 {k}")
      let lift (rr : List (List Nat)) := rr.map (List.map (fun j => s.raw[j]?.getD 0))
      let freshRaw := lift fresh
      let same := freshRaw == suffix && sameItemLists sFresh (stages.drop k)
      let some (adjusted, sAdj) := unfoldTower (shiftedRule k) 12 0 (stage s.items)
        | throw (IO.userError s!"调整规则后重起失败：{label}，层 {k}")
      let sameAdj := lift adjusted == suffix && sameItemLists sAdj (stages.drop k)
      let nonAlt := !defaultAlt s
      c := { c with
        validRestarts := c.validRestarts+1,
        liveRestarts := c.liveRestarts+(if !suffix.isEmpty then 1 else 0),
        unequal := c.unequal+(if !same then 1 else 0),
        nonAlt := c.nonAlt+(if nonAlt then 1 else 0),
        shiftedUnequal := c.shiftedUnequal+(if !sameAdj then 1 else 0),
        firstUnequal := if !same && c.firstUnequal.isNone then some (label,k,suffix,freshRaw) else c.firstUnequal,
        firstNonAlt := if nonAlt && c.firstNonAlt.isNone then some (label,k,rows) else c.firstNonAlt }
    let present := (List.range s.items.length).map (fun i => !(r.ends k s.items [] i).isEmpty)
    for (here,i) in present.zipIdx do
      for (earlier,j) in (present.take i).zipIdx do
        if here && !earlier then
          c := { c with
            absorptionFails := c.absorptionFails+1,
            firstAbsorption := if c.firstAbsorption.isNone then some (label,k,j,i) else c.firstAbsorption }
  return c

def independent (tags : List Nat) (firstUp : Bool) : List (Seg Nat) :=
  tags.zipIdx.map fun (t,i) =>
    let (l,h) := ([(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)] : List (Nat × Nat))[t]?.getD (0,0)
    let lo := min l h
    let hi := max l h
    Seg.ofBounds (if (i%2 == 0) == firstUp then .up else .down)
      ⟨lo, hi, (min_le_left _ _).trans (le_max_left _ _)⟩ ⟨0,0,by decide⟩ hi lo
      ⟨(min_le_right _ _).trans (le_max_right _ _),le_rfl⟩
      ⟨le_rfl,(min_le_left _ _).trans (le_max_left _ _)⟩

def tags (n : Nat) : List (List Nat) :=
  match n with
  | 0 => [[]]
  | n+1 => (tags n).flatMap (fun p => (List.range 6).map (· :: p))

def randomZig (seed : Nat) (len : Nat) : List Nat := Id.run do
  let mut out := [4]
  let mut x := 4
  let mut rnd := seed
  for i in List.range len do
    rnd := (rnd*1103515245+12345) % 2147483648
    x := if i%2 == 0 then x+1+((rnd/65536) % (8-x)) else (rnd/65536) % x
    out := x :: out
  return out.reverse

def sameAdjusted (k : Nat) : BlockRule.{0} :=
  if k > 1 then silentRule else sameLevelRule (1-k) carry

def main : IO Unit := do
  let configs : List (String × BlockRule.{0} × (Nat → BlockRule.{0})) :=
    [("CarryNine 默认",carry,fun _ => carry),("SameLevel 1 CarryNine",same,sameAdjusted),
     ("SameLevel 0 NoCap",sameLevelRule 0 noCapRule,fun k => if k == 0 then sameLevelRule 0 noCapRule else silentRule),
     ("NoCap",noCapRule,fun _ => noCapRule)]
  let ps := [5,6,0,2,1]
  let x := prices ps
  let r := sameLevelRule 0 noCapRule
  IO.eprintln s!"原票 {ps} 交替={zig ps} ends={((List.range x.length).map (r.ends 0 x []))} 当前={((unfoldTower r 12 0 (stage x)).map Prod.fst)}"
  let zigInputs := allZigs 12
  let special := [[0,4,2,5,3,6,5,7,5], List.range 29 |>.map (· % 2)]
  for (name,r,shift) in configs do
    let mut quick : Count := {}
    for p in special do quick ← inspect r shift (prices p) p quick
    IO.eprintln s!"固定样本 {name}: {repr quick}"
    let mut a : Count := {}
    for p in zigInputs do a ← inspect r shift (prices p) p a
    IO.eprintln s!"共端穷举 {name}: {repr a}"
    let mut b : Count := {}
    for n in List.range 6 do
      for p in tags n do
        for d in [false,true] do b ← inspect r shift (independent p d) p b
    IO.eprintln s!"独立字段穷举 {name}: {repr b}"
    let mut c : Count := {}
    for seed in List.range 35 do
      let p := randomZig (1+seed) 36
      c ← inspect r shift (prices p) p c
    if name == "CarryNine 默认" then
      let p := (List.range 82).map (· % 2)
      c ← inspect r shift (prices p) p c
    IO.eprintln s!"长桥接样本 {name}: {repr c}"
    for p in special do
      IO.eprintln s!"指定 {name} 长度 {p.length-1}: {((unfoldTower r 12 0 (stage (prices p))).map Prod.fst)}"
