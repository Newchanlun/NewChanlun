import Chan.Proofs.CanonicalTowerHistory

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center
open Chan.Proofs.CanonicalTower

def onPrices (ps : List Nat) := Stage.mk (prices ps) (List.range ps.length)
def t9 := onPrices ((List.range 10).map (· % 2))
def t12 := onPrices ((List.range 13).map (· % 2))
def trip := sameLevelRule 1 (sameLevelRule 0 noCapRule)
def suppressed : BlockRule.{0} where
  rank := trip.rank
  confirmed k xs past i j := (k != 0) && trip.confirmed k xs past i j

def unrestricted : BlockRule.{0} where
  rank _ xs _ i j :=
    if i+3 ≤ j && j ≤ xs.length && Center.CanSeedCenter xs i then some (j-i) else none
  confirmed _ _ _ _ _ := false

def bits : Option (List (Stage Nat × List Nat) × Stage Nat) → List (List Nat × Nat)
  | none => []
  | some (levels, top) => (levels.map (fun (s,lc) => (lc,s.items.length))) ++ [([],top.items.length)]

def confirmFirst (r : BlockRule.{0}) (p : (Stage Nat × List Nat) × Nat) :=
  r.confirmed p.2 p.1.1.items [] 0 p.1.2[1]!

#eval (realize .firstSegment t9 [[0,3,6,9],[0,9]]).map (fun (ls,t) =>
  (bits (some (ls,t)), ls.zipIdx.map (okR suppressed), ls.zipIdx.map (okV suppressed),
   suppressed.ends 2 t.items [] 0, ls.zipIdx.map (confirmFirst suppressed),
   ls.zipIdx.map (confirmFirst trip)))
#eval (realize .firstSegment t12 [[0,3,6,9,12],[0,9]]).map (fun (ls,t) =>
  (bits (some (ls,t)), ls.zipIdx.map (okR trip), ls.zipIdx.map (okV trip), trip.ends 2 t.items [] 0))
#eval ([[[0,3,6,12],[0,12]],[[0,4,8,12],[0,12]]] : List (List (List Nat))).map fun rows =>
  (realize .firstSegment t12 rows).map (fun (ls,t) =>
    (bits (some (ls,t)), ls.zipIdx.map (okV unrestricted), CarryBounded unrestricted 10 0 t12.items [] 0))
#eval (List.range 8).map fun k =>
  (realize .firstSegment (onPrices [0,1]) (List.replicate k [0,1])).map (fun p => p.1.length)

def rootItems (r : List (List Nat)) :=
  (realize .firstSegment t12 r).map (fun (_,top) => top.items)

#eval (match rootItems [[0,3,6,12],[0,12]], rootItems [[0,4,8,12],[0,12]] with
  | some a, some b => decide (a = b)
  | _, _ => false)
#eval (BlockRule.coarsen t12.items 0 12 .firstSegment).map (fun direct =>
  (rootItems [[0,3,6,12],[0,12]]).map (fun root => decide (root = [direct])))
#eval (realize .firstSegment t12 [[0,3,6,9,12],[0,9]]).map (fun (ls,top) =>
  (ls.map (fun p : Stage Nat × List Nat => p.1.raw), top.raw))

def same0 := sameLevelRule 0 noCapRule
def c9 := carryNineRule CarryNineParams.default
def same1 := sameLevelRule 1 c9
def t27 := onPrices ((List.range 28).map (· % 2))
#eval (t9.ascend .firstSegment [0,3,6,9]).map (fun (cuts,up) =>
  (DeterministicBlocks same0 0 t9.items cuts, same0.ends 1 up.items [] 0, same0.ends 0 up.items [] 0))
#eval (t27.ascend .firstSegment [0,9,18,27]).map (fun (cuts,up) =>
  (DeterministicBlocks same1 0 t27.items cuts, same1.ends 1 up.items [] 0, same1.ends 0 up.items [] 0,
   (sameLevelRule 0 c9).ends 0 up.items [] 0))

def repeatSingle : BlockRule.{0} where
  rank _ xs _ i j := if j = i+1 ∧ j ≤ xs.length then some 0 else none
  confirmed _ _ _ _ _ := false
#eval (List.range 8).map (fun k =>
  (repeatSingle.ends k (prices [0,1]) [] 0,
    DeterministicBlocks repeatSingle k (prices [0,1]) [0,1]))
