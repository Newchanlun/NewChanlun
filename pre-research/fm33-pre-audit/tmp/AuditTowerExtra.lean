import Chan.Defs.Alt.Zigzag
import Chan.Defs.Level.CarryNine
import Chan.Defs.Level.NoCap
import Chan.Defs.Level.SameLevel
import ChanExplore.Oracle

namespace AuditTower
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Oracle

def copyOfExpandB {P : Type _} [LinearOrder P] (xs : List (Seg P)) (seed : Nat)
    (requireThird : Bool) : Option (Nat × Bool) := do
  let z ← Center.window? xs seed (seed + extRun xs seed)
  let next ← xs[z.stop]?
  if decide (z.extendsWith next) then none else
    let start := z.stop - 1
    ((List.range (xs.length - start)).map (start + ·)).findSome? fun k => do
      let leave ← xs[k]?
      let back ← xs[k+1]?
      let (crosses, gap) := match back.dir.flip with
        | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
        | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))
      let third := z.thirdAt back.dir.flip xs k
      let cutEnd := if gap then k else k + 1
      if third then some (cutEnd, hasExpansionAfter xs z k)
      else if !requireThird && decide (k ≤ z.stop) && decide (z.start + 3 ≤ k) &&
          crosses && hasExpansionAfter xs z k then
        some (cutEnd, true)
      else none

theorem new4_eq_expandB :
    @Chan.Defs.Level.firstBreakOrExpand? = @copyOfExpandB := rfl
#print axioms new4_eq_expandB

def mkSegs (ps : List Nat) : List (Seg Nat) :=
  (ps.zip ps.tail).zipIdx.map fun ((a,b),i) =>
    ⟨if a<b then .up else .down, ⟨min a b, max a b, (min_le_left _ _).trans (le_max_left _ _)⟩, ⟨i, i+1, by omega⟩⟩

def isZigzag (ps : List Nat) : Bool :=
  let xs := mkSegs ps
  decide (xs.IsChain (fun a b => a.dir ≠ b.dir)) &&
    (xs.zip xs.tail).all (fun p => decide (p.1.zigEnd = p.2.zigStart))

theorem bS_zigzag : isZigzag [1,0,3,2,3] = true := by decide
theorem bC_zigzag : isZigzag [0,2,0,3,2,3,0,1] = true := by decide
theorem bN_zigzag : isZigzag [0,1,0,3,2,3,0,1] = true := by decide
#print axioms bS_zigzag
#print axioms bC_zigzag
#print axioms bN_zigzag

-- Check if firstBreakOrExpand?'s .viaThird branch can return hasExp=true with opposite-side expansion!
def thirdOppExp : List (Seg Nat) :=
  [ ⟨.up,   ⟨0, 4, by decide⟩, ⟨0,1,by decide⟩⟩,
    ⟨.down, ⟨2, 2, by decide⟩, ⟨1,2,by decide⟩⟩,
    ⟨.up,   ⟨2, 2, by decide⟩, ⟨2,3,by decide⟩⟩,
    ⟨.up,   ⟨3, 4, by decide⟩, ⟨3,4,by decide⟩⟩,
    ⟨.down, ⟨3, 4, by decide⟩, ⟨4,5,by decide⟩⟩,
    ⟨.up,   ⟨1, 1, by decide⟩, ⟨5,6,by decide⟩⟩,
    ⟨.down, ⟨1, 1, by decide⟩, ⟨6,7,by decide⟩⟩,
    ⟨.up,   ⟨1, 1, by decide⟩, ⟨7,8,by decide⟩⟩ ]

-- Check if firstBreakOrExpand?'s .viaThird branch can return hasExp=true while skipping [k,k+3) when k=z.stop!
def thirdSkipMid : List (Seg Nat) :=
  [ ⟨.up,   ⟨0, 4, by decide⟩, ⟨0,1,by decide⟩⟩,
    ⟨.down, ⟨2, 2, by decide⟩, ⟨1,2,by decide⟩⟩,
    ⟨.up,   ⟨2, 2, by decide⟩, ⟨2,3,by decide⟩⟩,
    ⟨.up,   ⟨3, 4, by decide⟩, ⟨3,4,by decide⟩⟩, -- k=3=z.stop, gap leavesUp; [3,6) seeds core [3,3]!
    ⟨.down, ⟨3, 4, by decide⟩, ⟨4,5,by decide⟩⟩, -- k+1=4: back .down, leavesUp -> thirdBuyAt k=3!
    ⟨.up,   ⟨3, 3, by decide⟩, ⟨5,6,by decide⟩⟩, -- segs 3,4,5 overlap at 3 -> window? [3,6) isSome!
    ⟨.down, ⟨0, 0, by decide⟩, ⟨6,7,by decide⟩⟩, -- breaks [4,7)
    ⟨.up,   ⟨3, 3, by decide⟩, ⟨7,8,by decide⟩⟩,
    ⟨.down, ⟨3, 3, by decide⟩, ⟨8,9,by decide⟩⟩,
    ⟨.up,   ⟨3, 3, by decide⟩, ⟨9,10,by decide⟩⟩ ]

def genPolys : Nat → List (List Nat)
  | 0 => [0,1,2,3,4].map ([·])
  | n+1 => (genPolys n).flatMap fun ys =>
    ([0,1,2,3,4] : List Nat).filterMap fun x =>
      if x ≠ ys[0]! ∧ (ys.length = 1 ∨ ((x < ys[0]!) ≠ (ys[0]! < ys[1]!)))
      then some (x :: ys) else none

def runAudit : IO Unit := do
  -- Check thirdOppExp
  let z? := Center.window? thirdOppExp 0 (0 + extRun thirdOppExp 0)
  let rT := firstBreakOrExpand? thirdOppExp 0 true
  let rF := firstBreakOrExpand? thirdOppExp 0 false
  IO.println s!"[AUDIT-THIRD-OPP] extRun={extRun thirdOppExp 0} firstSeedFrom(4)={firstSeedFrom thirdOppExp 4} r(reqThird=true)={rT} r(reqThird=false)={rF}"
  match z?, firstSeedFrom thirdOppExp 4 with
  | some z, some m =>
    match Center.window? thirdOppExp m (m+3) with
    | some w => IO.println s!"  z.core=[{z.core.lo},{z.core.hi}] z.zZone.hull=[{z.zZone.hull.lo},{z.zZone.hull.hi}] w.core=[{w.core.lo},{w.core.hi}] isExpansionDown={relPos z.zZone w.zZone == .expansionDown} thirdAtUp3={z.thirdAt .up thirdOppExp 3}"
    | none => pure ()
  | _, _ => pure ()
  -- Check thirdSkipMid
  let rT2 := firstBreakOrExpand? thirdSkipMid 0 true
  IO.println s!"[AUDIT-THIRD-SKIP] extRun={extRun thirdSkipMid 0} win36={(Center.window? thirdSkipMid 3 6).isSome} firstSeedFrom(4)={firstSeedFrom thirdSkipMid 4} r(reqThird=true)={rT2}"
  -- Independent Lean-native Z4 check on lengths 3..7 (17,878 polylines!)
  let carry := carryNineRule CarryNineParams.default
  let sl0 := sameLevelRule 0 carry
  let mut tot := 0
  let mut failC := 0; let mut tieC := 0
  let mut failN := 0; let mut tieN := 0
  let mut failS := 0; let mut tieS := 0
  for len in [3:8] do
    let mut lTot := 0; let mut lFC := 0; let mut lFN := 0; let mut lFS := 0
    for ps in genPolys len do
      tot := tot + 1; lTot := lTot + 1
      let xs := mkSegs ps
      let s : Stage Nat := ⟨xs, List.range (xs.length + 1)⟩
      let resC := (checkTower carry 0 s (xs.length + 1)).head!
      let resN := (checkTower noCapRule 0 s (xs.length + 1)).head!
      let resS := (checkTower sl0 0 s (xs.length + 1)).head!
      if resC == 1 then tieC := tieC + 1 else if resC != 0 then failC := failC + 1; lFC := lFC + 1
      if resN == 1 then tieN := tieN + 1 else if resN != 0 then failN := failN + 1; lFN := lFN + 1
      if resS == 1 then tieS := tieS + 1 else if resS != 0 then failS := failS + 1; lFS := lFS + 1
    IO.println s!"[AUDIT-LEAN-Z4 len={len}] cnt={lTot} failC={lFC} failN={lFN} failS0={lFS}"
  IO.println s!"[AUDIT-LEAN-Z4 len 3..7] total={tot} C(fail={failC},tie={tieC}) N(fail={failN},tie={tieN}) S0(fail={failS},tie={tieS})"

#eval runAudit
end AuditTower
