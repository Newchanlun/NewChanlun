import Chan.Defs.Level.CarryNine
import Chan.Defs.Level.NoCap
import Chan.Defs.Level.SameLevel
import Chan.Proofs.CanonicalTowerBase
import ChanLab.Proved.Tower.Prefix
import ChanLabTools.SmallModel

open Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLabTools.SmallModel

/-- 独立参照实现：直接调用主线 winners 与 r.confirmed，逐步推进，遇到不唯一或未确认即停。
    不调用 confirmedWalk 或 confirmedRow。 -/
def refConfirmedRow (r : BlockRule.{0}) (k : Nat) (xs : List (Seg Nat)) : List Nat :=
  step (xs.length + 1) [] 0
where
  step : Nat → List Nat → Nat → List Nat
    | 0, _, _ => []
    | fuel + 1, past, i =>
      match winners r k xs past i with
      | [j] =>
        if r.confirmed k xs past i j then
          j :: step fuel (i :: past) j
        else
          []
      | _ => []

/-- 独立参照行走（仅用于对拍改写统计，同样直接调用 winners）。 -/
def refWalkRow (r : BlockRule.{0}) (k : Nat) (xs : List (Seg Nat)) : List Nat :=
  step (xs.length + 1) [] 0
where
  step : Nat → List Nat → Nat → List Nat
    | 0, _, _ => []
    | fuel + 1, past, i =>
      match winners r k xs past i with
      | [j] => j :: step fuel (i :: past) j
      | _ => []

structure Stats where
  seqs : Nat := 0
  mismatches : Nat := 0
  firstMismatch : Option (List Nat × List Nat × List Nat) := none
  nonEmptyConfirmedSeqs : Nat := 0
  totalCuts : Nat := 0
  totalConfirmedCuts : Nat := 0
  maxConfirmedLen : Nat := 0
  rewrittenSeqs : Nat := 0
  bothConfirmedAndRewritten : Nat := 0
  confirmedOnly : Nat := 0
  rewrittenOnly : Nat := 0
  rewrittenWithShortConfirmed : Nat := 0
  sampleConfirmedOnly : List (List Nat × List Nat × List Nat × List Nat) := []
  sampleRewrittenOnly : List (List Nat × List Nat × List Nat × List Nat) := []
  sampleBoth : List (List Nat × List Nat × List Nat × List Nat) := []

def verifyRuleAtLen (n : Nat) (ruleName : String) (r : BlockRule.{0}) : IO Unit := do
  let t0 ← IO.monoMsNow
  let ref ← IO.mkRef ({} : Stats)
  visitZigzag n fun key _ => do
    let ps := key.toList
    let xs := Chan.Proofs.CanonicalTower.prices ps
    let short := xs.dropLast
    let gotRef := refConfirmedRow r 0 xs
    let gotLab := ChanLab.Tower.confirmedRow r 0 xs
    let eq := (gotRef == gotLab)
    let w := refWalkRow r 0 xs
    let ws := refWalkRow r 0 short
    let cs := refConfirmedRow r 0 short
    let hasConf := !gotRef.isEmpty
    let rw := !(ws.isPrefixOf w)
    ref.modify fun st => { st with
      seqs := st.seqs + 1
      mismatches := st.mismatches + (if eq then 0 else 1)
      firstMismatch := if !eq && st.firstMismatch.isNone then some (ps, gotRef, gotLab) else st.firstMismatch
      nonEmptyConfirmedSeqs := st.nonEmptyConfirmedSeqs + (if hasConf then 1 else 0)
      totalCuts := st.totalCuts + w.length
      totalConfirmedCuts := st.totalConfirmedCuts + gotRef.length
      maxConfirmedLen := max st.maxConfirmedLen gotRef.length
      rewrittenSeqs := st.rewrittenSeqs + (if rw then 1 else 0)
      bothConfirmedAndRewritten := st.bothConfirmedAndRewritten + (if hasConf && rw then 1 else 0)
      confirmedOnly := st.confirmedOnly + (if hasConf && !rw then 1 else 0)
      rewrittenOnly := st.rewrittenOnly + (if !hasConf && rw then 1 else 0)
      rewrittenWithShortConfirmed := st.rewrittenWithShortConfirmed + (if rw && !cs.isEmpty then 1 else 0)
      sampleConfirmedOnly := if hasConf && !rw && st.sampleConfirmedOnly.length < 3 then (ps, ws, w, gotRef) :: st.sampleConfirmedOnly else st.sampleConfirmedOnly
      sampleRewrittenOnly := if !hasConf && rw && st.sampleRewrittenOnly.length < 3 then (ps, ws, w, gotRef) :: st.sampleRewrittenOnly else st.sampleRewrittenOnly
      sampleBoth := if hasConf && rw && st.sampleBoth.length < 3 then (ps, ws, w, gotRef) :: st.sampleBoth else st.sampleBoth
    }
  let st ← ref.get
  let t1 ← IO.monoMsNow
  IO.println s!"len={n} rule={ruleName} seqs={st.seqs} mismatches={st.mismatches} nonEmptyConfSeqs={st.nonEmptyConfirmedSeqs} cuts={st.totalCuts} confCuts={st.totalConfirmedCuts} maxConfLen={st.maxConfirmedLen} rewritten={st.rewrittenSeqs} both={st.bothConfirmedAndRewritten} confOnly={st.confirmedOnly} rwOnly={st.rewrittenOnly} rwShortConfNonEmpty={st.rewrittenWithShortConfirmed} ms={t1 - t0}"
  if st.firstMismatch.isSome then
    IO.println s!"  FIRST_MISMATCH={repr st.firstMismatch}"
  if !st.sampleConfirmedOnly.isEmpty then
    IO.println s!"  sampleConfirmedOnly={repr st.sampleConfirmedOnly}"
  if !st.sampleRewrittenOnly.isEmpty then
    IO.println s!"  sampleRewrittenOnly={repr st.sampleRewrittenOnly}"
  if !st.sampleBoth.isEmpty && ruleName == "carry" && n == 7 then
    IO.println s!"  sampleBoth={repr st.sampleBoth}"
  (← IO.getStdout).flush

def runForLen (n : Nat) : IO Unit := do
  let carry := carryNineRule CarryNineParams.default
  let nocap := noCapRule
  let same0 := sameLevelRule 0 (carryNineRule CarryNineParams.default)
  verifyRuleAtLen n "carry" carry
  verifyRuleAtLen n "nocap" nocap
  verifyRuleAtLen n "same0" same0
