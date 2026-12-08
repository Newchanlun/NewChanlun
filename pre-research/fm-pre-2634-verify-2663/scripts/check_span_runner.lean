import ChanLabTools.SmallModel
import Chan.Proofs.CleanSplitBase
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.SymmetryBasics

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level ChanLabTools.SmallModel

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def prop0 (xs : Segs) (i : Nat) : Bool :=
  letI : Decidable (match Center.window? (xs.take (i+4)) i (i+3) with | some z => (z.departureIndex? .up (xs.take (i+4))).isSome = true | none => False) := by first | infer_instance | split <;> infer_instance
  decide (match Center.window? (xs.take (i+4)) i (i+3) with | some z => (z.departureIndex? .up (xs.take (i+4))).isSome = true | none => False)

def prop1 (xs : Segs) (i : Nat) : Bool :=
  letI : Decidable (match Center.window? (xs.take (i+4)) i (i+3) with | some z => (z.departureIndex? .down (xs.take (i+4))).isSome = true | none => False) := by first | infer_instance | split <;> infer_instance
  decide (match Center.window? (xs.take (i+4)) i (i+3) with | some z => (z.departureIndex? .down (xs.take (i+4))).isSome = true | none => False)

def prop2 (xs : Segs) (i : Nat) : Bool :=
  letI : Decidable (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .up (xs.take (i+5))).isSome = true | none => False) := by first | infer_instance | split <;> infer_instance
  decide (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .up (xs.take (i+5))).isSome = true | none => False)

def prop3 (xs : Segs) (i : Nat) : Bool :=
  letI : Decidable (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False) := by first | infer_instance | split <;> infer_instance
  decide (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)

def prop4 (xs : Segs) (i : Nat) : Bool :=
  letI : Decidable (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .up (xs.take (i+6))).isSome = true | none => False) := by first | infer_instance | split <;> infer_instance
  decide (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .up (xs.take (i+6))).isSome = true | none => False)

def prop5 (xs : Segs) (i : Nat) : Bool :=
  letI : Decidable (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False) := by first | infer_instance | split <;> infer_instance
  decide (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False)

def prop6 (xs : Segs) (i : Nat) : Bool :=
  letI : Decidable (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .up (xs.take (i+7))).isSome = true | none => False) := by first | infer_instance | split <;> infer_instance
  decide (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .up (xs.take (i+7))).isSome = true | none => False)

def prop7 (xs : Segs) (i : Nat) : Bool :=
  letI : Decidable (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False) := by first | infer_instance | split <;> infer_instance
  decide (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)


def props : Array (String × Nat × (Segs → Nat → Bool)) := #[
  ("Break3Up+0", 4, prop0), ("Break3Down+0", 4, prop1), ("Break4Up+0", 5, prop2), ("Break4Down+0", 5, prop3), ("Break5Up+0", 6, prop4), ("Break5Down+0", 6, prop5), ("BreakW7Up+0", 7, prop6), ("BreakW7Down+0", 7, prop7)
]

/-- Construct two distinct valid co-endpoint alternating continuations after prefix length `kEnd` (in segments). -/
def makeAltSuffixes (key : Array Nat) (maxP : Nat) (kEnd : Nat) : List (List Nat) :=
  let pref := key.toList.take (kEnd + 1)
  match pref.reverse with
  | pLast :: pPrev :: _ =>
    if pPrev < pLast then
      -- last seg was UP (pLast >= 1), so next must be DOWN then UP
      [pref ++ [0, maxP + 2, 0], pref ++ [pLast - 1, pLast + 1, pLast]]
    else
      -- last seg was DOWN, so next must be UP then DOWN
      [pref ++ [maxP + 2, 0, maxP + 3], pref ++ [pLast + 1, 0, pLast + 2]]
  | _ => []

def checkLength (n expected : Nat) : IO Unit := do
  let out ← IO.getStdout
  let shapesRef ← IO.mkRef (0 : Nat)
  let checksRef ← IO.mkRef (0 : Nat)
  let truncMismatch ← IO.mkRef (0 : Nat)
  let altMismatch ← IO.mkRef (0 : Nat)
  let dropMismatch ← IO.mkRef (0 : Nat)
  let firstErr ← IO.mkRef (none : Option String)
  zigzagSpace.visit n fun key _ xs => do
    shapesRef.modify (· + 1)
    let maxP := key.foldl max 0
    -- Precompute truncated & 2 valid co-endpoint alternative continuations per kEnd in 4..n
    let mut truncArr : Array Segs := Array.replicate (n + 1) []
    let mut altArr : Array (List Segs) := Array.replicate (n + 1) []
    for kEnd in [4 : n + 1] do
      truncArr := truncArr.set! kEnd (xs.take kEnd)
      let mut alts : List Segs := []
      for altKey in makeAltSuffixes key maxP kEnd do
        match zigzag? altKey with
        | none =>
          throw (IO.userError s!"Invalid constructed zigzag altKey={altKey} from key={key} kEnd={kEnd}")
        | some zAlt =>
          alts := zAlt.toAltSeq.items :: alts
      altArr := altArr.set! kEnd alts
    -- Precompute xs.drop i for valid starting indices
    let mut dropArr : Array Segs := Array.replicate n []
    for i in [:n] do
      dropArr := dropArr.set! i (xs.drop i)
    for (name, hi, fn) in props do
      if hi ≤ n then
        for i in [:n - hi + 1] do
          let kEnd := i + hi
          let vOrig := fn xs i
          let vTrunc := fn (truncArr[kEnd]!) i
          let vDrop := fn (dropArr[i]!) 0
          checksRef.modify (· + 1)
          if vOrig != vTrunc then
            truncMismatch.modify (· + 1)
            if (← firstErr.get).isNone then
              firstErr.set (some s!"TRUNC mismatch n={n} key={key} prop={name} i={i}: orig={vOrig} trunc={vTrunc}")
          if vOrig != vDrop then
            dropMismatch.modify (· + 1)
            if (← firstErr.get).isNone then
              firstErr.set (some s!"DROP mismatch n={n} key={key} prop={name} i={i}: orig={vOrig} drop={vDrop}")
          for xsAlt in altArr[kEnd]! do
            let vAlt := fn xsAlt i
            checksRef.modify (· + 1)
            if vOrig != vAlt then
              altMismatch.modify (· + 1)
              if (← firstErr.get).isNone then
                firstErr.set (some s!"ALT mismatch n={n} key={key} prop={name} i={i}: orig={vOrig} alt={vAlt}")
  let shapes ← shapesRef.get
  if shapes != expected then
    throw (IO.userError s!"Shape count mismatch at n={n}: got {shapes} expected {expected}")
  let checks ← checksRef.get
  let tm ← truncMismatch.get
  let am ← altMismatch.get
  let dm ← dropMismatch.get
  out.putStrLn s!"len={n} shapes={shapes} checks={checks} trunc_mismatch={tm} alt_mismatch={am} drop_mismatch={dm}"
  out.flush
  if tm > 0 || am > 0 || dm > 0 then
    let msg := (← firstErr.get).getD "mismatch"
    throw (IO.userError msg)

def main : IO Unit := do
  checkLength 5 562
  checkLength 6 3618
  checkLength 7 26586
  checkLength 8 219798
  IO.println "CRITERION_3_SPAN_OK"
