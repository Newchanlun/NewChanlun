import Lean
import ChanLabTools.SmallModel
import Chan.Proofs.CleanSplitBase
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.SymmetryBasics

open Lean Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level ChanLabTools.SmallModel

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

-- 1. Verify exact types of backing theorems in mainline environment
#check @Chan.Proofs.InterfaceLaws.departureIndex?_mapEmb
#check @Chan.Proofs.InterfaceLaws.window?_mapEmb
#check @Chan.Proofs.InterfaceLaws.extRun_mapEmb
#check @Chan.Proofs.InterfaceLaws.take_map

-- 2. Elaborate all 8 new predicates verbatim from local.json (matching sm.py's Decidable synthesis)
def p_Break3Up (xs : Segs) (i : Nat) : Bool :=
  letI : Decidable (match Center.window? (xs.take (i+4)) i (i+3) with | some z => (z.departureIndex? .up (xs.take (i+4))).isSome = true | none => False) := by first | infer_instance | split <;> infer_instance
  decide (match Center.window? (xs.take (i+4)) i (i+3) with | some z => (z.departureIndex? .up (xs.take (i+4))).isSome = true | none => False)

def p_Break3Down (xs : Segs) (i : Nat) : Bool :=
  letI : Decidable (match Center.window? (xs.take (i+4)) i (i+3) with | some z => (z.departureIndex? .down (xs.take (i+4))).isSome = true | none => False) := by first | infer_instance | split <;> infer_instance
  decide (match Center.window? (xs.take (i+4)) i (i+3) with | some z => (z.departureIndex? .down (xs.take (i+4))).isSome = true | none => False)

def p_Break4Up (xs : Segs) (i : Nat) : Bool :=
  letI : Decidable (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .up (xs.take (i+5))).isSome = true | none => False) := by first | infer_instance | split <;> infer_instance
  decide (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .up (xs.take (i+5))).isSome = true | none => False)

def p_Break4Down (xs : Segs) (i : Nat) : Bool :=
  letI : Decidable (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False) := by first | infer_instance | split <;> infer_instance
  decide (match Center.window? (xs.take (i+5)) i (i+4) with | some z => (z.departureIndex? .down (xs.take (i+5))).isSome = true | none => False)

def p_Break5Up (xs : Segs) (i : Nat) : Bool :=
  letI : Decidable (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .up (xs.take (i+6))).isSome = true | none => False) := by first | infer_instance | split <;> infer_instance
  decide (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .up (xs.take (i+6))).isSome = true | none => False)

def p_Break5Down (xs : Segs) (i : Nat) : Bool :=
  letI : Decidable (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False) := by first | infer_instance | split <;> infer_instance
  decide (match Center.window? (xs.take (i+6)) i (i+5) with | some z => (z.departureIndex? .down (xs.take (i+6))).isSome = true | none => False)

def p_BreakW7Up (xs : Segs) (i : Nat) : Bool :=
  letI : Decidable (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .up (xs.take (i+7))).isSome = true | none => False) := by first | infer_instance | split <;> infer_instance
  decide (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .up (xs.take (i+7))).isSome = true | none => False)

def p_BreakW7Down (xs : Segs) (i : Nat) : Bool :=
  letI : Decidable (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False) := by first | infer_instance | split <;> infer_instance
  decide (match Center.window? (xs.take (i+7)) i (i + extRun (xs.take (i+7)) i) with | some z => (z.departureIndex? .down (xs.take (i+7))).isSome = true | none => False)

-- 3. Print all constants appearing in each elaborated definition body
run_cmd do
  let env ← getEnv
  for nm in [`p_Break3Up, `p_Break3Down, `p_Break4Up, `p_Break4Down,
             `p_Break5Up, `p_Break5Down, `p_BreakW7Up, `p_BreakW7Down] do
    let some info := env.find? nm | throwError s!"missing {nm}"
    let some val := info.value? | throwError s!"no value for {nm}"
    let consts := val.getUsedConstants.toList.eraseDups.mergeSort (fun a b => a.toString < b.toString)
    let chanConsts := consts.filter (fun c => c.toString.startsWith "Chan.")
    IO.println s!"{nm} chan_consts={chanConsts.map Name.toString}"
    IO.println s!"{nm} non_chan_consts={(consts.filter (fun c => !c.toString.startsWith "Chan.")).map Name.toString}"

-- 4. Prove order-preserving invariance of all 8 shapes directly from mainline theorems!
section InvarianceProof
open Chan.Defs.Path Chan.Proofs.InterfaceLaws
variable {A B : Type _} [LinearOrder A] [LinearOrder B] (f : OrderEmb A B)

theorem breakN_mapEmb (xs : List (Seg A)) (i w n : Nat) (d : Dir) :
    (match Center.window? ((xs.map (Seg.mapEmb f)).take (i + w)) i (i + n) with
      | some z => (z.departureIndex? d ((xs.map (Seg.mapEmb f)).take (i + w))).isSome = true
      | none => False) ↔
    (match Center.window? (xs.take (i + w)) i (i + n) with
      | some z => (z.departureIndex? d (xs.take (i + w))).isSome = true
      | none => False) := by
  rw [take_map, window?_mapEmb]
  cases Center.window? (xs.take (i + w)) i (i + n) with
  | none => rfl
  | some z =>
    simp only [Option.map_some, departureIndex?_mapEmb]

theorem breakW_mapEmb (xs : List (Seg A)) (i w : Nat) (d : Dir) :
    (match Center.window? ((xs.map (Seg.mapEmb f)).take (i + w)) i (i + extRun ((xs.map (Seg.mapEmb f)).take (i + w)) i) with
      | some z => (z.departureIndex? d ((xs.map (Seg.mapEmb f)).take (i + w))).isSome = true
      | none => False) ↔
    (match Center.window? (xs.take (i + w)) i (i + extRun (xs.take (i + w)) i) with
      | some z => (z.departureIndex? d (xs.take (i + w))).isSome = true
      | none => False) := by
  rw [take_map, extRun_mapEmb, window?_mapEmb]
  cases Center.window? (xs.take (i + w)) i (i + extRun (xs.take (i + w)) i) with
  | none => rfl
  | some z =>
    simp only [Option.map_some, departureIndex?_mapEmb]

end InvarianceProof
