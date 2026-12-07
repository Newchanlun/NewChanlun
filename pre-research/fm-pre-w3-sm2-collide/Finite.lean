import Fixtures
open W ChanTest.RhythmWitnesses Chan.Defs.Signal
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def never : StrengthJudge Nat := fun _ _ _ _ => false
def flipCode (x : Nat) : Nat := if x == 1 then 3 else if x == 3 then 1 else x
def dualOK (v : StrengthJudge Nat) : Bool :=
  ([0,14] : List Nat).all fun b =>
    (List.range 7).all fun i =>
      match ds[b+i]?, ds[b+7+i]? with
      | some d, some e => (rows d v).map flipCode == rows e v
      | _, _ => false
example : ds.length = 28 := by decide +kernel
example : counts j = [28,8,8,8,8] := by decide +kernel
example : counts never = [0,0,0,0,0] := by decide +kernel
example : dualOK j = true ∧ dualOK never = true := by decide +kernel
