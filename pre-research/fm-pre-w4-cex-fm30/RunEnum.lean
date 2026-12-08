import Enum30
def main (args : List String) : IO Unit := do
  let [s] := args | throw (IO.userError "需要行号")
  let some i := s.toNat? | throw (IO.userError "需要自然数")
  FM30.run i
