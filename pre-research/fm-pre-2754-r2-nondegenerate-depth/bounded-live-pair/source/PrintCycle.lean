import Bound92
open R2.Bounded.Case92
def main : IO Unit := do
  IO.println "observation,price"
  for i in List.range 882 do
    IO.println s!"{i+1},{quote i}"
