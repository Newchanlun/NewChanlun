import Clock

def main (args : List String) : IO Unit := do
  let lo := (args[0]?.bind String.toNat?).getD 0
  let hi := (args[1]?.bind String.toNat?).getD Technical.quotes.length
  Technical.Clock.scan lo hi
