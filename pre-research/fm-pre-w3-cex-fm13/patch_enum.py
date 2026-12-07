from pathlib import Path
p=Path("Enum.lean")
s=p.read_text().replace("readers fun r => Id.run do","readers fun r =>").replace("=> return ", "=> ")
s=s.replace("def main (args : List String) : IO Unit := do\n  let n := (args.headD \"\").toNat!\n  let (a,p,b) := match n with","def suite (n : Nat) : C := match n with")
s=s[:s.index('  IO.println')] + '''def main (args : List String) : IO Unit := do
  let ids := if args.isEmpty then (List.range 27).map (· + 1) else args.map String.toNat!
  for n in ids do
    let (a,p,b) := suite n
    IO.println s!"{n} {a} {p} {b}"
    (← IO.getStdout).flush
'''
p.write_text(s)
