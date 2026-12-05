import ChanExplore.NoCapUpperWitnesses
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.Fm10bExpandBranch ChanExplore.NoCapUpper
def countFile (fname : System.FilePath) : IO Unit := do
  let mut counts := Array.replicate 16 0
  for line in (← IO.FS.lines fname) do
    let numbers := ((line.splitOn " ").map String.toNat!)
    let d := numbers[0]!
    let w := numbers[1]!
    let ys := ((numbers.drop 2).zipIdx.map fun (v,i) =>
      let s := mkSegI (if (d+i)%2=1 then .up else .down) ((v/4 : Nat) : Int) ((v%4 : Nat) : Int) i
      {s with source := ⟨3*i, 3*i+3, by omega⟩})
    let seed := firstSeedFrom ys 0
    let dep := pullbackDep? ys (seed.getD ys.length)
    let off := noCapDepOffline? ys (seed.getD ys.length)
    let onl := noCapDepOnline? ys (seed.getD ys.length)
    let flags := [true, seed == some 0, off != dep, onl != dep, off != dep && dep.isSome, off != dep && dep.isNone, seed == some 1, seed.isNone]
    for (b,i) in flags.zipIdx do
      if b then counts := counts.modify (8*d+i) (· + w)
  IO.println s!"首向下及首向上按实际首核各八列：总数、首核为零、离线分歧、在线分歧、离线有离开、离线无离开、首核为一、无核。{counts}"
def main (args : List String) : IO Unit := countFile args.head!
