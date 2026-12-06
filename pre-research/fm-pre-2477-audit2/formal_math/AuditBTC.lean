import ChanExplore.Step2477.CrossCheck
open ChanExplore.Step2477.CrossCheck
def auditBTC : IO Unit := do
  for s in [:btcSegs.length] do
    let xs := btcSegs.drop s
    let towers := candParams.map (fun p => (runTowerCuts p xs).2.2)
    let a := towers[0]!
    if towers.any (· != a) then
      let b := towers[1]!
      let a0 := a.head?.getD [0]
      let b0 := b.head?.getD [0]
      let common := (a0.zip b0).takeWhile (fun (x,y) => x == y)
      IO.println s!"分歧 {s} 首层不同 {a0 != b0} 首个不同决策的绝对起点 {s+(common.getLast?.map Prod.fst).getD 0} 与C0相等列 {towers.map (· == a)}"
#eval auditBTC
