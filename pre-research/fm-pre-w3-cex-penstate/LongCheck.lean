import Chan.Defs.Base.Pen
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt

def advance (seed : Nat) := (48271 * seed) % 2147483647
def pick (seed n : Nat) : List (MergedBar Nat) × Nat := Id.run do
  let mut x := seed
  let mut bars : List (MergedBar Nat) := []
  let k := 5+(x%8)
  let point := x%3 == 0
  for i in [:n] do
    let mut found := false
    for _ in [:100] do
      x := advance x
      let a := x%k
      x := advance x
      let b := if point then a else x%k
      let bar : MergedBar Nat := MergedBar.singleton ⟨min a b, max a b,
        (Nat.min_le_left _ _).trans (Nat.le_max_left _ _)⟩ i
      if bars.head?.all (fun last => decide (¬ hasInclusion last.range bar.range)) then
        bars := bar::bars
        found := true
        break
    if !found then break
  return (bars.reverse,x)

def main : IO Unit := do
  let mut seed := 20261207
  let mut total := 0
  let mut changed := 0
  for _ in [:20000] do
    seed := advance seed
    let (xs,x) := pick seed (9+seed%20)
    seed := x
    if xs.length < 4 then continue
    let pre := xs.dropLast
    for r in [oldPenRule,newPenRule,⟨0,0,false⟩,⟨4,1,true⟩] do
      for tie in [PenTiePolicy.preferEarlier,.preferLater] do
        total := total+1
        let some s := penOnlineState r pre tie | continue
        let some t := penOnlineState r xs tie | continue
        if s.phase == .forming && t.phase == .forming && s.dir != t.dir then
          IO.println s!"反向构造 {repr (xs.map fun z => (z.range.lo,z.range.hi))} {repr (s.code,t.code)} {r.minMergedSpan} {r.minRawSpan} {r.requireDisjointFractal} {tie == .preferLater}"
          return
        if s.dir != t.dir then changed := changed+1
  IO.println s!"补充检索完成：{total} 个输入配置，{changed} 次变向，未见构造直跳反向构造。"
