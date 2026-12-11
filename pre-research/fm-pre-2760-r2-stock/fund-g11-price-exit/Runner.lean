import G11.Bounds

open G11

private def natural (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"需要非负整数，收到 {s}"
private def quoteArg (s : String) : Except String Quote := do
  let [x,d] := s.splitOn ":" | throw s!"报价应为 价格:分配量，收到 {s}"
  return ⟨← natural x, ← natural d⟩

private def simulate (args : List String) : Except String Receipt := do
  let owner :: permitOwner :: cap :: n :: buyL :: ask :: g :: l :: ts := args
    | throw "用法：重名 授权重名或- 本金 申买股数 买限价 买价:买深度 G 卖限价 [卖价:卖深度 ...]"
  let pos := enter unitVenue owner (← natural cap) (← natural n) (← natural buyL) (← quoteArg ask)
  let trigger ← natural g
  let limit ← natural l
  let permit : Option Permit := if permitOwner == "-" then none else
    some ⟨"sim:risk/" ++ permitOwner ++ "/1",permitOwner,trigger,limit⟩
  return execute unitVenue pos permit (← ts.mapM quoteArg)

def main (args : List String) : IO UInt32 := do
  match simulate args with
  | .error e => IO.eprintln e; return 2
  | .ok r =>
    IO.println s!"{repr (summary r)}"
    IO.println "激活后每拍：(报价, 分配量, 实成股数, 余股, 到账后现金)"
    IO.println s!"{repr (lines r)}"
    return 0
