import ChanLab.Proved.Fin.Xidx.FixedWeights

/-! 从固定甲例原带读任意多个有理权重；输出列与科研冻件的 official.tsv 同口径。 -/
open Chan.Defs.Alt Chan.Defs.Order ChanLab.Fin.Xidx ChanLab.Fin.Xidx.FixedWeights

private def centerText (z : CenterId) : String :=
  let spans := z.spans.map fun (dir, a, b) => (if dir == .up then "+" else "-") ++ s!"{a}:{b}"
  s!"{z.start}:{z.stop}@{String.intercalate "," spans}"

private def branchText : RelPos → String
  | .separatedUp => "U" | .separatedDown => "D" | .expansionUp => "E+"
  | .expansionDown => "E-" | .coresOverlap => "O"

def main (args : List String) : IO Unit := do
  if args == ["--raw"] then
    for ((p,q),i) in ((P .a).zip (Q .a)).zipIdx do IO.println s!"{i}\t{p}\t{q}"
    return
  if args.isEmpty then throw (IO.userError "请给出权重，如 1/2 3/5 19/25；--raw 列出原股报价。")
  for arg in args do
    let [ns,ds] := arg.splitOn "/" | throw (IO.userError s!"权重须写为分子/分母：{arg}")
    let some n := ns.toNat? | throw (IO.userError s!"分子不是自然数：{arg}")
    let some d := ds.toNat? | throw (IO.userError s!"分母不是自然数：{arg}")
    unless 0 < n && n < d do throw (IO.userError s!"权重须严格在 0 与 1 之间：{arg}")
    let w := (n : ℚ) / d
    let (cs, r) := read w
    let out := match cs, r with
      | [a,b], some rel => String.intercalate "|" [centerText a, centerText b, branchText rel]
      | zs, _ => s!"count={zs.length}"
    IO.println s!"{w}\t{out}"
