import Native
/-- 仅导出冻结生成器的原始报价。拍号从零计，保留最后一拍反向确认。 -/
def main (args : List String) : IO UInt32 := do
  let [m] := args | IO.eprintln "用法：--quotes 非负整数M"; return 2
  let some n := m.toNat? | IO.eprintln "界限 M 必须是非负整数"; return 2
  IO.println "tick,price"
  for (p,i) in (Reach.quotes (n+2) 8).zipIdx do
    IO.println s!"{i},{p}"
  return 0
