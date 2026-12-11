import TO43.Quantifier
open TO43 Chan.Defs.Signal
def main (args : List String) : IO Unit := do
  for arg in args do
    let some n := arg.toNat? | throw (IO.userError "输入前缀长度（正整数）")
    unless 0 < n ∧ n ≤ tape.length do throw (IO.userError "超出行情样本范围")
    let h := tape.take n
    IO.println s!"N={n} last={h.getLast?.map (·.lo)}"
    let some d := fromBars h | IO.println "目标层尚不存在"; continue
    for up in [true,false] do
      if let some e := side? d up then
        let legs := (d.steps.extract (e.cut-2) e.cut).map (fun s =>
          (s.entry,s.exit,s.range.lo,s.range.hi,s.source.first,s.source.last))
        IO.println s!"{if up then "买" else "卖"} cut={e.cut} 原枢=[{e.key.a},{e.key.b}) 核=[{e.zd},{e.zg}]; GG={e.gg}。离开/返回段 (入,出,低,高,源始,源末)={legs}; 震荡→离开={decide (phaseAt d (e.cut-2) = some .oscillation ∧ phaseAt d e.cut = some .departure)}"
