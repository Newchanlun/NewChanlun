import TwoCenters

open SectorTwoCenters Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center
namespace SectorRead

def side : Dir → String | .up => "升" | .down => "降"
def relation : RelPos → String
  | .separatedUp => "上涨延续" | .separatedDown => "下跌延续"
  | .expansionUp => "两核上移而外缘重叠，向高级别扩展"
  | .expansionDown => "两核下移而外缘重叠，向高级别扩展"
  | .coresOverlap => "核重叠"
def showOne (w : World) (name : String) (prices : List ℚ) : IO Unit := do
  let ss := parse prices
  let ps := parsePens oldPenRule (klineNormalize ⟨.up⟩ (prices.map point))
  let confirmed := nConfirmed prices
  IO.println s!"{repr w} / {name}：{prices.length} 根 K，{ps.length} 笔，{ss.length} 段（已确认前缀 {confirmed} 段）。"
  for (s,i) in ss.zipIdx do
    IO.println s!"  段 {i} {side s.dir} [{s.source.first},{s.source.last}] {s.entry}→{s.exit}，实际值域 [{s.range.lo},{s.range.hi}]"
  for hi in [ss.length,confirmed] do
    let zs := picks ss hi
    IO.println s!"  取段 [0,{hi})，账本 {zs.length} 枢：{(reading ss hi).map relation |>.getD "无恰好二枢"}"
    for z in zs do
      let starts := z.zSegs.map fun t => t.source.first
      IO.println s!"    {repr (row z)}；Z 段起拍 {starts}"

def main : IO Unit := do
  for w in [World.a, .b, .c] do
    let stamp := if w == .a then 96 else 180
    IO.println s!"关键同拍 {stamp}：P={(P w)[stamp]?}，Q={(Q w)[stamp]?}，B={(B w)[stamp]?}。"
    showOne w "P" (P w)
    showOne w "Q" (Q w)
    showOne w "B" (B w)
#eval main

end SectorRead
