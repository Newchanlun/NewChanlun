import ChanLab.Proved.Signal.NT17Reversal.Tape
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base
open Chan.Defs.Order
private def point (p : ℚ) : Bar ℚ := ⟨p,p,le_rfl⟩
private def pens (quotes : List ℚ) := parsePens oldPenRule (klineNormalize ⟨.up⟩ (quotes.map point))
private def parse (quotes : List ℚ) := ((segmentBase ⟨.up⟩ oldPenRule 0 .main).build (quotes.map point)).seq.items
open ChanLab.Signal.NT17Reversal (history)
def main : IO Unit := do
  let bs := klineNormalize ⟨.up⟩ (history.map point)
  let fs := scanLocalFractals bs
  let ps := pens history
  let ts := segmentTrace .main ps 0
  IO.println s!"点 K {history.length}; 规范 K {bs.length}; 局部分型 {fs.length}; 笔 {ps.length}; trace {ts.length}; segmentBase {(parse history).length}"
  IO.println s!"笔窗: {repr (ps.map fun p => (p.source.first,p.source.last,p.start.pivot.extreme,p.stop.pivot.extreme))}"
  IO.println s!"技术段: {repr (ts.map fun s => (s.toSeg.source.first,s.toSeg.source.last,s.endedBy.isSome,s.toSeg.entry,s.toSeg.exit))}"
