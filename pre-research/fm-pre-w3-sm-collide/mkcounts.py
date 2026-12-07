from pathlib import Path
p = Path(__file__).resolve().parent
s = (p/'searchbody.inc.lean').read_text()
start = s.index('structure Stats')
end = s.index('def work')
(p/'formal_math/HandCounts.lean').write_text('''import Hands
namespace HandCounts
open Chan.Defs.Signal Chan.Defs.Alt HandCases
'''+s[start:end]+'''end HandCounts
def main : IO Unit := do
  let ds := [HandCases.buyFail, HandCases.buyDone, HandCases.sellFail, HandCases.sellDone]
  let stats := ds.foldl (fun s d => HandCounts.inspect d s) {}
  IO.println s!"人工四例 {repr stats}"
''')

