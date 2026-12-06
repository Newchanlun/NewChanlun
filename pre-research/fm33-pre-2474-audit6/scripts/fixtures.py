import re
from pathlib import Path as P
prev=P('../fm33-pre-2474-audit4')
src=(prev/'NEW4/ChanTest/Table2474Input.lean').read_text()
exp=dict(re.findall(r'^theorem d3_\w+ : d3 q(\w+) = (.*?) := by decide', (prev/'drafts/D3Table.lean').read_text(),re.M))
out='import Chan.Defs.Base.Segment\nimport Mathlib.Algebra.Order.Ring.Rat\nopen Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt\nnamespace AuditGrid\n'+src[src.index('def rawBarsRat'):src.index('def penSummaryRat')]
out+='def rows (vs : List ℚ) := (segmentTrace .main (pensOfRat vs) 0).map fun s => (s.firstPen,s.firstPen+3+s.more.length,s.endedBy)\n'
out+='def showRows (xs : List (Nat × Nat × Option SegTermKind)) := xs.map fun (a,b,k) => (a,b,match k with | none => 0 | some .noGap => 1 | some .secondFractal => 2)\nset_option maxRecDepth 50000\nset_option maxHeartbeats 8000000\n'
assert len(exp)==26
for k,v in exp.items():
 vs=re.search(r'^def v'+k+r'\s*: List Int := (\[.*?\])',src,re.M)[1]
 out+=f'#eval ("{k}", showRows (rows {vs}), rows {vs} == {v})\n'
P('scripts/Grid.lean').write_text(out+'end AuditGrid\n')
