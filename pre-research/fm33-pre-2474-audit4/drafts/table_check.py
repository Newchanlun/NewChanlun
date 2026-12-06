from pathlib import Path
import re
p=Path('NEW4/ChanTest')
t=(p/'Step4Table26.lean').read_text()
groups={}
for g in ['Next','Both','Cur']:
 cells=re.findall(r'^theorem gate'+g+r'_(\w+)\s*:\s*runGate'+g+r'\s+(\w+)\s+0\s*=\s*runC7\s+(\w+)\s+0\s*:= by decide \+kernel',t,re.M)
 assert len(cells)==len(set(a for a,b,c in cells))==len(set(b for a,b,c in cells))==26
 assert all(b==c for a,b,c in cells)
 groups[g]=dict((a,b) for a,b,c in cells)
assert groups['Next']==groups['Both']==groups['Cur']
base={}
for f in p.glob('Table2474*.lean'):
 for a,b,v in re.findall(r'^theorem cell_(\w+)_c7\s*:\s*runC7\s+(\w+)\s+0\s*=\s*(\[.*?\])\s*:= by decide \+kernel',f.read_text(),re.M):
  assert a not in base;base[a]=(b,v)
assert len(base)==26 and all(base[a][0]==b for a,b in groups['Next'].items())
head=t[:t.index('/-!')].replace('namespace FM33.Step4.Table26','namespace FM33.Audit4.Table')
head='import ChanTest.Step4Table26\nimport ChanExplore.ComboVariants\n'+head
out=head+'open FM33.Combo.Variants\ndef d3 (p : List (Pen ℚ)) := projRows (traceD3 p 0)\n'
for a,(b,v) in base.items():
 print(a,b,v)
 out+=f'theorem d3_{a} : d3 {b} = {v} := by decide +kernel\n'
out+='end FM33.Audit4.Table\n'
Path('drafts/D3Table.lean').write_text(out)
