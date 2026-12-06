from pathlib import Path as P
import re
s=P('scripts/Grid.lean').read_text()
for t in ['research','formal_math']:
 rows=P('logs/grid-'+t+'.log').read_text().splitlines();i=iter(rows)
 def subst(m):
  nn,vs=m.groups();j,rs,_=re.fullmatch(r'\("(.*?)", (\[.*\]), (true|false)\)',next(i)).groups();assert nn==j
  expected='['+','.join('('+x+','+y+','+['none','some .noGap','some .secondFractal'][int(k)]+')' for x,y,k in re.findall(r'\((\d+), (\d+), (\d+)\)',rs))+']'
  return f'theorem cell_{nn} : rows {vs} = {expected} := by decide +kernel'
 P('scripts/Kernel_'+t+'.lean').write_text(re.sub(r'^#eval \("(.*?)", showRows \(rows (\[.*?\])\).*$',subst,s,flags=re.M))
