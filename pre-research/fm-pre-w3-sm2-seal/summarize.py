from pathlib import Path
import json,re
for tac in ('rfl','decide','simp','omega','grind','aesop'):
 src=Path('formal_math/Probe'+tac+'.lean').read_text().splitlines()
 heads={i:m.group(1) for i,x in enumerate(src,1) if (m:=re.match(r'^theorem (\S+)',x))}
 bad=set()
 for x in Path('probe'+tac+'.log').read_text().splitlines():
  if not x.startswith('{'):continue
  row=json.loads(x)
  if row['severity']=='error':
   n=row['pos']['line'];bad.add(max(i for i in heads if i<=n))
 print(tac, '通过', [heads[i] for i in heads if i not in bad], '未闭合',len(bad))

