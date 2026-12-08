from subprocess import check_output
from collections import Counter
import re,yaml
rx=r'(?<![a-zA-Z0-9_])\d{3}[:：]\d+(?:[,，、]\d+)*|第\s*\d+\s*课(?:正文第\s*\d+\s*行)?'
ss=[yaml.safe_load(check_output(['git','show',r+':formal_math/formalization.yaml'])) for r in ('dbb91e0d','e956ca00')]
for a,b in zip(*ss):
 for k in b:
  if a[k]==b[k] or k=='audit_status':continue
  x,y=[Counter(re.findall(rx,v or '')) for v in (a[k],b[k])]
  if x!=y:print(a['id'],k,y-x,x-y)
print('literal citation blocks',all(a['citations']==b['citations'] for a,b in zip(*ss)))
