import re
from pathlib import Path
blog=next(Path("docs/chanlun/text/blog").glob("108*")).read_text().splitlines()
for f in ["F.lean","N.lean"]:
 t=Path(f).read_text()
 for i, row in enumerate(t.splitlines(),1):
  m=re.match(r'\[108:(14|36)\] (.*?)(?: -/)?$',row)
  if m: assert m[2]==blog[int(m[1])-1],(f,i)
 print(f, [t.count('[108:'+str(x)+']') for x in [14,36]])
