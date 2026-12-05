from pathlib import Path
import re
R=Path('../fm-pre-2476-nine/REPORT.md').read_text()
for n,nums in [(59,[56]),(96,[62]),(57,[32,42]),(33,[16]),(17,[38,762]),(20,[44,58]),(36,[30])]:
 p=next(Path('refs').glob(f'{n:03d}-*.md'));lines=p.read_text().splitlines()
 boundary=next(i for i,v in enumerate(lines,1) if '↑正文' in v)
 for i in nums:
  v=lines[i-1];x=v
  if (n,i)==(57,32):x=v[v.index('显然，这个的45、56'):]
  if (n,i)==(20,58):x=v[v.index('后ZG<'):]
  if (n,i)==(36,30):x=v[v.index('此外，组合的一个要点'):v.index('(注：')];assert x in R
  if (n,i)!=(17,762):assert x in R,(n,i)
  print(p.name, i, '界',boundary,'界前' if i<boundary else '界后','行首注',bool(re.match('[（(](娇注|注)[:：]',v)),'行内注',len(re.findall('[（(](娇注|注)[:：]',v)))
  print(v)
