from pathlib import Path
import re
r=Path('/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2636-r2')
review=(r/'first-review.md').read_text().split('## 阻断项与逐句替换',1)[1].split('## 第 2、3 项',1)[0]
body=(r/'body.md').read_text().splitlines()
old=Path('/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2636-r1/pr-body.log').read_text().splitlines()
for n in range(1,10):
 section=re.search(rf'^{n}\. .*?(?=^\d+\. |^### |\Z)',review,re.M|re.S)[0]
 txt=re.search(r'^   (替换|补句)：「(.*?)」$',section,re.M)
 expected=txt[2]
 if n<5:
  f,line=[('Cases/SegmentStandardizationCase.lean',16),('Math/SegmentBoundaryRefutation.lean',21),('Separation/Fm80UpperScan.lean',24),('Separation/Fm82SecondBuy.lean',100)][n-1]
  actual=(Path('formal_math/Chan/Audit')/f).read_text().splitlines()[line-1]
  assert expected in actual
  print('源码',n,f,line,expected)
 else:
  hits=[i+1 for i,s in enumerate(body) if expected in s]
  assert len(hits)==1
  original=re.search(r'^   原句：「(.*?)」$',section,re.M)
  if original:
   was=[i+1 for i,s in enumerate(old) if original[1] in s];assert len(was)==1
   assert not any(original[1] in s for s in body)
  else:was=[]
  print('正文',n,txt[1],'首轮原句行号',was,'本轮行号',hits)
