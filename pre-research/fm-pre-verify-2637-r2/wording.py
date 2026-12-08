from pathlib import Path
import re
task=Path(__file__).parent
first=(task/'FIRST.md').read_text()
body=(task/'BODY.md').read_text()
oldbody=(task.parent/'fm-pre-verify-2637-r1/body.log').read_text()
source=Path('formal_math/Chan/Audit')
refs=[('Separation/Fm83Turn',492),('Separation/Fm83Windows',9),('Math/Fm83Return',36),('Math/Fm83Return',48),('Separation/Fm83Turn',25),('Math/Fm84B31',45),('Cases/Fm85AuthorCases',9)]
for k,(p,n) in enumerate(refs,1):
 part=re.search(rf'^{k}\. \*\*.*?(?=^   依据：)',first,re.M|re.S)[0]
 sentences=re.findall(r'替换(?:标题|说明)?：「(.*?)」',part)
 assert len(sentences)==(2 if k==2 else 1)
 lines=(source/(p+'.lean')).read_text().splitlines()
 for j,s in enumerate(sentences):
  assert s in lines[n-1+j*2],(s,p,n)
 print(f'{k}. \x60{p}.lean:{n}'+('、11' if k==2 else '')+'\x60：'+' '.join('「'+s+'」' for s in sentences))
for k in [8,9,10,11]:
 part=re.search(rf'^{k}\. \*\*.*?(?=^   依据：)',first,re.M|re.S)[0]
 s=re.findall('「([^」]+)」',part)[-1]
 assert body.count(s)==1,(k,s)
 assert oldbody.count(s)==0
 print(f'正文第 {k} 条命中第 {body[:body.index(s)].count(chr(10))+1} 行。')

