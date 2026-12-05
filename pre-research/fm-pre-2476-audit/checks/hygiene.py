from pathlib import Path
from collections import Counter
import re
src=[p for p in sorted(Path('NEW4').rglob('*.lean')) if '.lake' not in p.parts]+[Path('AuditAxioms.lean'),Path('verify_2476.lean')]
pat=r'\b(sorry|native_decide|axiom|unsafe|implemented_by|extern|admit)\b'
def strip(t):
 i=d=0;o=[]
 while i<len(t):
  if t[i:i+2]=='/-':d+=1;i+=2;continue
  if d and t[i:i+2]=='-/':d-=1;i+=2;continue
  if not d and t[i:i+2]=='--':i=t.find('\n',i) if '\n' in t[i:] else len(t);continue
  if not d or t[i]=='\n':o.append(t[i])
  i+=1
 return ''.join(o)
for p in src:
 t=p.read_text()
 for i,line in enumerate(t.splitlines(),1):
  if re.search(pat,line):print('文本命中',p,i,line)
 assert not re.search(pat,strip(t)),p
print('扫描文件',len(src),'代码命中 0')
a=Path('logs/all-axioms.log').read_text()
ds=re.findall(r'^公理 (\S+) (\S+) \[([^\]]*)\]',a,re.M)
assert len(ds)==a.count('公理 ') and len(ds)>500
c=Counter((m,n.startswith('_private.')) for m,n,_ in ds)
for m in sorted({m for m,_,_ in ds}): print(m,c[m,False],c[m,True])
allaxs={x.strip() for _,_,axs in ds for x in axs.split(',') if x.strip()}
assert allaxs<={'propext','Quot.sound','Classical.choice'}
print('所有项目定理常量',len(ds),'内部名',sum(n.startswith('_private.') for _,n,_ in ds),'ChanExplore',sum(m.startswith('ChanExplore.') for m,_,_ in ds),'其中内部名',sum(m.startswith('ChanExplore.') and n.startswith('_private.') for m,n,_ in ds),'公理',sorted(allaxs))
