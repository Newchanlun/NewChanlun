from pathlib import Path
import re
A=Path('candidate'); B=Path('base'); fs=[p for p in A.rglob('*.lean') if 'verification' not in p.parts and (not (B/p.relative_to(A)).exists() or (B/p.relative_to(A)).read_bytes()!=p.read_bytes())]
def strip(t):
 i=0; n=0; out=''
 while i<len(t):
  if t.startswith('/-',i):n+=1;i+=2
  elif n and t.startswith('-/',i): n-=1;i+=2
  elif n:i+=1
  elif t.startswith('--',i):i=t.find('\n',i);i=len(t) if i<0 else i+1;out+=' '
  else:out+=t[i];i+=1
 assert n==0
 return out
for f in fs:
 s=strip(f.read_text()); hits=re.findall(r'\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b',s); print(f, hits); assert not hits
print('文件数',len(fs))
