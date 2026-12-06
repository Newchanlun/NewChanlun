from pathlib import Path
import re,collections
a,b=Path('base'),Path('candidate')
def docs(t):
 r=[]; pat=re.compile(r'/-(?:-|!)');pos=0
 while m:=pat.search(t,pos):
  end=t.index('-/',m.end())+2
  nxt=t[end:].strip().splitlines()
  r.append((t.count('\n',0,m.start())+1,t[m.start():end],nxt[0][:150] if nxt else ''))
  pos=end
 return r
with open('logs/docstrings.txt','w') as d,open('logs/quotes.txt','w') as q:
 for p in sorted(b.rglob('*.lean')):
  rel=p.relative_to(b);old=a/rel; t=p.read_text()
  if 'verification' in rel.parts or (old.exists() and t==old.read_text()):continue
  ot=old.read_text() if old.exists() else ''; ods=docs(ot); ds=docs(t)
  count=collections.Counter(x[1] for x in ods)
  for n,doc,next_ in ds:
   if count[doc]:count[doc]-=1
   else:print(f'{rel}:{n} {next_}\n{doc}',file=d)
  quotes=lambda items:collections.Counter((l.strip(),nxt.split(' :=')[0].strip()) for _,doc,nxt in items for l in doc.splitlines() if re.search(r'\[.*?\d{1,3}:\d+\]',l))
  oq,nq=quotes(ods),quotes(ds)
  print(rel,'原引文及其紧邻声明差分',len(oq-nq),len(nq-oq),file=q)
  for row in (oq-nq): print('原',row,file=q)
  for row in (nq-oq): print('新',row,file=q)
p=b/'Chan/Proofs/RealEndpoints.lean';s=p.read_text();out=[]
for m in re.finditer(r'^(?:theorem|(?:def|structure) (?:TrueJoined|HistoryBoundContig|StageEndpointsAligned|SameDirRange|DirRangeRule)\b).*',s,re.M):
 i=m.start();stop=s.find(':= by',i)
 if s.startswith('theorem',i):x=s[i:(stop if 0<=stop<s.find('\n\n',i) else s.find('\n\n',i))].rstrip()
 else:x=s[i:s.find('\n\n',i)]
 out.append(f'{p.relative_to(b)}:{s.count(chr(10),0,i)+1}\n{x}\n')
Path('logs/theorem-statements.txt').write_text('\n'.join(out)+'\n')
