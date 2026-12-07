import re
from pathlib import Path
def decl(p):
 s=p.read_text()
 prev=''
 while prev!=s:
  prev=s;s=re.sub(r'/\-(?:(?!/\-|\-/)[\s\S])*?\-/','',s)
 s=re.sub(r'--[^\n]*','',s)
 hits=list(re.finditer(r'^(?:(private) )?(namespace|end|def|abbrev|theorem|class|structure|inductive|instance|variable|universe|open)\b([^\n]*)',s,re.M))
 ns=[];d={}
 for i,m in enumerate(hits):
  op=m[2];tail=m[3].strip()
  if op=='namespace':ns.append(tail);continue
  if op=='end':
   if ns:ns.pop()
   continue
  if op in ('instance','open','universe','variable'):continue
  n=re.match(r"[\w.?'’]+",tail)[0]
  d['.'.join(ns+[n])]=re.sub(r'\s+',' ',s[m.start():hits[i+1].start() if i+1<len(hits) else len(s)]).strip()
 return d
A=Path('old/formal_math/Chan/Defs');B=Path('formal_math/Chan/Defs')
for p in sorted(A.rglob('*.lean')):
 a=decl(p);b=decl(B/p.relative_to(A)); print(p.relative_to(A),len(a),'缺',set(a)-set(b),'改',[n for n in a.keys()&b.keys() if a[n]!=b[n]],'增',list(b.keys()-a.keys()),'文件一致',p.read_bytes()==(B/p.relative_to(A)).read_bytes())
for p in B.glob('Level/*.lean'):
 if not (A/p.relative_to(B)).exists():print(p.name,list(decl(p)))
