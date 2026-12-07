from pathlib import Path
import re, collections, difflib
fm=Path('checkout/formal_math')
src=list(Path('sources/pen').glob('*.lean'))
dest=sorted(fm.glob('**/PenInvariants*.lean'))
def extract(p):
 s=p.read_text()
 s=re.sub(r'/\-[\s\S]*?\-/|--[^\n]*',lambda m:'\n'*m[0].count('\n'),s)
 m=list(re.finditer(r'^(?:(?:@\[[^\n]*?\]\s+)|(?:private )|(?:protected ))*(theorem|def|abbrev|structure|instance|lemma)\s+([\w\'.?]+)|^(?:namespace|end|#print|open|include|omit|variable|section|universe|import|public import)\b',s,re.M))
 for i,x in enumerate(m):
  if not x[1]: continue
  block=s[x.start():m[i+1].start() if i+1<len(m) else len(s)].strip()
  block=re.sub(r'^private ', '',block)
  yield x[2],(p.stem,s.count('\n',0,x.start())+1,block)
def norm(s):return ' '.join(s.split())
old={n:(f,l,s) for p in src for n,(f,l,s) in extract(p)}
new=collections.defaultdict(list)
report=[]
for p in dest:
 for n,(f,l,s) in extract(p):
  new[n].append(f'{f}:{l}')
  if n not in old:
   report.append((f,l,n,'新增'));continue
  o,k,t=old[n]
  eq=norm(t)==norm(s)
  report.append((f,l,n, '逐词相同' if eq else '有差异'))
  if not eq:
   print(f'\n{n}: {o}:{k} 对 {f}:{l}')
   print('\n'.join(difflib.unified_diff(t.splitlines(),s.splitlines(),n=1)))
print('研究稿移除',[(n,o[:2]) for n,o in old.items() if n not in new])
print('重复', [(n,l) for n,l in new.items() if len(l)>1])
Path('声明对账.txt').write_text('\n'.join(' '.join(map(str,i)) for i in report)+'\n')
