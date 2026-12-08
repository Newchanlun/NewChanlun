from pathlib import Path
import re
out=Path(__file__).parent
def textfile(n):return (out/n).read_text()
delta=textfile('delta.log')
d=[]
for line in delta.splitlines():
 n,_,r,_=line.split(' ',3)
 for name in re.findall(r'\b(?:Chan(?:Test)?\.)[A-Za-z0-9_.]+',line):
  if not name.startswith('Chan.Audit.') and not name.startswith('ChanTest.Closeout2322Witnesses.'):continue
  d.append((n,name))
draft=re.findall(r'^\* `((?:Chan(?:Test)?\.)[A-Za-z0-9_.]+)`：',textfile('draft.log'),re.M)
assert len(draft)==len(set(draft))
src=Path('formal_math')
def find(name):
 parts=name.split('.')
 for i in range(len(parts)-1,0,-1):
  f=src.joinpath(*parts[:i]).with_suffix('.lean')
  if not f.exists():continue
  s=f.read_text().splitlines()
  t=next(j for j,line in enumerate(s) if re.match(r'^(?:public )?(?:theorem|def|abbrev) '+parts[-1]+r'(?:\W|$)',line))
  assert any(line=='namespace '+'.'.join(parts[:-1]) for line in s[:t]), name
  e=next((j for j in range(t,len(s)) if ':= by' in s[j] or ':=' in s[j] and j>t and 'let ' not in s[j]),min(t+40,len(s)-1))
  return f,t+1,'\n'.join(s[t:e+1])
 raise RuntimeError(name)
with open(out/'named.log','w') as w:
 for n,name in d:
  f,l,s=find(name)
  print(f'[{n}] {f}:{l}\n{s}\n',file=w)
for name in draft:find(name)
print('draft inventory:',len(draft),'new delta unique:',len({v for k,v in d}))
