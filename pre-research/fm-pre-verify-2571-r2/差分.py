from pathlib import Path
import re,subprocess
w=Path('checkout')
def git(*args): return subprocess.check_output(['git','-C',str(w),*args],text=True)
def paths(file):return set(Path(file).read_text().splitlines())
pr=paths('候选路径.txt');main=paths('追平路径.txt')
print('路径数及交集',len(pr),len(main),pr&main)
assert not pr&main
d={}
for p in (w/'formal_math').rglob('*.lean'):
 name='.'.join(p.relative_to(w/'formal_math').with_suffix('').parts)
 d[name]=set(re.findall(r'^\s*(?:(?:public|private|meta|public meta)\s+)?import\s+([\w.]+)',p.read_text(),re.M))
def mods(s):return {p[12:-5].replace('/','.') for p in s if p.endswith('.lean')}
def closure(s):
 t=set(s); stack=list(t)
 while stack:
  for n in d.get(stack.pop(),set())-t:
   t.add(n);stack.append(n)
 return t
p,m=mods(pr),mods(main)
assert p|m <= d.keys()
for a,b in ((p,m),(m,p)):
 overlap=closure(a)&b; print('导入闭包交集', sorted(overlap));assert not overlap
for n in sorted(p):
 print(n,sorted(d[n]),'传递导入预算', 'Chan.Proofs.PenInvariantsBudget' in closure(d[n]))
for f in sorted(pr):
 old=git('show','ba4eb31:'+f);new=git('show','3406b53:'+f)
 print(f,'文档块外字符完全一致',end=' ')
 strip=lambda s:re.sub(r'/-(?:-|!)[\s\S]*?-/', '',s)
 assert strip(new)==strip(old);print('是')
print('声明锁差分',repr(git('diff','7e2a35d','HEAD','--','formal_math/statement-lock.json')))
