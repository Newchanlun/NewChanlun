import subprocess as s, re
from pathlib import Path
D=Path(__file__).parent
git=lambda *a:s.check_output(['git',*a])
a='f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d'
b='9a120fdc3f69ea4256afaa41f14f261ca90f85dc'
c='75d2757babdb92235abba4a637e24f49744abb58'
d='dbb91e0dbb40e51c31210d7258e54891cb4b56ec'
h='782315a98fd0f90b1c6ae56d833aaf51a6d9dc4b'
assert git('rev-parse','HEAD').decode().strip()==h
assert git('show','-s','--format=%P',h).decode().strip()==c+' '+d
for x,y in [(a,c),(a,d),(d,h)]:git('merge-base','--is-ancestor',x,y)
print('three ancestry checks passed; merge parents',c,d)
f='formal_math/Chan/Proofs/ProxyKernelMacd.lean'
assert git('diff','--name-only',b,c).decode().splitlines()==[f]
first=(D/'first.md').read_text()
pairs=re.findall(r'原句：「([^\n]+)」\n\n替换：「([^\n]+)」',first)
assert len(pairs)==4
old=git('show',b+':'+f).decode()
for src,dst in pairs[:2]:
 assert old.count(src)==1
 old=old.replace(src,dst)
assert old.encode()==git('show',c+':'+f)==Path(f).read_bytes()
print('source exact match after the two specified substitutions')
raw=lambda x,y:git('diff','--raw','-z','--no-renames','--no-abbrev',x,y)
r=raw(a,c)
assert r==raw(d,h)
print('identical raw delta bytes:',len(r))
patch=s.check_output(['git','patch-id','--stable'],input=git('diff',d,h)).decode().split()[0]
print('patch-id',patch)
print('runner',git('rev-parse',d+':formal_math/verification/runner/run.py').decode().strip())
paths=lambda x,y:git('diff','--name-only',x,y).decode().splitlines()
pr,main=paths(d,h),paths(a,d)
assert len(pr)==7 and len(main)==15 and not set(pr)&set(main)
def mod(f):return f.removeprefix('formal_math/').removesuffix('.lean').replace('/','.')
def closure(mods):
 out=set()
 def visit(m):
  if m in out:return
  out.add(m)
  f=Path('formal_math',m.replace('.','/')+'.lean')
  if f.exists():
   for n in re.findall(r'^(?:(?:public|meta|private) +)*import +([\w.]+)',f.read_text(),re.M):visit(n)
 for m in mods:visit(m)
 return out
g1,g2=set(map(mod,pr)),set(map(mod,main))
assert not (closure(g1)&g2 or closure(g2)&g1)
def names(files):
 result=set()
 for f in files:
  ns=''
  for l in Path(f).read_text().splitlines():
   if l.startswith('namespace '): ns=l.split()[1]
   if l=='end '+ns: ns=''
   m=re.match(r'^(?:noncomputable )?(?:def|theorem|structure|abbrev) ([^ :({]+)',l)
   if m:
    assert ns and not m[1].startswith('_root_.')
    result.add(ns+'.'+m[1])
 return result
n1,n2=names(pr),names(main)
assert len(n1)==46 and not n1 & n2
print('public source declarations',len(n1),len(n2),'disjoint; no imports across groups including transitive local paths')
for rev in [d,h]:
 files=git('ls-tree','-r','--name-only',rev,'formal_math').decode().splitlines()
 modules=[p for p in files if re.match(r'formal_math/Chan(?:Test|Explore|Challenge|Dyn)?(?:/|\.lean$)',p) and p.endswith('.lean')]
 print(rev,'modules',len(modules))
for x,y in [(a,b),(d,h)]:print(git('diff','--numstat',x,y).decode())
print(git('log','--oneline',d+'..origin/main').decode(),git('diff','--name-only',d,'origin/main').decode())
