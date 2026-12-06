from pathlib import Path
import json,shutil,difflib,re
R=Path.cwd()
base=json.loads(Path('base/statement-lock.json').read_text())
def locks(j):
 x=base.copy()
 for n in j['removed']: del x[n]
 for v in j['added']+j['changed']:x[v[0]]=v[-1]
 return x
def read(s):return json.loads(Path(s).read_text())
delta=lambda a,b:([n for n in sorted(a.keys()&b.keys()) if a[n]!=b[n]],sorted(a.keys()-b.keys()),sorted(b.keys()-a.keys()))
out=Path('stages');out.mkdir(exist_ok=True)
modes=['base','bridge-old','bridge-new'];prlocks=[base,locks(read('logs/bridge-old-lock.json')),locks(read('logs/bridge-new-lock.json'))]
def patch(l,r,name,keep,ol,nl):
 diff=[];files=[]; lp=Path(l);rp=Path(r)
 for p in sorted(rp.rglob('*.lean')):
  f=p.relative_to(rp)
  if not keep(str(f)):continue
  old=lp/f;a=old.read_text() if old.is_file() else '';b=p.read_text()
  if a==b:continue
  diff+=difflib.unified_diff(a.splitlines(True),b.splitlines(True),f'a/formal_math/{f}' if old.exists() else '/dev/null',f'b/formal_math/{f}');files.append(str(f))
 if ol!=nl:
  oldkeys=list(base); indent=2
  encode=lambda v:json.dumps(v,ensure_ascii=False,indent=2,sort_keys=True)+'\n'
  assert json.loads(encode(ol))==ol
  first=Path('base/statement-lock.json').read_text()
  assert first==encode(base)
  diff+=difflib.unified_diff(encode(ol).splitlines(True),encode(nl).splitlines(True),'a/formal_math/statement-lock.json','b/formal_math/statement-lock.json')
 Path(out/name).write_text(''.join(diff))
 print(name,'路径',files,'相对前一步锁 改/删/增',*[len(x) for x in delta(ol,nl)])
proof=lambda f:f.startswith(('Chan/Proofs/','ChanTest/'));defs=lambda f:f.startswith('Chan/Defs/')
patch('base','bridge-old','01-decl.patch.txt',defs,*prlocks[:2])
patch('base','bridge-old','02-proof.patch.txt',proof,prlocks[1],prlocks[1])
patch('bridge-old','bridge-new','03-decl.patch.txt',defs,*prlocks[1:])
patch('bridge-old','bridge-new','04-proof.patch.txt',proof,prlocks[2],prlocks[2])
files=['Chan/Proofs/'+x+'.lean' for x in ['InterfaceLaws','CanonicalTowerExistence','Fm10bExpandBranch']]+['ChanTest/'+x+'.lean' for x in ['Fm10bChoiceCases','Fm10bParity']]
for p in files:
 assert (Path('bridge-old')/p).read_bytes()==(Path('bridge-new')/p).read_bytes();print('两侧同源',p)
drop=set(files+['Chan/Proofs/CanonicalTowerHistory.lean','ChanTest/Fm10bPerfect.lean'])
mods={'.'.join(Path(p).with_suffix('').parts) for p in drop}
for m in ('pr1','suspended'):
 d=Path('build')/m
 l=Path(m)
 if not d.exists():
  shutil.copytree('base' if m=='pr1' else 'declonly',d)
  if m=='pr1':
   for p in ('Chan/Defs/Alt/Basic.lean','Chan/Defs/Signal/Phase.lean'):shutil.copy2(Path('bridge-old')/p,d/p)
  else:
   for p in drop:(d/p).unlink()
 if not l.exists():l.symlink_to(d)
for top in ('Chan','ChanTest','ChanChallenge','ChanExplore','ChanDyn','Chan.lean','ChanExplore.lean'):
 root=Path('base')/top
 for p in root.rglob('*.lean') if root.is_dir() else [root]:
  for dest in re.findall(r'^(?:public )?import (?:all )?([\w.]+)',p.read_text(),re.M):
   if dest in mods:
    f=p.relative_to('base').as_posix();print('依赖',f,'→',dest);assert f in drop
