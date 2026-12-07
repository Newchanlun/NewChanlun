from pathlib import Path
import re,json,subprocess
r=Path('checkout'); b='922986af6a5e4fe707e261bd48fec89e9b8a0c7c'; h='f91b3d5849d928479d208386f020ca1337db854e'
def git(*a):return subprocess.check_output(['git','-C',r,*a],text=True)
print('HEAD',git('rev-parse','HEAD').strip(),'merge-base',git('merge-base',b,h).strip())
print(subprocess.check_output(['git','patch-id','--stable'],input=git('diff',b,h),text=True).strip())
P=Path('PR正文.md').read_text(); counts=[]
for row in git('diff','--numstat',b,h).splitlines():
 n,z,p=row.split('\t'); t=(r/p).read_text()
 a=len(re.findall(r'^theorem ',t,re.M))
 ns=re.search(r'^namespace (\S+)',t,re.M)[1]
 counts.append((int(n),a))
 assert f'| `{p}` | {n} | {a} | `{ns}` |' in P and len(t.splitlines())==int(n) and z=='0'
 assert not re.search(r'\b(sorry|admit|native_decide|axiom|sorryAx)\b',t)
 print(p,n,a)
print('合计',tuple(map(sum,zip(*counts))),'锁条目',len(json.loads((r/'formal_math/statement-lock.json').read_text())))
ds='logs/docs.txt'
for c,l in sorted(set(re.findall(r'\b(\d{3}):(\d+)\b',Path(ds).read_text()))|{('053','28')}):
 f=next((r/'docs/chanlun/text/blog').glob(c+'-*')); a=f.read_text().splitlines()
 bound=next(i+1 for i,s in enumerate(a) if '↑正文' in s)
 print(f.name,l,'正文边界',bound,a[int(l)-1])
for f in sorted(Path('materials').rglob('*.lean')):
 t=f.read_text(); print(f.name,*(len(re.findall('^'+pat,t,re.M)) for pat in ['theorem ','private theorem ','#check ','#print axioms ']))
a=Path('logs/作者读数.txt').read_text().strip()
assert a in P
print('作者原日志与正文读数逐行一致；正文最后一行',P.rstrip().splitlines()[-1])
