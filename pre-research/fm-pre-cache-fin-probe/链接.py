import os,subprocess,collections
from pathlib import Path
D=Path('/Volumes/AgentStorage/fm'); P=D/'lake/infra-2312-b-env-gates-2428b08ce810d112/packages'; R=Path('mathlib/.lake/build/lib/lean/Mathlib/Algebra/BigOperators/Fin.olean'); F=P/R
sources=set()
def visit(q):
 q=Path(q)
 if os.path.lexists(q):sources.add(q)
def dirs(q):
 return [p for p in q.iterdir() if p.is_dir()]
for root,ds,fs in os.walk(D):
 ds[:]=[n for n in ds if n not in {'.git','formal','packages','node_modules','target','build','pre-research-mirror-git','__pycache__','lake'}]
 if '.lake' in ds:
  visit(Path(root)/'.lake/packages');ds.remove('.lake')
for line in subprocess.check_output(['git','-C','/Users/silencehan/Projects/NewChanlun','worktree','list','--porcelain']).decode().splitlines():
 if line.startswith('worktree '):
  for base in ['','formal_math','formal_math/verification/auditor']:
   visit(Path(line[9:])/base/'.lake/packages')
stat=collections.Counter()
for q in sorted(sources):
 if q.is_symlink():stat['packages 符号链接']+=1
 if q.resolve()==P:stat['整根指向共享']+=1
 if q.is_dir():
  for pkg in dirs(P):
   target=q/pkg.name
   if target.exists() and target.resolve()==pkg:stat['包指向共享']+=1
  f=q/R
  if f.is_file() and f.samefile(F):
   stat['同一个 Fin']+=1;print('同文件',q)
print('发现 packages 路径',len(sources),'匹配计数',dict(stat))
for q in sorted(sources)[:6]:print('示例',q,'=>',q.resolve())
