import subprocess as s, shlex
from pathlib import Path
def run(args,data=None,cap=False):
 r=s.run(args,cwd='checkout',input=data,stdout=s.PIPE,check=True)
 print('$',shlex.join(args),'\n退出码',r.returncode,'；',('二进制长度 '+str(len(r.stdout)) if cap else r.stdout.decode().strip()))
 return r.stdout
def g(*args,**kwargs):return run(['git',*args],**kwargs)
a='ad715a3d36c0d04a5899b658a9c1537e0d40da26';b='b29b1f92c761b6b19f1f810e37f245396ed0459d';n='3127c854a601c4438679fd057cb1cb03290ca5a6';m='acd29594bf85431ada5fe198b5e261c01bff5556'
assert g('rev-parse','origin/pr','origin/main').decode().split()==[n,m]
g('merge-base','--is-ancestor',b,m)
assert g('rev-list','--parents','-n','1',n).decode().split()==[n,a,m]
def raw(x,y):return g('diff','--raw','-z','--no-renames','--no-abbrev',x,y,cap=True)
assert raw(m,n)==raw(b,a)
assert run(['git','patch-id','--stable'],data=g('diff',m,n,cap=True)).split()[0]==b'cc3d1b9f4f1ec4db309dbbbbc45a94c9f9469798'
assert g('merge-tree','--write-tree',a,m)==g('rev-parse',n+'^{tree}')
assert g('rev-parse',n+':formal_math')==g('rev-parse',a+':formal_math')
assert set(g('diff','--name-only',m,n).splitlines()).isdisjoint(g('diff','--name-only',b,m).splitlines())
g('diff','--exit-code',m,n,'--','formal_math/statement-lock.json')
g('log','--oneline',b+'..'+m)
assert run(['git','-C','/Volumes/AgentStorage/fm/tmp/pre-research-mirror-git','show','37856982ed4c20ac6b65a8b197c9b43055e7e4ee:pre-research/fm-pre-verify-2574-r2/核验.md'],cap=True)==Path('../fm-pre-verify-2574-r2/核验.md').read_bytes()
