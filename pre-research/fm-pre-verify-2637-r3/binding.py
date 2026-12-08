import subprocess as sp
from pathlib import Path
import sys
ob='6ee0c9cdf6ba31283d94883f2830aa833cde8109'
oh='05352f98e8ecba6f5c013ce3e626a69a597daea4'
nb='f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d'
nh='69eba28b275f6512b3423a0a5cc75033322d4752'
out=Path(sys.argv[1])
def git(*args):
    p=sp.run(['git',*args],stdout=sp.PIPE,check=True)
    return p.stdout
for a,b in [(ob,oh),(ob,nb),(nb,nh)]:
    p=sp.run(['git','merge-base','--is-ancestor',a,b])
    print('ancestor',a,b,'rc',p.returncode)
for a,b,c,d in [(ob,oh,nb,nh),(ob,nb,oh,nh)]:
    opt=['diff','--raw','-z','--no-renames','--no-abbrev']
    x,y=git(*opt,a,b),git(*opt,c,d)
    Path('.git/x.raw').write_bytes(x)
    Path('.git/y.raw').write_bytes(y)
    cmp=sp.run(['cmp','.git/x.raw','.git/y.raw'])
    print('git diff rc=0,0; cmp rc=',cmp.returncode,'bytes=',len(x),len(y),'records=',x.count(b'\0')//2,y.count(b'\0')//2)
print('parents',git('show','-s','--format=%P',nh).decode().strip())
def names(a,b):
    return set(git('diff','--no-renames','--name-only','-z',a,b).decode().rstrip('\0').split('\0'))
p,u=names(nb,nh),names(ob,nb)
print('paths',len(p),len(u),'overlap',sorted(p&u))
print('upstream log',git('log','--oneline','--first-parent',ob+'..'+nb).decode())
def mods(rev):
    return {s for s in git('ls-tree','-r','--name-only',rev,'formal_math/Chan','formal_math/ChanTest').decode().splitlines() if s.endswith('.lean')}
print('module totals',[len(mods(t)) for t in [ob,oh,nb,nh]])
for tree in [ob,nb,nh]:
    files=git('ls-tree','-r','--name-only',tree,'formal_math').decode().splitlines()
    from collections import Counter
    print('lean roots',tree,Counter(s.split('/')[1] for s in files if s.endswith('.lean')))
up=mods(nb)-mods(ob)
print('upstream additions',len(up),'deleted',sorted(mods(ob)-mods(nb)))
for fname,paths in [('pr',p),('up',up)]:
    (out/(fname+'.txt')).write_text('\n'.join(sorted(paths))+'\n')
print('runner',git('rev-parse',nb+':formal_math/verification/runner/run.py').decode().strip())
git('restore','--source='+nh,'--worktree','--',*sorted(up|p))
raw=git('diff',nb,nh)
patch=sp.run(['git','patch-id','--stable'],input=raw,stdout=sp.PIPE,check=True).stdout
print('git diff rc=0, git patch-id --stable rc=0:',patch.decode().strip())
