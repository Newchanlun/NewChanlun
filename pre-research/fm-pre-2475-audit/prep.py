from pathlib import Path
import subprocess, shutil
R=Path(__file__).resolve().parent
repo='/Users/silencehan/Projects/NewChanlun'
ref='d30836a667445adfa75ea4193db4a38af032f03f'
def git(*args): return subprocess.check_output(['git','-C',repo,*args])
paths=git('ls-tree','-r','--name-only',ref,'formal_math').decode().splitlines()
modules={p[12:] for p in paths if p.startswith('formal_math/Chan') and p.endswith('.lean')}
sources={str(p.relative_to(R/'src')) for p in (R/'src').rglob('*.lean')}
assert len(modules)==55 and modules==sources,(modules-sources,sources-modules)
for p in sorted(modules|{'statement-lock.json','lean-toolchain','lakefile.toml','lake-manifest.json'}):
    assert (R/'src'/p).read_bytes()==git('show',ref+':formal_math/'+p),p
    print('相同',p)
for local,remote in [('038-第38课','docs/chanlun/text/blog/038-第38课'), *[(x,'.chanlun/definitions/'+x) for x in ('level_recursion','fenjie','zhongshu')]]:
    assert (R/'refs'/(local+'.md')).read_bytes()==git('show',ref+':'+remote+'.md')
    print('相同',remote)
shutil.copytree(R/'src',R/'build/swap-src')
with open(R/'swap-experiment/SWAP.diff.txt','rb') as f:
    subprocess.run(['patch',str(R/'build/swap-src/Chan/Defs/Level/Canonical.lean')],stdin=f,check=True)
