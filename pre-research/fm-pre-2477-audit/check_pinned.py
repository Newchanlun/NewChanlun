import subprocess as s
from pathlib import Path
from urllib.parse import quote
commit='d30836a667445adfa75ea4193db4a38af032f03f'
repo='/Users/silencehan/Projects/NewChanlun'
def git(*args):return s.check_output(['git','-C',repo,*args])
paths=git('ls-tree','-r','-z','--name-only',commit,'formal_math/Chan/Defs','formal_math/Chan/Proofs').decode().strip('\0').split('\0')
assert {p.removeprefix('formal_math/') for p in paths}=={str(p.relative_to('NEW4')) for p in Path('NEW4/Chan').rglob('*') if p.is_file()}
for p in paths:
 b=s.check_output(['gh','api',f'repos/Newchanlun/NewChanlun/contents/{quote(p)}?ref={commit}','-H','Accept: application/vnd.github.raw'])
 a=Path('NEW4',p.removeprefix('formal_math/')).read_bytes()
 assert b==a==git('show',commit+':'+p),p
 print('字节相同',p,len(a),flush=True)
