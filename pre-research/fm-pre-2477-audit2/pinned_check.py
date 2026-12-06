from pathlib import Path
import subprocess as s
from urllib.parse import quote
from concurrent.futures import ThreadPoolExecutor
rev='405fb24662acd41e689149b9f3dd318ab6b2e6e9'
repo='/Users/silencehan/Projects/NewChanlun'
def git(*args): return s.check_output(['git','-C',repo,*args])
paths=git('ls-tree','-r','--name-only',rev,'formal_math/').decode().splitlines()
copied=[str(p) for p in sorted(Path('formal_math').rglob('*')) if p.is_file() and not 'Step2477' in p.parts]
assert all(p in paths for p in copied)
assert set(p for p in paths if p.startswith('formal_math/Chan/'))==set(p for p in copied if p.startswith('formal_math/Chan/'))
docs=['.chanlun/definitions/zhongshu.md','formal_math/HISTORY.md']+[f'docs/chanlun/text/blog/{n:03d}-第{n}课.md' for n in [18,20,21,36]]
def check(p):
 b=s.check_output(['gh','api',f'repos/Newchanlun/NewChanlun/contents/{quote(p)}?ref={rev}','-H','Accept: application/vnd.github.raw'])
 assert b==git('show',f'{rev}:{p}'),p
 if p in copied: assert b==Path(p).read_bytes(),p
 else: (Path('pinned')/Path(p).name).write_bytes(b)
 return f'字节一致 {len(b):7d} {p}'
with ThreadPoolExecutor(3) as pool:
 for line in pool.map(check,docs+copied): print(line,flush=True)
print('主干 Chan 文件',sum(p.startswith('formal_math/Chan/') for p in copied),'全部随附既有文件',len(copied))
