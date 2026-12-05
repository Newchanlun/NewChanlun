from pathlib import Path
import subprocess
root=Path(__file__).resolve().parents[1]
sha='d30836a667445adfa75ea4193db4a38af032f03f'
def fetch(p):
 return subprocess.check_output(['gh','api',f'repos/Newchanlun/NewChanlun/contents/{p}?ref={sha}','-H','Accept: application/vnd.github.raw'])
for p in ['.chanlun/definitions/zhongshu.md','rust/src/theta_v0/classifier/recursive_tower.rs','rust/src/theta_v0/classifier/center.rs',*[f'docs/chanlun/text/blog/{n:03d}-第{n}课.md' for n in [59,96,57,33,17,20,36]]]:
 (root/'refs'/Path(p).name).write_bytes(fetch(p))
remote=subprocess.check_output(['git','-C','/Users/silencehan/Projects/NewChanlun','ls-tree','-r','--name-only',sha,'formal_math/Chan/Defs']).decode().splitlines()
local=sorted(str(p.relative_to(root/'NEW4')) for p in (root/'NEW4/Chan/Defs').rglob('*') if p.is_file())
assert sorted(p.removeprefix('formal_math/') for p in remote)==local
for p in local:
 assert fetch('formal_math/'+p)==(root/'NEW4'/p).read_bytes(),p
 print('字节相同',p,flush=True)
print('文件集合完全相同',len(local))
