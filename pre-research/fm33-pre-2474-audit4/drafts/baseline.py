from pathlib import Path
import json,re, subprocess
from urllib.parse import quote
ref='d30836a667445adfa75ea4193db4a38af032f03f'
api='repos/Newchanlun/NewChanlun/'
def gh(*args): return subprocess.check_output(['gh','api',*args])
files=json.loads(gh(api+'git/trees/'+ref+'?recursive=1'))
assert not files['truncated']
tree={i['path'] for i in files['tree'] if i['type']=='blob'}
def raw(path): return gh(api+'contents/'+quote(path)+'?ref='+ref,'-H','Accept: application/vnd.github.raw')
p=Path('NEW4')
old=Path('../fm33-pre-2474-step3/NEW4')
def inventory(root): return {f.relative_to(root) for f in root.rglob('*') if f.is_file() and '.lake' not in f.parts}
cur,prev=inventory(p),inventory(old)
assert not prev-cur
for f in prev: assert (p/f).read_bytes()==(old/f).read_bytes(),f
print('第三步文件一致',len(prev),'第四步新增',len(cur-prev),flush=True)
for f in sorted(cur-prev): print(f)
hits=[(str(f),i,m[0]) for f in cur if f.suffix=='.lean' for i,line in enumerate((p/f).read_text().splitlines(),1) for m in re.finditer(r'\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b',line)]
print('全部 Lean 源码含注释禁词',hits,flush=True); assert not hits
base='formal_math/'
names=[str(f) for f in cur if str(f).startswith('Chan/Defs/')]
assert set(base+n for n in names)=={n for n in tree if n.startswith(base+'Chan/Defs/')}
for n in sorted(names): assert raw(base+n)==(p/n).read_bytes(),n
print('远端固定提交文件全集及字节一致',len(names),flush=True)
src=Path('sources');src.mkdir(exist_ok=True)
for n in sorted(tree):
 if re.search(r'^docs/chanlun/text/blog/(062|065|067|071|077|078|079|081)-',n):
  data=raw(n)
  (src/Path(n).name).write_bytes(data)
  assert data==(Path('../fm33-pre-2474-step4/sources')/Path(n).name).read_bytes()
  print(n,flush=True)
