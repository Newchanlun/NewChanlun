from pathlib import Path
import subprocess as s, re
repo='/Users/silencehan/Projects/NewChanlun'
base='56f70b38e3fe81603b9c17deff0d778587386483'
b=Path('../fm33-pre-2474-bridge/research'); step=Path('../fm33-pre-2474-step6/research')
g=lambda *arg: s.check_output(['git','-C',repo,*arg])
files={f.removeprefix('formal_math/') for f in g('ls-tree','-r','--name-only',base,'--','formal_math').decode().splitlines()}
core={f for f in files if f.split('/')[0] not in ('verification','sources')}
copy={str(p.relative_to(b)) for p in b.rglob('*') if '.lake' not in p.parts and p.is_file()}
assert not core-copy,core-copy
for f in sorted(core):
    assert (b/f).read_bytes()==g('show',base+':formal_math/'+f),f
    print('基线相同',f)
new={'ChanExplore/PenBridgeCore.lean','ChanExplore/PenBridgeSegLand.lean'}
for f in sorted(copy-core-new):
    assert (b/f).read_bytes()==(step/f).read_bytes(),f
    print('第六步相同',f)
print('基线',base,'主干文件',len(core),'第六步文件',len(copy-core-new),'受审新增',len(new),'排除校验目录 sources 与 verification')
for f in sorted(new):
    source=(b/f).read_text(); lines=source.splitlines()
    words=r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|partial|opaque)\b'
    hits=[(i,l) for i,l in enumerate(lines,1) if re.search(words,l)]
    print(f,'物理行数',len(lines),'九词全文件命中',hits); assert not hits

