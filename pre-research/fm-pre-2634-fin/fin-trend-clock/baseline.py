"""只读校对：五份冻结件和实际导入闭包内的原库源码，不复制构建缓存。"""
from pathlib import Path
import re
import subprocess
import sys

base = 'edb63712783654382e6508f15e56f6a5d7c4f1b2'
freeze = 'a3e331fc85fbc52242243199d1e4ba11f5f797d9'
repo, cache = sys.argv[1], Path(sys.argv[2])
def show(rev, path):
    return subprocess.check_output(['git', '-C', repo, 'show', f'{rev}:{path}'])

pat = re.compile(r'^(?:(?:public|private|meta)\s+)*import\s+((?:Chan|ChanLab)\.\S+)', re.M)
parents = sorted(Path('ClockSeam').glob('*.lean'))
for f in parents:
    assert f.read_bytes() == show(freeze, 'pre-research/fm-pre-2634-fin/fin-clock-seam/' + str(f)), f
frame_base = '84346cc2a6f28bcf303aa469e7cb7d6d68546522'
assert Path('ClockFrame.lean').read_bytes() == show(frame_base,
    'pre-research/fm-pre-2634-fin/fin-confirmed-repeat/ClockFrame.lean')
print('冻结前缀接口相符:', frame_base)
todo = [m for f in [*parents,*Path('.').glob('*.lean')] for m in pat.findall(f.read_text())]
done = set()
while todo:
    m = todo.pop()
    if m in done:
        continue
    done.add(m)
    path = Path('formal_lab' if m.startswith('ChanLab.') else 'formal_math') / (m.replace('.','/')+'.lean')
    reference = show(base, path)
    assert (cache/path).read_bytes() == reference, path
    todo.extend(pat.findall(reference.decode()))
print('冻结源相符:', freeze, len(parents))
print('原库与缓存旁检出源码相符:', base, len(done))
print(*sorted(done),sep='\n')
