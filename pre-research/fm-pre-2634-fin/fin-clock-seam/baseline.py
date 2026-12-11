"""核对本项目导入闭包的 Chan / ChanLab 缓存旁源码与指定主线。只读，无大缓存复制。"""
from pathlib import Path
from subprocess import check_output
import re
import sys

root = Path(sys.argv[1])
repo = sys.argv[2]
base = 'edb63712783654382e6508f15e56f6a5d7c4f1b2'
imports = re.compile(r'^(?:(?:public|meta|private)\s+)*import\s+((?:Chan|ChanLab)\.\S+)', re.M)
todo = []
for f in Path('ClockSeam').glob('*.lean'):
    todo.extend(imports.findall(f.read_text()))
done = set()
while todo:
    m = todo.pop()
    if m in done:
        continue
    done.add(m)
    project = 'formal_lab' if m.startswith('ChanLab.') else 'formal_math'
    f = Path(project) / (m.replace('.', '/')+'.lean')
    expected = check_output(['git', '-C', repo, 'show', f'{base}:{f}'])
    if (root/f).read_bytes() != expected:
        raise SystemExit(f'非同版源码：{f}')
    todo.extend(imports.findall(expected.decode()))
print(base, len(done), '个原仓模块源码与缓存旁检出一致')
for m in sorted(done):
    print(m)
