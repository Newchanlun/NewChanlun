"""只生成本包导入闭包的 olean，外部依赖仅从预编译缓存读取。"""
import os
import re
import subprocess
import sys
from pathlib import Path

out = Path('.lake/build/lib/lean')
imports = re.compile(r'^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.]+)', re.M)
visited = set()

def build(mod):
    if mod in visited:
        return
    visited.add(mod)
    path = Path(*mod.split('.'))
    source = path.with_suffix('.lean')
    if path.parts[0] not in {'Chan', 'ChanTest', 'ChanDyn', 'ChanExplore', 'ChanChallenge'}:
        if not any((Path(entry) / path.with_suffix('.olean')).is_file()
                   for entry in os.environ['LEAN_PATH'].split(':')):
            raise SystemExit(f'缺预编译依赖：{mod}')
        return
    if not source.is_file():
        raise SystemExit(f'缺本包源文件：{source}')
    for dep in imports.findall(source.read_text()):
        build(dep)
    target = out / path.with_suffix('.olean')
    if target.exists():
        return
    target.parent.mkdir(parents=True, exist_ok=True)
    print(f'构建本包导入 {mod}', flush=True)
    subprocess.run(['lean', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
                    '-o', str(target), str(source)], check=True)

for target in sys.argv[1:]:
    build(target)

