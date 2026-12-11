"""从固定 Git 提交构建项目 import 闭包；已有包只读，项目输出位于 verified。"""
import json
import os
from pathlib import Path
import re
import subprocess

here = Path(__file__).resolve().parent
repo = os.environ['REPO']
lean = os.environ['LEAN_BIN']
cache = Path(os.environ['PACKAGES'])
pin = '7d9b859143a00772453190818ad544f18107ab31'
def source(path):
    return subprocess.check_output(['git','-C',repo,'show',pin+':'+str(path)])
version = subprocess.check_output([lean, '--version'],text=True).strip()
if 'version 4.36.0,' not in version:
    raise SystemExit('不匹配的工具链：'+version)
manifest = json.loads(source('formal_math/lake-manifest.json'))
for p in manifest['packages']:
    rev = subprocess.check_output(['git','-C',str(cache/p['name']),'rev-parse','HEAD'],text=True).strip()
    if rev != p['rev']:
        raise SystemExit(f"依赖版本不匹配：{p['name']} {rev} ≠ {p['rev']}")
print(version, pin, '依赖版本均与 manifest 相同', sep='\n', flush=True)
seen = set()
pattern = re.compile(r'^\s*(?:(?:public|private)\s+)?(?:meta\s+)?import\s+(Chan(?:Lab)?\.[A-Za-z0-9_.]+)\s*$',re.M)
def visit(name):
    if name in seen:
        return
    seen.add(name)
    rel = Path(*name.split('.')).with_suffix('.lean')
    code = source(Path('formal_lab' if name.startswith('ChanLab.') else 'formal_math')/rel)
    for dep in pattern.findall(code.decode()):
        visit(dep)
    root = here/'verified'/'src'
    f = root/rel
    obj = here/'verified'/'native'/rel.with_suffix('.olean')
    f.parent.mkdir(parents=True,exist_ok=True)
    obj.parent.mkdir(parents=True,exist_ok=True)
    f.write_bytes(code)
    print(name,flush=True)
    subprocess.run([lean,'-j1','-R',str(root),'-o',str(obj),str(f)],check=True)
for f in list((here/'upstream').glob('*.lean')) + [here/'Rank.lean',here/'Observe.lean']:
    for name in pattern.findall(f.read_text()):
        visit(name)

