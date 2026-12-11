"""从给定主线源码编译；仅复用第三方依赖，不读研究包外的项目 olean。"""
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = Path(os.environ.get('NEWCHANLUN', os.getcwd())).resolve()
gold = Path(os.environ.get('LAKE_PACKAGES', '/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0'))
lean = Path(os.environ.get('LEAN', Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean'))
base = '3e405c318cab255d489c39f8c11a07b8232dd5b7'
if subprocess.check_output(['git','-C',repo,'rev-parse','HEAD'],text=True).strip() != base:
    raise SystemExit('请将 NEWCHANLUN 指向受审基线 '+base)
if not (repo/'formal_lab').is_dir() or not (gold/'mathlib/.lake/build/lib/lean').is_dir():
    raise SystemExit('未找到 formal_lab 或 Mathlib 的 Lean 4.36.0 缓存。')
ver = subprocess.check_output([lean,'--version'], text=True).strip()
if 'version 4.36.0,' not in ver:
    raise SystemExit('需要 Lean 4.36.0，实际：'+ver)
print(base, ver, flush=True)
with tempfile.TemporaryDirectory(dir=here,prefix='rebuild-') as temporary:
    out = Path(temporary)
    env = {**os.environ, 'LEAN_PATH':os.pathsep.join(
        [str(out)]+[str(p) for p in sorted(gold.glob('*/.lake/build/lib/lean'))])}
    built = set()
    def compile_module(name):
        if name in built:
            return
        local = not name.startswith(('Chan.','ChanTest.','ChanLab.'))
        root = here/'src' if local else repo/('formal_lab' if name.startswith('ChanLab.') else 'formal_math')
        path = Path(*name.split('.'))
        src = root/path.with_suffix('.lean')
        for dep in re.findall(r'^(?:(?:private|public|meta) )*import ((?:ChanLab\.|Chan\.|ChanTest\.|Nine)[A-Za-z0-9_.]+)',src.read_text(),re.M):
            compile_module(dep)
        obj = out/path.with_suffix('.olean')
        obj.parent.mkdir(exist_ok=True,parents=True)
        print(name,flush=True)
        args = [lean,'-j1','-DautoImplicit=false','-DrelaxedAutoImplicit=false']
        if local:
            args += ['-DwarningAsError=true']
        subprocess.run(args+['-R',root,'-o',obj,src],env=env,check=True)
        built.add(name)
    for arg in sys.argv[1:] or ['NineTest']:
        compile_module(arg)
    print(f'源码重建完成：{len(built)} 个模块（本包 {sum(n.startswith("Nine") for n in built)} 个）。')
