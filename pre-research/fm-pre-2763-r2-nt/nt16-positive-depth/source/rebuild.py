"""从指定 Git 对象逐个编译实际导入的 Chan/ChanLab 模块，不使用预编译的项目对象。"""
from pathlib import Path
import argparse, json, os, re, subprocess

BASE = '3e405c318cab255d489c39f8c11a07b8232dd5b7'
SOURCE = Path(__file__).resolve().parent
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument('--repo', required=True, type=Path, help='含固定基线对象的 NewChanlun checkout')
cli.add_argument('--out', required=True, type=Path, help='新建空构建目录')
cli.add_argument('--packages', required=True, type=Path, help='formal_math 的已编译 Mathlib/Lake packages 根')
cli.add_argument('--lean', type=Path, default=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean')
a = cli.parse_args()
out = a.out.resolve()
out.mkdir(parents=True)
src, obj = out/'project', out/'obj'
def git(repo, *args):
    return subprocess.check_output(['git', '-C', repo, *args])
def baseline(path):
    return git(a.repo, 'show', BASE+':'+str(path))
manifest = json.loads(baseline('formal_math/lake-manifest.json'))
libs = []
for pkg in manifest['packages']:
    pkgdir = a.packages.resolve()/pkg['name']
    assert git(pkgdir, 'rev-parse', 'HEAD').decode().strip() == pkg['rev'], pkg['name']
    lib = pkgdir/'.lake/build/lib/lean'
    if lib.is_dir(): libs.append(str(lib))
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(obj),*libs]))
imports = re.compile(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.]+)', re.M)
seen = set()
def build(m):
    if m in seen: return
    rel = Path(*m.split('.')).with_suffix('.lean')
    if m.startswith(('Chan.', 'ChanLab.', 'ChanDyn.')):
        root = src
        here = src/rel
        here.parent.mkdir(exist_ok=True, parents=True)
        area = 'formal_lab' if m.startswith('ChanLab.') else 'formal_math'
        here.write_bytes(baseline(Path(area)/rel))
    elif (SOURCE/rel).is_file():
        root = SOURCE
        here = root/rel
    else:
        return
    for dep in imports.findall(here.read_text()): build(dep)
    olean = (obj/rel).with_suffix('.olean')
    olean.parent.mkdir(parents=True, exist_ok=True)
    print('BUILD', m, flush=True)
    subprocess.run([a.lean, '-j1', *(['-DwarningAsError=true'] if m in {'DepthClock','QuotePaths','FirstEver','Geometry','Reachable','GuardContract','Path','RawCells','TickCover','TowerCover','RawFund','Clock'} else []), '-R', root,
                    '-o', olean, here], cwd=root, env=env, check=True)
    seen.add(m)
print('主线',BASE, flush=True)
version=subprocess.check_output([a.lean,'--version']).decode().strip()
print(version,flush=True)
assert 'version 4.36.0' in version,version
for root in ['FirstEver']: build(root)
print(f'完整成功：{len(seen)} 个模块。',flush=True)
