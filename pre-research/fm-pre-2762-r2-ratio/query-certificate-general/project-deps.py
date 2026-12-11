"""仅导出固定 Git 版本的 Chan/ChanLab import 闭包，按拓扑序编译到本研究目录。"""
import argparse
import os
from pathlib import Path
import re
import subprocess

PIN = '7d9b859143a00772453190818ad544f18107ab31'
ROOT = Path(__file__).resolve().parent

def source(repo, path):
    return subprocess.check_output(['git', '-C', str(repo), 'show', f'{PIN}:{path}'])

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('repo')
    ap.add_argument('--build', action='store_true')
    args = ap.parse_args()
    visited = set()
    ordered = []
    imports = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(Chan(?:Lab)?\.[A-Za-z0-9_.]+)\s*$', re.M)
    def visit(name):
        if name in visited:
            return
        visited.add(name)
        rel = Path(*name.split('.')).with_suffix('.lean')
        package = 'formal_lab' if name.startswith('ChanLab.') else 'formal_math'
        content = source(args.repo, str(Path(package)/rel))
        for dep in imports.findall(content.decode()):
            visit(dep)
        ordered.append((name,rel,content))
    for local in ('Decision','Edges','NativeChain','Handoff','Selected'):
        for dep in imports.findall((ROOT/f'{local}.lean').read_text()):
            visit(dep)
    for name,rel,content in ordered:
        print(name,flush=True)
        if args.build:
            native = ROOT/'build'/'project-src'
            src = native/rel
            dest = ROOT/'build'/'project'/rel.with_suffix('.olean')
            src.parent.mkdir(parents=True,exist_ok=True)
            dest.parent.mkdir(parents=True,exist_ok=True)
            src.write_bytes(content)
            subprocess.run([os.environ['LEAN_BIN'],'-j1','-R',str(native),'-o',str(dest),str(src)],
                           check=True,cwd=ROOT)
if __name__ == '__main__':
    main()
