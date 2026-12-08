"""只构建基线仓内的 Lean 导入闭包；外部依赖只读取既有缓存。"""
from pathlib import Path
import os
import re
import subprocess
import sys

build = Path(".lake/build/lib/lean").resolve()
build.mkdir(parents=True, exist_ok=True)
env = dict(os.environ)
frozen = set()
stack = set()

def run(source, output=None):
    cmd = ["lake", "env", "lean"]
    if output is not None:
        output.parent.mkdir(parents=True, exist_ok=True)
        cmd += ["-o", str(output)]
    print(f"检查：{source}", flush=True)
    subprocess.run(cmd + [str(source)], env=env, check=True)

def imports(source):
    # 本批涉及的本地源码用单行 import；删掉块注释，避免文档中的语句。
    code = re.sub(r"/-.*?-/", "", source.read_text(), flags=re.S)
    return re.findall(r"^(?:(?:public|meta) )?import ([A-Za-z][\w.]*)", code, re.M)

def prepare(mod):
    if mod in frozen:
        return
    if mod in stack:
        raise RuntimeError(f"循环导入：{mod}")
    rel = Path(*mod.split("."))
    if rel.parts[0] not in {"Chan", "ChanTest"}:
        return
    source = rel.with_suffix(".lean")
    output = build / rel.with_suffix(".olean")
    stack.add(mod)
    for dep in imports(source):
        prepare(dep)
    if not output.exists() or output.stat().st_mtime < source.stat().st_mtime:
        run(source, output)
    stack.remove(mod)
    frozen.add(mod)

for name in sys.argv[1:]:
    source = Path(name)
    for dep in imports(source):
        prepare(dep)
    run(source)
