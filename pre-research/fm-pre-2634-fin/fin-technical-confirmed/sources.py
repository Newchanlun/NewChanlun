"""只读比对正式导入源码及冻结的研究模块；不写缓存。"""
import re
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
repo, cache = map(Path, sys.argv[1:])
baseline = "edb63712783654382e6508f15e56f6a5d7c4f1b2"
previous = "9ff3a7f83c7b7cf6fbc879d6a402b5efde672c7d"

def git(rev, path):
    return subprocess.check_output(["git", "-C", repo, "show", f"{rev}:{path}"])

imports = re.compile(rb"^(?:(?:public|private|meta)\s+)*import\s+((?:ChanLab|Chan)\.\S+)", re.M)
pending = []
for file in root.glob("*.lean"):
    pending.extend(imports.findall(file.read_bytes()))
frozen = root / "frozen"
for file in sorted(frozen.rglob("*.lean")):
    path = file.relative_to(frozen)
    content = git(previous, f"pre-research/fm-pre-2634-fin/fin-confirmed-tick/{path}")
    if content != file.read_bytes():
        raise ValueError(path)
    pending.extend(imports.findall(content))
visited = set()
while pending:
    m = pending.pop().decode()
    if m in visited:
        continue
    visited.add(m)
    package = "formal_lab" if m.startswith("ChanLab.") else "formal_math"
    path = Path(package) / (m.replace(".", "/") + ".lean")
    content = git(baseline, path)
    if content != (cache / path).read_bytes():
        raise ValueError(path)
    pending.extend(imports.findall(content))
print("冻结技术段、枢、背驰接口导入闭包", len(visited), baseline)
print("逐拍证明所需冻结模块", len(list(frozen.rglob("*.lean"))), previous)
