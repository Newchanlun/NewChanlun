"""按路径核对本包使用的两份已审源码及正式 Chan / ChanLab 导入闭包；只读。"""
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
repo, cache = (Path(x).resolve() for x in sys.argv[1:])
base = "edb63712783654382e6508f15e56f6a5d7c4f1b2"
frozen = (
    ("74d7a3230780c37a6eb34fcf61dd1129c45c9133", "fin-frozen-reach",
     "ClockSeam/Price ClockSeam/Quotes ClockSeam/Reads ClockFrame Terminal Scope FrozenResult"),
    ("5e8284413bc61000a49edf032f8cf4f897504a61", "fin-session-trend",
     "Market Pricing RealFair SessionRead BaseRead Result"),
)
def source(rev, path):
    return subprocess.check_output(["git", "-C", repo, "show", f"{rev}:{path}"])

inputs = []
for rev, directory, modules in frozen:
    for name in modules.split():
        path = name + ".lean"
        data = (root/path).read_bytes()
        if data != source(rev, f"pre-research/fm-pre-2634-fin/{directory}/{path}"):
            raise ValueError(f"冻结源码不符：{path}")
        inputs.append(data)
    print(directory, rev)
for name in "Reader Raw Poly Geometry Ledger Window Accounts Witness Consumer Readout Prices".split():
    inputs.append((root/(name+".lean")).read_bytes())
imports = re.compile(rb"^(?:(?:public|private|meta)\s+)*import\s+((?:Chan|ChanLab)\.\S+)", re.M)
pending = [m.decode() for data in inputs for m in imports.findall(data)]
seen = set()
while pending:
    mod = pending.pop()
    if mod in seen:
        continue
    seen.add(mod)
    parent = "formal_lab" if mod.startswith("ChanLab.") else "formal_math"
    path = Path(parent)/(mod.replace(".", "/")+".lean")
    expected = source(base, path)
    if (cache/path).read_bytes() != expected:
        raise ValueError(f"原库源码不符：{path}")
    pending.extend(m.decode() for m in imports.findall(expected))
print(f"正式导入闭包：{len(seen)} 个模块，{base}")
