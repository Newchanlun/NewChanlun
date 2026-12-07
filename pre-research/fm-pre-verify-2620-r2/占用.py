import os
from pathlib import Path
from urllib.parse import urlparse
import subprocess
p=Path("/var/tmp/verify-2620-r1").resolve()
hit=[]
for proc in Path("/proc").glob("[0-9]*"):
    if proc.name==str(os.getpid()):
        continue
    try:
        for node in [proc/"cwd",*(proc/"fd").iterdir()]:
            try:
                value=Path(os.readlink(node))
            except OSError:
                continue
            if value==p or p in value.parents:
                hit.append(proc.name)
                break
    except OSError:
        continue
locks=list((p/".git").rglob("*.lock"))
print("占用进程：",hit,"；Git 锁：",len(locks))
assert not hit and not locks
u=subprocess.check_output(["git","-C",str(p),"remote","get-url","origin"],text=True).strip()
print("来源：", "本地路径" if u.startswith("/") else (urlparse(u).hostname or "非本地路径"))

