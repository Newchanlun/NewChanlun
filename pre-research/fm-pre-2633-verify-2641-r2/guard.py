"""只监视本次检查的子进程；如发现 Lean 正在编译 Mathlib 源码，就终止整组。"""
import os
from pathlib import Path
import signal
import subprocess
import sys

p = subprocess.Popen(["bash", sys.argv[1]], start_new_session=True)
try:
    while p.poll() is None:
        todo = [p.pid]
        seen = set()
        while todo:
            pid = todo.pop()
            if pid in seen:
                continue
            seen.add(pid)
            proc = Path("/proc", str(pid))
            try:
                if (proc / "exe").resolve().name == "lean":
                    args = (proc / "cmdline").read_bytes().split(b"\0")[1:]
                    cwd = (proc / "cwd").resolve()
                    for arg in args:
                        if not arg.endswith(b".lean"):
                            continue
                        source = (cwd / os.fsdecode(arg)).resolve()
                        if "mathlib" in source.parts or "Mathlib" in source.parts:
                            sys.exit("已中止：Lake 开始编译 Mathlib 源码 " + str(source))
                for childlist in (proc / "task").glob("*/children"):
                    todo.extend(map(int, childlist.read_text().split()))
            except (FileNotFoundError, ProcessLookupError):
                pass
        try:
            p.wait(timeout=0.1)
        except subprocess.TimeoutExpired:
            pass
    sys.exit(p.returncode)
finally:
    if p.poll() is None:
        os.killpg(p.pid, signal.SIGKILL)
        p.wait()
