"""只编译本仓依赖；Mathlib 等外库只使用既有的预编译文件。"""
import os
import re
import subprocess
import sys
from pathlib import Path

project = Path.cwd()
out = project / ".lake/build/lib/lean"
draft = Path(__file__).resolve().parents[1] / "draft/formal_math"
base_env = os.environ.copy()
base_env["LEAN_PATH"] = str(out) + ":" + os.environ.get("LEAN_PATH", "")
completed = set()
pattern = re.compile(r"^(?:(?:public|private|meta)\s+)?import\s+([\w.]+)", re.M)
options = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-Dlinter.unusedVariables=true"]


def build(name):
    if name in completed:
        return
    rel = Path(*name.split("."))
    src = project / rel.with_suffix(".lean")
    target = out / rel.with_suffix(".olean")
    if not src.is_file():
        if not any((Path(p) / rel.with_suffix(".olean")).is_file()
                   for p in base_env["LEAN_PATH"].split(":") if p):
            prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
            if not (prefix / "lib/lean" / rel.with_suffix(".olean")).is_file():
                raise SystemExit(f"缺失预编译外部模块 {name}，停止")
        completed.add(name)
        return
    if not target.is_file():
        for dep in pattern.findall(src.read_text()):
            build(dep)
        target.parent.mkdir(parents=True, exist_ok=True)
        print(f"编译本仓依赖 {name}", flush=True)
        subprocess.run(["lean", *options, "-o", str(target), str(src)], env=base_env, check=True)
    completed.add(name)


status = 0
for arg in sys.argv[1:]:
    if arg.startswith("@"):
        build(arg[1:])
        continue
    original = draft / arg
    staged = project / arg
    if not original.is_file() or subprocess.run(
            ["git", "ls-files", "--error-unmatch", str(staged)],
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0:
        raise SystemExit(f"不能将此草案覆盖基线文件：{arg}")
    staged.parent.mkdir(parents=True, exist_ok=True)
    staged.write_bytes(original.read_bytes())
    for dep in pattern.findall(staged.read_text()):
        build(dep)
    print(f"lake env lean {arg}", flush=True)
    check = subprocess.run(["lean", *options, str(staged)], env=base_env)
    print(f"退出码={check.returncode} {arg}", flush=True)
    status |= check.returncode
sys.exit(status)
