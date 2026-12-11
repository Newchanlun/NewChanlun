#!/usr/bin/env python3
"""空目录编译本件及所用 Chan/ChanLab 源；第三方包只读共享。"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "source"
ROOTS = ("Check", "Consume", "ClockRun", "Probe")
IMPORT = re.compile(r"^(?:(?:public|private|meta|all) )*import (?:all )?([\w.]+)", re.M)

def order():
    seen = {}
    def visit(mod):
        if mod in seen:
            return
        rel = Path(*mod.split(".")).with_suffix(".lean")
        for dep in IMPORT.findall((SOURCE / rel).read_text()):
            if dep.startswith(("Chan.", "ChanLab.")) or (SOURCE / (dep.replace(".", "/")+".lean")).exists():
                visit(dep)
        seen[mod] = rel
    for mod in ROOTS:
        visit(mod)
    return seen

def clocks(data):
    lines = data.splitlines()
    if len(lines) != 1710:
        raise ValueError(f"预期 1710 份原 K 前缀，得到 {len(lines)}")
    for t, line in enumerate(lines):
        i,p,n,cuts = line.split("\t")
        expected = "" if t < 869 else "0,71" if t < 1709 else "0,71,141"
        if int(i) != t or cuts != expected:
            raise ValueError(f"第 {t} 拍：{line}")
    return "raw_K\tpens\tended_segments\tdepth1_confirmed_cuts\n" + data

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", type=Path, default=HERE/"replay-build", help="空目录")
    cli.add_argument("--core", action="store_true", help="只跑完整终局；跳过逐前缀时钟")
    cli.add_argument("--jobs", type=int, default=3, help="逐前缀时钟并行数，最多 5")
    a = cli.parse_args()
    out = a.out.resolve()
    if out.exists() and any(out.iterdir()):
        cli.error(f"复算需空目录：{out}")
    obj = out/"obj"; evidence = out/"evidence"
    obj.mkdir(parents=True); evidence.mkdir()
    candidate = Path.home()/".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
    lean = os.environ.get("LEAN_BIN", str(candidate) if candidate.is_file() else "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.36.0," not in version:
        cli.error("需要 Lean 4.36.0")
    pkgs = Path(os.environ.get("PACKAGES_DIR","/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0")).resolve()
    manifest = json.loads((HERE/"context/lake-manifest.json").read_text())
    libs = []
    for pkg in manifest["packages"]:
        name,rev = pkg["name"],pkg["rev"]
        p = pkgs/name
        lib = p/".lake/build/lib/lean"
        if name == "mathlib" and not lib.is_dir():
            cli.error(f"缺第三方库：{lib}")
        if (p/".git").exists():
            actual = subprocess.check_output(["git","-C",p,"rev-parse","HEAD"],text=True).strip()
            if actual != rev: cli.error(f"{name} 与 context/lake-manifest.json 不匹配")
        if lib.is_dir(): libs.append(lib)
    env = os.environ | {"LEAN_PATH":os.pathsep.join(map(str,[obj,*libs]))}
    cmd = [lean,"-j1","-DwarningAsError=true"]
    def run(args):
        return subprocess.run(cmd+list(map(str,args)),cwd=SOURCE,env=env,text=True,
                              stdout=subprocess.PIPE,check=True).stdout
    build = order()
    for mod,rel in build.items():
        dst = obj/rel.with_suffix(".olean")
        dst.parent.mkdir(parents=True,exist_ok=True)
        print("compile", mod, flush=True)
        log = run(["-o",dst,rel])
        if mod == "Check": (evidence/"kernel.log").write_text(log)
    (evidence/"original143.log").write_text(run(["--run","Probe.lean"]))
    log = run(["--run","Consume.lean",evidence])
    (evidence/"consumer.log").write_text(log)
    print(log, end="", flush=True)
    if not a.core:
        bounds = [(0,850),(850,1150),(1150,1360),(1360,1540),(1540,1710)]
        def scan(window):
            return run(["--run","ClockRun.lean",*window])
        with ThreadPoolExecutor(max_workers=max(1,min(5,a.jobs))) as pool:
            (evidence/"clock.tsv").write_text(clocks("".join(pool.map(scan,bounds))))
    for p in evidence.glob("*.tsv"):
        if p.read_bytes() != (HERE/"evidence"/p.name).read_bytes():
            raise RuntimeError(f"冻结读数不同：{p.name}")
    print(f"PASS，{len(build)} 个本地模块；实账：{evidence}", flush=True)
if __name__ == "__main__":
    main()
