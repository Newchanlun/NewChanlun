#!/usr/bin/env python3
"""从冻结 Git 对象复算；第三方只读，默认复用同版本的项目只读缓存。"""
import argparse
import os
from pathlib import Path
import re
import subprocess as sp

ROOT = Path(__file__).resolve().parent
BASE = "edb63712783654382e6508f15e56f6a5d7c4f1b2"
CACHE_BASE = "6f453fe5c36ea16c8ccc2abca2a93b9cbed02961"
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("--repo", default=os.getcwd(), help="持有冻结对象的 NewChanlun 仓库")
ap.add_argument("--out", type=Path, default=ROOT/"replay-out")
ap.add_argument("--compile-project", action="store_true", help="无同版项目缓存时，只从 Git 重新编译必要的 Chan 模块")
args = ap.parse_args()
out = args.out.resolve()
work = out/"source"
lib = out/"lib"
audit = out/"evidence"
for d in [work, lib, audit]: d.mkdir(parents=True, exist_ok=True)
repo = Path(args.repo).resolve()
lean = str(Path(os.environ.get("LEAN_BIN", "~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")).expanduser())
def git(*cmd):
    return sp.check_output(["git","-C",repo,*cmd], text=True)
version = sp.check_output([lean,"--version"],text=True).strip()
if not re.search(r"version 4\.36\.0(?:,| )",version): raise SystemExit(f"需要 Lean 4.36.0，实际 {version}")
print(version,flush=True)
pkgs = Path(os.environ.get("PACKAGES_DIR","/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"))
ext = sorted(pkgs.glob("*/.lake/build/lib/lean"))
if not (pkgs/"mathlib/.lake/build/lib/lean/Mathlib/Data/Rat/Defs.olean").is_file():
    raise SystemExit("PACKAGES_DIR 需指向 Lean 4.36.0 的匹配第三方 .lake/packages 目录。")
cache = Path(os.environ.get("PROJECT_LIB","/Volumes/AgentStorage/fm-2753-r2/nt17-technical-parse/work/build"))
usecache = not args.compile_project
if usecache:
    if git("diff","--name-only",CACHE_BASE,BASE,"--","formal_math/Chan"):
        raise SystemExit("冻结版本与默认项目缓存的源码不匹配；请用 --compile-project 和空 --out。")
    for name in ["Defs","Proofs","Hypotheses"]:
        target = cache/"Chan"/name
        if not target.is_dir(): raise SystemExit(f"缺项目缓存 {target}；请用 --compile-project 和空 --out")
        link = lib/"Chan"/name
        link.parent.mkdir(exist_ok=True)
        if link.is_symlink() and link.resolve() == target.resolve(): continue
        link.symlink_to(target.resolve(), target_is_directory=True)
elif any((lib/"Chan"/n).is_symlink() for n in ["Defs","Proofs","Hypotheses"]):
    raise SystemExit("--compile-project 须在无项目缓存链接的独立 --out 下运行")
env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str,[lib,*ext]))}
def call(opts, **kw):
    return sp.run([lean,"-j1","-DwarningAsError=true",*map(str,opts)],cwd=work,env=env,check=True,**kw)
roots = {"JoinLaw","Many","Tape","Books","Application","Axioms","Read"}
seen = set()
def module(name):
    if name in seen: return
    seen.add(name)
    rel = Path(*name.split("."))
    local = ROOT/"src"/rel.with_suffix(".lean")
    if name not in roots:
        if not name.startswith("Chan."): return
        if usecache and name.split(".")[1] in ["Defs","Proofs","Hypotheses"]:
            if not (lib/rel.with_suffix(".olean")).is_file():
                raise SystemExit(f"缺 {name}；请用 --compile-project")
            return
        body = git("show",f"{BASE}:formal_math/{rel}.lean")
    else:
        body = local.read_text()
    for dep in re.findall(r"^(?:public\s+)?import\s+([\w.]+)",body,re.M):
        module(dep)
    source = work/rel.with_suffix(".lean")
    source.parent.mkdir(parents=True,exist_ok=True)
    source.write_text(body)
    if name not in {"Axioms","Read"}:
        dest = lib/rel.with_suffix(".olean")
        dest.parent.mkdir(parents=True,exist_ok=True)
        print("编译",name,flush=True)
        call(["-o",dest,source.relative_to(work)])
for entry in ["Many","Books","Read","Axioms"]: module(entry)
for file, opts in [
    ("axioms.txt",["Axioms.lean"]),
    ("ledger.tsv",["--run","Read.lean"]),
    ("quotes.tsv",["--run","Read.lean","quotes"]),
]:
    with (audit/file).open("w") as sink: call(opts, stdout=sink)
print(f"完成：{audit}；基底 {BASE}。",flush=True)
