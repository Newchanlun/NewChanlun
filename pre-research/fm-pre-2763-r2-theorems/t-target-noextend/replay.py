#!/usr/bin/env python3
"""Lean 4.36.0；第三方只读；只编译所需、尚未缓存的项目模块。"""
import os, re, subprocess as S, sys
from pathlib import Path
D=Path(__file__).resolve().parent
R=Path(os.getenv("REPO",os.getcwd())).resolve()
BASE="edb63712783654382e6508f15e56f6a5d7c4f1b2"
TAPE="0cbe79c4039427b465ddad32723dd22d0a4a3bc0"
L=Path(os.getenv("BUILD_DIR",D/"build")).resolve()
src=L/"src"; lib=L/"lib"; ev=L/"evidence"
for p in [src,lib,ev]:p.mkdir(parents=True,exist_ok=True)
lean=Path(os.getenv("LEAN_BIN","~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean")).expanduser()
version=S.check_output([lean,"--version"],text=True).strip()
if not re.search(r"version 4\.36\.0\b",version):sys.exit(version)
print(version,flush=True)
pkgs=Path(os.getenv("PACKAGES_DIR","/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"))
ext=sorted(pkgs.glob("*/.lake/build/lib/lean"))
if not ext: sys.exit("未找到 PACKAGES_DIR 中已编译的第三方依赖")
T=Path(os.getenv("TAPE_LIB","/Volumes/AgentStorage/fm-2753-r2/t-first-cut-bridge/replay-out/lib"))
C=Path(os.getenv("CORE_LIB","/Volumes/AgentStorage/fm-2753-r2/nt17-technical-parse/work/build"))
cold=os.getenv("NO_PROJECT_CACHE")=="1"
if cold: changed=set()
else:
    diff=S.check_output(["git","-C",R,"diff","--name-only","6f453fe5c36ea16c8ccc2abca2a93b9cbed02961",BASE,
        "--","formal_math/Chan","formal_lab/ChanLab"],text=True)
    changed=set(diff.splitlines())
env=os.environ|{"LEAN_PATH":os.pathsep.join(map(str,[lib,*ext]))}
def call(args,**kwargs):return S.run([lean,"-j1","-DwarningAsError=true",*map(str,args)],env=env,cwd=src,check=True,**kwargs)
def git(obj):return S.check_output(["git","-C",R,"show",obj],text=True)
seen=set()
def compile(n,entry=False):
    if n in seen:return
    seen.add(n); rel=Path(*n.split(".")); dest=lib/rel.with_suffix(".olean")
    own=(D/"src"/rel.with_suffix(".lean"))
    hit=None
    if own.is_file():body=own.read_text()
    elif n.startswith(("Chan.","ChanLab.")) or n=="Tape":
        repoPath=("pre-research/fm-pre-2763-r2-theorems/t-first-cut-bridge/src/Tape.lean" if n=="Tape"
            else ("formal_math" if n.startswith("Chan.") else "formal_lab")+"/"+str(rel)+".lean")
        body=git((TAPE if n=="Tape" else BASE)+":"+repoPath)
        if not cold and repoPath not in changed:
            hit=next((root/rel.with_suffix(".olean") for root in ([T] if n=="Tape" else [T,C])
                if (root/rel.with_suffix(".olean")).is_file()),None)
    else:return
    for dep in re.findall(r"^(?:public\s+)?import\s+([\w.]+)",body,re.M):compile(dep)
    if hit:
        dest.parent.mkdir(parents=True,exist_ok=True)
        for part in hit.parent.glob(hit.stem+".*"):
            if part.suffix not in (".olean",".ir",".sig",".server",".private"):continue
            q=dest.parent/part.name
            if not q.exists():q.symlink_to(part.resolve())
        return
    p=src/rel.with_suffix(".lean");p.parent.mkdir(parents=True,exist_ok=True);p.write_text(body)
    if not entry:
        if dest.is_symlink():raise RuntimeError(f"不可写缓存：{dest}")
        dest.parent.mkdir(parents=True,exist_ok=True);print("编译",n,flush=True)
        call(["-o",dest,p.relative_to(src)])
for name in (sys.argv[1:] or ["Run","Axioms"]):
    compile(name,True)
    with (ev/(name+".txt")).open("w") as f:call(([] if name=="Axioms" else ["--run"])+[name+".lean"],stdout=f)
