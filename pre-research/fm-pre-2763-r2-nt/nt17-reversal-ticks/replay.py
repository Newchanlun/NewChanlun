"""从送审包复编：只读 Lean/Mathlib 依赖，绝不导入现成的项目 olean。"""
import os
import re
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = HERE / "source"
OUT = Path(os.environ.get("OUT", HERE / "replay-build")).resolve()

def main():
    if OUT.exists() and any(OUT.iterdir()):
        raise SystemExit(f"请为 OUT 选择空目录：{OUT}")
    OUT.mkdir(parents=True, exist_ok=True)
    default_lean = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
    lean = os.environ.get("LEAN_BIN") or (str(default_lean) if default_lean.is_file() else "lean")
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    print(version, flush=True)
    if "version 4.36.0," not in version:
        raise SystemExit("需要 Lean 4.36.0")
    search = os.environ.get("MATHLIB_SEARCH_PATH")
    if not search:
        pkgs = Path("/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0")
        search = os.pathsep.join(str(p) for p in sorted(pkgs.glob("*/.lake/build/lib/lean")))
    libs = [Path(p).resolve() for p in search.split(os.pathsep) if p]
    if not any((p/"Mathlib").is_dir() for p in libs):
        raise SystemExit("MATHLIB_SEARCH_PATH 需包含与 context/lake-manifest.json 对应的已编译 mathlib 及其依赖搜索目录")
    if any((p/pkg).exists() for p in libs for pkg in ("Chan", "ChanLab")):
        raise SystemExit("依赖目录只允许第三方库；Chan、ChanLab 由本包复编")
    env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, [OUT, *libs]))}
    built = set()
    def build(name):
        if name in built: return
        f = Path(*name.split(".")).with_suffix(".lean")
        source = SRC / f
        code = source.read_text()
        for dep in re.findall(r"^(?:(?:public|private|meta|all) )*import (?:all )?([\w.]+)", code, re.M):
            if dep.startswith(("Chan.", "ChanLab.")) or (SRC / (dep.replace(".","/")+".lean")).exists():
                build(dep)
        dest = OUT/f
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dest)
        print("compile", name, flush=True)
        subprocess.run([lean, "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                        "-DwarningAsError=true", "-R", OUT, "-o", f.with_suffix(".olean"), f],
                       cwd=OUT, env=env, check=True)
        built.add(name)
    build("ReversalResult")
    build("ObservationClock")
    print(f"PASS: {len(built)} local modules, Lean 4.36.0 kernel", flush=True)
if __name__ == "__main__": main()
