import os, re, subprocess, sys
from pathlib import Path

ROOT = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2557-land")
SRC = ROOT / "repo" / "formal_math"
OUT = ROOT / "dev-build"
OUT.mkdir(exist_ok=True)
PKGS = Path("/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages")
TOOLCHAIN = (SRC / "lean-toolchain").read_text().strip()
# Find real lean binary from ~/.elan
ELAN_HOME = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
ver = TOOLCHAIN.split(":v", 1)[1]
LEAN_BIN = ELAN_HOME / "toolchains" / f"leanprover--lean4---v{ver}" / "bin" / "lean"

lean_path = ":".join(map(str, [OUT, *sorted(PKGS.glob("*/.lake/build/lib/lean"))]))
env = os.environ | {"LEAN_PATH": lean_path}

built = set()

def build_mod(mod: str):
    if mod in built:
        return
    p = SRC.joinpath(*mod.split(".")).with_suffix(".lean")
    if not p.exists():
        raise FileNotFoundError(f"Missing {p}")
    txt = p.read_text(encoding="utf-8")
    for m in re.findall(r"^(?:public |private )?import ((?:ChanChallenge|ChanExplore|ChanTest|ChanDyn|Chan)(?:\.\w+)*)", txt, re.M):
        build_mod(m)
    out_olean = OUT.joinpath(*mod.split(".")).with_suffix(".olean")
    if not out_olean.exists() or out_olean.stat().st_mtime < p.stat().st_mtime:
        out_olean.parent.mkdir(parents=True, exist_ok=True)
        print(f"Building {mod} ...", flush=True)
        cmd = [
            str(LEAN_BIN),
            "-DautoImplicit=false",
            "-DrelaxedAutoImplicit=false",
            "-Dlinter.unusedVariables=true",
            "-DwarningAsError=true",
            "-o", str(out_olean),
            str(p),
        ]
        subprocess.run(cmd, env=env, cwd=SRC, check=True)
    built.add(mod)

for m in sys.argv[1:]:
    build_mod(m)
print("ALL OK:", sys.argv[1:])
