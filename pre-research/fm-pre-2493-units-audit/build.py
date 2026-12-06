#!/usr/bin/env python3
from pathlib import Path
import subprocess, sys, os, re, time
from graphlib import TopologicalSorter

ROOT = Path(__file__).resolve().parent
LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
RO_PKGS = Path("/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages")
BUILD_TMP = ROOT / "build/tmp"
BUILD_TMP.mkdir(parents=True, exist_ok=True)


def run_lean(libs, args, cwd, warn_as_error=False):
    env = os.environ.copy()
    lean_paths = [str(p) for p in libs] + [str(p) for p in sorted(RO_PKGS.glob("*/.lake/build/lib/lean"))]
    env["LEAN_PATH"] = os.pathsep.join(lean_paths)
    env["TMPDIR"] = str(BUILD_TMP)
    cmd = [
        str(LEAN),
        "--threads=2",
        "-DautoImplicit=false",
        "-DrelaxedAutoImplicit=false",
        "-Dlinter.unusedVariables=true",
    ]
    if warn_as_error:
        cmd.extend(["-D", "warningAsError=true"])
    cmd.extend([str(a) for a in args])
    return subprocess.run(cmd, env=env, cwd=cwd)


def find_deps(path: Path, known: set[str]) -> set[str]:
    text = path.read_text(encoding="utf-8")
    text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    imps = set(re.findall(r"^(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.]+)", text, re.M))
    return imps & known


def compile_tree(src: Path, out: Path, extra_libs=(), only_prefixes=None, force=False, warn_as_error=False):
    files = {}
    for p in sorted(src.rglob("*.lean")):
        mod = ".".join(p.relative_to(src).with_suffix("").parts)
        if only_prefixes and not any(mod == pref or mod.startswith(pref + ".") for pref in only_prefixes):
            continue
        files[mod] = p

    graph = {m: find_deps(p, set(files.keys())) for m, p in files.items()}
    order = list(TopologicalSorter(graph).static_order())
    failed = []
    built = 0
    skipped = 0
    t0 = time.time()
    for m in order:
        p = files[m]
        dest = out / p.relative_to(src).with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not force and dest.exists():
            deps_mtime = max([p.stat().st_mtime] + [
                (out / files[d].relative_to(src).with_suffix(".olean")).stat().st_mtime
                for d in graph[m]
                if (out / files[d].relative_to(src).with_suffix(".olean")).exists()
            ])
            if dest.stat().st_mtime >= deps_mtime:
                skipped += 1
                continue
        print(f"[build] {m}", flush=True)
        res = run_lean([out, *extra_libs], [f"--root={src}", "-o", dest, p], cwd=src, warn_as_error=warn_as_error)
        if res.returncode != 0:
            failed.append(m)
            break
        built += 1
    dt = time.time() - t0
    print(f"[summary] total={len(order)} built={built} skipped={skipped} failed={failed} elapsed={dt:.1f}s", flush=True)
    return len(failed) == 0


def main():
    args = sys.argv[1:]
    force = "--force" in args
    werror = "--werror" in args
    phase = next((a for a in args if not a.startswith("--")), "all")
    if phase in ("base", "all"):
        ok = compile_tree(
            ROOT / "src",
            ROOT / "build/base",
            only_prefixes=["Chan.Defs", "Chan.Limits", "Chan.Proofs"],
            force=force,
            warn_as_error=False,
        )
        if not ok:
            sys.exit(1)
    if phase in ("explore", "all"):
        explore_dir = ROOT / "Explore"
        if explore_dir.exists():
            ok = compile_tree(
                explore_dir,
                ROOT / "build/explore",
                extra_libs=[ROOT / "build/base"],
                force=force,
                warn_as_error=werror,
            )
            if not ok:
                sys.exit(1)


if __name__ == "__main__":
    main()
