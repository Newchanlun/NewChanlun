#!/usr/bin/env python3
import hashlib, json, os, subprocess, sys
from pathlib import Path

ROOT = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2500-design")
PKGS = Path("/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages")
BIN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"

def collect_locked_modules(src: Path):
    mods = []
    for folder in ("Chan", "ChanChallenge"):
        p = src / folder
        if p.exists():
            for f in sorted(p.rglob("*.lean")):
                mod = ".".join(f.relative_to(src).with_suffix("").parts)
                if any(mod == pref or mod.startswith(pref + ".") for pref in ("Chan.Defs", "Chan.Hypotheses", "Chan.Audit.Literal", "ChanChallenge")):
                    mods.append(mod)
    return sorted(mods)

def run_dump(mode: str):
    src = ROOT / mode
    lib = ROOT / "build" / f"{mode}-lib"
    mods = collect_locked_modules(src)
    lean_paths = [str(ROOT / "build" / "auditor-lib"), str(lib)]
    for p in sorted(PKGS.glob("*/.lake/build/lib/lean")):
        lean_paths.append(str(p))
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join(lean_paths)
    env["TMPDIR"] = str(ROOT / "build" / "tmp_work")
    cmd = [str(BIN), "--run", str(ROOT / "scripts" / "lock_dump.lean"), mode, *mods]
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
    if proc.returncode != 0:
        print("STDERR:", proc.stderr, file=sys.stderr)
        sys.exit(proc.returncode)
    locks = {}
    for line in proc.stdout.splitlines():
        if not line.strip():
            continue
        row = json.loads(line)
        assert row[0] == "lock" and len(row) == 4
        name, mod, payload_obj = row[1], row[2], row[3]
        payload = json.dumps(payload_obj, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        locks[name] = (mod, hashlib.sha256(payload).hexdigest())
    return locks, mods

def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "baseline"
    out_json = Path(sys.argv[2]) if len(sys.argv) > 2 else None
    expect = json.loads((ROOT / "baseline" / "statement-lock.json").read_text(encoding="utf-8"))
    actual, mods = run_dump(mode)
    changed, removed, added = [], [], []
    for name in sorted(actual.keys() | expect.keys()):
        if name not in actual:
            removed.append(name)
        elif name not in expect:
            added.append((name, actual[name][0], actual[name][1]))
        elif actual[name][1] != expect[name]:
            changed.append((name, actual[name][0], expect[name], actual[name][1]))
    print(f"MODE={mode} locked_mods={len(mods)} expect={len(expect)} actual={len(actual)}")
    print(f"UNCHANGED={len(expect) - len(changed) - len(removed)} CHANGED={len(changed)} REMOVED={len(removed)} ADDED={len(added)}")
    affected_mods = sorted({m for _, m, _, _ in changed} | {m for _, m, _ in added})
    print(f"AFFECTED_MODS({len(affected_mods)}): {', '.join(affected_mods)}")
    if out_json:
        out_json.write_text(json.dumps({
            "mode": mode,
            "expect_count": len(expect),
            "actual_count": len(actual),
            "unchanged_count": len(expect) - len(changed) - len(removed),
            "changed_count": len(changed),
            "removed_count": len(removed),
            "added_count": len(added),
            "affected_mods": affected_mods,
            "changed": changed,
            "removed": removed,
            "added": added,
        }, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    if changed:
        print("\n=== CHANGED ===")
        for name, mod, old_h, new_h in changed:
            print(f"  [{mod}] {name}")
    if removed:
        print("\n=== REMOVED ===")
        for name in removed:
            print(f"  {name}")
    if added:
        print("\n=== ADDED ===")
        for name, mod, new_h in added:
            print(f"  [{mod}] {name}")

if __name__ == "__main__":
    main()
