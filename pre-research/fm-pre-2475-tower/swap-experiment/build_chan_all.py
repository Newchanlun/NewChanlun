#!/usr/bin/env python3
import os, re, subprocess, sys, time
from pathlib import Path
from collections import defaultdict, deque

WORK = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2475-tower")
RO_PKGS = Path("/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages")
LEAN_BIN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"

src_root = Path(sys.argv[1])
lib_root = Path(sys.argv[2])
log_path = Path(sys.argv[3])

files = sorted([src_root / "Chan.lean"] + list((src_root / "Chan").rglob("*.lean")))

def file_to_mod(fp: Path) -> str:
    rel = fp.relative_to(src_root).with_suffix("")
    return ".".join(rel.parts)

mod_to_file = {file_to_mod(f): f for f in files}
deps = defaultdict(set)
rev = defaultdict(set)
indeg = {m: 0 for m in mod_to_file}

imp_re = re.compile(r"^\s*(?:public\s+|meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)")

for m, fp in mod_to_file.items():
    for line in fp.read_text(encoding="utf-8").splitlines():
        mo = imp_re.match(line)
        if mo:
            target = mo.group(1)
            if target in mod_to_file and target != m:
                if target not in deps[m]:
                    deps[m].add(target)
                    rev[target].add(m)
                    indeg[m] += 1

q = deque(sorted(m for m, d in indeg.items() if d == 0))
order = []
while q:
    u = q.popleft()
    order.append(u)
    for v in sorted(rev[u]):
        indeg[v] -= 1
        if indeg[v] == 0:
            q.append(v)

assert len(order) == len(mod_to_file), f"cycle or missing: {len(order)} != {len(mod_to_file)}"

lp_parts = [str(lib_root)] + [str(p) for p in sorted(RO_PKGS.glob("*/.lake/build/lib/lean"))]
env = os.environ.copy()
env["LEAN_PATH"] = ":".join(lp_parts)
env["TMPDIR"] = str(WORK / "tmp")
(WORK / "tmp").mkdir(parents=True, exist_ok=True)

log_lines = []
t0 = time.time()
failed = 0
warnings = 0

for idx, m in enumerate(order, 1):
    fp = mod_to_file[m]
    out_olean = lib_root / (m.replace(".", "/") + ".olean")
    out_olean.parent.mkdir(parents=True, exist_ok=True)
    cmd = [
        str(LEAN_BIN),
        f"--root={src_root}",
        "-DautoImplicit=false",
        "-DrelaxedAutoImplicit=false",
        "-Dlinter.unusedVariables=true",
        "-o", str(out_olean),
        str(fp),
    ]
    ts = time.time()
    res = subprocess.run(cmd, env=env, capture_output=True, text=True)
    dt = time.time() - ts
    out = (res.stdout + res.stderr).strip()
    if out:
        if "warning:" in out:
            warnings += out.count("warning:")
    status = "OK" if res.returncode == 0 else f"FAIL({res.returncode})"
    line = f"[{idx:02d}/{len(order)}] {status} {m} ({dt:.2f}s)"
    print(line, flush=True)
    log_lines.append(line)
    if out:
        print(out, flush=True)
        log_lines.append(out)
    if res.returncode != 0:
        failed += 1
        break

total_dt = time.time() - t0
summary = f"SUMMARY: total={len(order)} compiled={idx} failed={failed} warnings={warnings} elapsed={total_dt:.2f}s"
print(summary, flush=True)
log_lines.append(summary)
log_path.parent.mkdir(parents=True, exist_ok=True)
log_path.write_text("\n".join(log_lines) + "\n", encoding="utf-8")
sys.exit(0 if failed == 0 else 1)
