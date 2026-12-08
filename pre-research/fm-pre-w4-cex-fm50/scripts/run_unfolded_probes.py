#!/usr/bin/env python3
import re
import subprocess
from pathlib import Path

SRC = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm50/inputs/Fm50Stmts.lean")
WORK = Path("/var/tmp/fm-pre-w4-cex-fm50/probes_unfolded")
OUT_LOG = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm50/tactic_probes_unfolded.log")
REPO = Path("/var/tmp/fm-pre-w4-cex-fm50/repo/formal_math")

WORK.mkdir(parents=True, exist_ok=True)
lines = SRC.read_text(encoding="utf-8").splitlines()

thms = []
for idx, line in enumerate(lines):
    m = re.match(r"^theorem\s+([A-Za-z0-9_']+)", line)
    if m:
        name = m.group(1)
        end_idx = idx
        while end_idx < len(lines) and lines[end_idx].strip() != "sorry":
            end_idx += 1
        thms.append((name, idx, end_idx))

defs = "[prefixOf, PrefixObservable, EventuallyStable, LimitStable, LimitStableTo, BoundedTerminationSpec, BoundedTerminationPerLayer, WeakSafetySpec, UnboundedWeakSafetySpec, DecompExistsSpec, IsPrefix, Confirmed, DelayedCausal]"
probes = [
    ("simp_defs", f"simp {defs}"),
    ("grind_defs", f"dsimp only {defs} at *; grind"),
    ("aesop_defs", f"dsimp only {defs} at *; aesop"),
]

def run_lean(path: Path):
    cmd = ["lake", "env", "lean", "-D", "autoImplicit=false", "-D", "relaxedAutoImplicit=false", str(path)]
    proc = subprocess.run(cmd, cwd=REPO, capture_output=True, text=True)
    return proc.returncode, proc.stdout + "\n" + proc.stderr

results = {name: {} for name, _, _ in thms}
for label, tac in probes:
    new_lines = []
    for line in lines:
        new_lines.append(line)
        if label == "aesop_defs" and line.strip() == "public import Chan.Proofs.CutChainBasics":
            new_lines.append("import Aesop")
    cur_thms = []
    for idx, line in enumerate(new_lines):
        m = re.match(r"^theorem\s+([A-Za-z0-9_']+)", line)
        if m:
            name = m.group(1)
            end_idx = idx
            while end_idx < len(new_lines) and new_lines[end_idx].strip() != "sorry":
                end_idx += 1
            cur_thms.append((name, idx, end_idx))
            new_lines[end_idx] = f"  {tac}"
    p = WORK / f"{label}.lean"
    p.write_text("\n".join(new_lines) + "\n", encoding="utf-8")
    rc, out = run_lean(p)
    err_lines = set()
    for l in out.splitlines():
        m = re.search(rf"{re.escape(str(p))}:(\d+):\d+:\s*error:", l)
        if m:
            err_lines.add(int(m.group(1)))
    for name, s_idx, e_idx in cur_thms:
        has_err = any((s_idx + 1) <= ln <= (e_idx + 1) for ln in err_lines)
        results[name][label] = "FAIL" if has_err else "PASS"

with OUT_LOG.open("w", encoding="utf-8") as f:
    f.write(f"{'#':>2} | {'theorem':<48} | {'simp_defs':^9} | {'grind_defs':^10} | {'aesop_defs':^10}\n")
    f.write("-" * 92 + "\n")
    for i, (name, _, _) in enumerate(thms, 1):
        r = results[name]
        f.write(f"{i:2d} | {name:<48} | {r['simp_defs']:^9} | {r['grind_defs']:^10} | {r['aesop_defs']:^10}\n")

print(OUT_LOG.read_text(encoding="utf-8"))
