#!/usr/bin/env python3
import re
import subprocess
from pathlib import Path

SRC = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm50/Fm50Stmts.lean")
WORK = Path("/var/tmp/fm-pre-w4-cex-fm50/probes_rev")
OUT_LOG = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm50/tactic_probes_revised.log")
REPO = Path("/var/tmp/fm-pre-w4-cex-fm50/repo/formal_math")

WORK.mkdir(parents=True, exist_ok=True)
lines = SRC.read_text(encoding="utf-8").splitlines()
targets = {
    "weakSafety_of_unbounded_of_immediate_registration",
    "not_uniform_boundedTermination_of_minThree_tower",
    "three_pow_le_add_perLayer_of_minThree_tower",
}
tactics = ["rfl", "decide", "simp", "omega", "grind", "aesop"]

out_lines = []
for tac in tactics:
    nl = []
    for line in lines:
        nl.append(line)
        if tac == "aesop" and line.strip() == "public import Chan.Proofs.CutChainBasics":
            nl.append("import Aesop")
    cur = []
    for i, line in enumerate(nl):
        m = re.match(r"^theorem\s+([A-Za-z0-9_']+)", line)
        if m:
            name = m.group(1)
            e = i
            while nl[e].strip() != "sorry":
                e += 1
            if name in targets:
                nl[e] = f"  {tac}"
                cur.append((name, i, e))
    p = WORK / f"rev_{tac}.lean"
    p.write_text("\n".join(nl) + "\n", encoding="utf-8")
    proc = subprocess.run(
        ["lake", "env", "lean", "-D", "autoImplicit=false", "-D", "relaxedAutoImplicit=false", str(p)],
        cwd=REPO,
        capture_output=True,
        text=True,
    )
    out = proc.stdout + "\n" + proc.stderr
    errs = set()
    for l in out.splitlines():
        m = re.search(rf"{re.escape(str(p))}:(\d+):\d+:\s*error:", l)
        if m:
            errs.add(int(m.group(1)))
    row = []
    for name, s, e in cur:
        status = "FAIL" if any(s + 1 <= ln <= e + 1 for ln in errs) else "PASS"
        row.append(f"{name}={status}")
    out_lines.append(f"{tac:7s} | " + " | ".join(row))

OUT_LOG.write_text("\n".join(out_lines) + "\n", encoding="utf-8")
print(OUT_LOG.read_text(encoding="utf-8"))
