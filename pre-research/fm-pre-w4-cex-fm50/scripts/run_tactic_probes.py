#!/usr/bin/env python3
import os
import re
import subprocess
from pathlib import Path

SRC = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm50/inputs/Fm50Stmts.lean")
WORK = Path("/var/tmp/fm-pre-w4-cex-fm50/probes")
OUT_LOG = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm50/tactic_probes.log")
REPO = Path("/var/tmp/fm-pre-w4-cex-fm50/repo/formal_math")

WORK.mkdir(parents=True, exist_ok=True)
text = SRC.read_text(encoding="utf-8")

# Find all theorems and their line ranges
lines = text.splitlines()
thms = []
for idx, line in enumerate(lines):
    m = re.match(r"^theorem\s+([A-Za-z0-9_']+)", line)
    if m:
        name = m.group(1)
        # find matching `  sorry` line
        end_idx = idx
        while end_idx < len(lines) and lines[end_idx].strip() != "sorry":
            end_idx += 1
        assert end_idx < len(lines), f"Could not find sorry for {name}"
        thms.append((name, idx, end_idx))

assert len(thms) == 25, f"Expected 25 theorems, got {len(thms)}"

# Header: lines before first theorem (excluding module? keep module if needed, or strip module for import Aesop)
tactics = ["rfl", "decide", "simp", "omega", "grind", "aesop"]
results = {name: {} for name, _, _ in thms}

def run_lean(path: Path):
    cmd = ["lake", "env", "lean", "-D", "autoImplicit=false", "-D", "relaxedAutoImplicit=false", str(path)]
    proc = subprocess.run(cmd, cwd=REPO, capture_output=True, text=True)
    return proc.returncode, proc.stdout + "\n" + proc.stderr

# Build 6 batch files first
for tac in tactics:
    new_lines = []
    if tac == "aesop":
        # insert `import Aesop` right after `public import Chan.Proofs.CutChainBasics`
        for line in lines:
            new_lines.append(line)
            if line.strip() == "public import Chan.Proofs.CutChainBasics":
                new_lines.append("import Aesop")
    else:
        new_lines = list(lines)

    # recompute theorem indices in new_lines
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

    batch_path = WORK / f"probe_{tac}.lean"
    batch_path.write_text("\n".join(new_lines) + "\n", encoding="utf-8")
    rc, out = run_lean(batch_path)

    # Parse error lines: path:LINE:COL: error: ...
    err_lines = set()
    for l in out.splitlines():
        m = re.search(rf"{re.escape(str(batch_path))}:(\d+):\d+:\s*error:", l)
        if m:
            err_lines.add(int(m.group(1)))

    for name, s_idx, e_idx in cur_thms:
        # 1-indexed lines [s_idx+1, e_idx+1]
        has_err = any((s_idx + 1) <= ln <= (e_idx + 1) for ln in err_lines)
        results[name][tac] = "FAIL" if has_err else "PASS_CAND"

# Verify every PASS_CAND individually in isolation to be 100% certain (and check axioms/no sorry)
header_end = thms[0][1]
base_header = lines[:header_end]
footer = ["", "end Chan.Proofs.LivenessBasics", ""]

verified_details = []
for name, s_idx, e_idx in thms:
    for tac in tactics:
        if results[name][tac] == "PASS_CAND":
            hdr = list(base_header)
            if tac == "aesop":
                idx_imp = next(i for i, l in enumerate(hdr) if "Chan.Proofs.CutChainBasics" in l)
                hdr.insert(idx_imp + 1, "import Aesop")
            body = list(lines[s_idx:e_idx + 1])
            body[-1] = f"  {tac}"
            single = WORK / f"single_{name}_{tac}.lean"
            single.write_text("\n".join(hdr + body + footer), encoding="utf-8")
            rc, out = run_lean(single)
            if rc == 0 and "warning: declaration uses `sorry`" not in out and "error:" not in out:
                results[name][tac] = "PASS"
                verified_details.append(f"VERIFIED PASS: {name} with `{tac}`")
            else:
                results[name][tac] = "FAIL"
                verified_details.append(f"RECHECK FAIL: {name} with `{tac}` (rc={rc})")

# Also check if aesop works WITHOUT `import Aesop` (using original imports)
aesop_orig_lines = list(lines)
for idx, line in enumerate(aesop_orig_lines):
    if line.strip() == "sorry":
        aesop_orig_lines[idx] = "  aesop"
aesop_orig_path = WORK / "probe_aesop_orig_imports.lean"
aesop_orig_path.write_text("\n".join(aesop_orig_lines) + "\n", encoding="utf-8")
rc_ao, out_ao = run_lean(aesop_orig_path)
aesop_in_orig = "unknown tactic" not in out_ao

with OUT_LOG.open("w", encoding="utf-8") as f:
    f.write(f"aesop_available_with_original_imports={aesop_in_orig}\n\n")
    f.write(f"{'#':>2} | {'theorem':<48} | {'rfl':^4} | {'dec':^4} | {'simp':^4} | {'omeg':^4} | {'grnd':^4} | {'aesp':^4}\n")
    f.write("-" * 92 + "\n")
    for i, (name, _, _) in enumerate(thms, 1):
        r = results[name]
        f.write(f"{i:2d} | {name:<48} | {r['rfl']:^4} | {r['decide']:^4} | {r['simp']:^4} | {r['omega']:^4} | {r['grind']:^4} | {r['aesop']:^4}\n")
    f.write("\n--- Single-theorem Verification ---\n")
    for d in verified_details:
        f.write(d + "\n")

print(OUT_LOG.read_text(encoding="utf-8"))
