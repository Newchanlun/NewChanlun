#!/usr/bin/env python3
"""Run trivial tactic probes (rfl, decide, simp, omega, grind, aesop) on all 13 statements of Fm31Stmts.lean."""

from __future__ import annotations
import json
import os
import re
import subprocess
import sys

STMTS_PATH = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/inputs/Fm31Stmts.lean"
TACTICS = ["rfl", "decide", "simp", "omega", "grind", "aesop"]


def parse_theorems(src: str) -> list[tuple[str, int, int, str]]:
    """Find each optional docstring + `theorem <name> ... := by sorry` block."""
    pattern = re.compile(
        r"(?:/--[\s\S]*?-/\s*)?(theorem\s+(fm31_\w+)\b[\s\S]*?:=\s*by\s+sorry)",
        re.MULTILINE,
    )
    res = []
    for m in pattern.finditer(src):
        res.append((m.group(2), m.start(), m.end(), m.group(0)))
    return res


def main() -> None:
    src = open(STMTS_PATH, encoding="utf-8").read()
    theorems = parse_theorems(src)
    assert len(theorems) == 13, f"Expected 13 theorems, got {len(theorems)}"

    # Extract header + helper defs (everything up to first theorem, plus defs between theorems)
    # Easiest and most faithful: replace ONLY the target theorem's `by sorry` with `by <tac>`,
    # keeping all other 12 theorems removed (so only the target theorem is checked, fast & isolated!).
    # Wait: definitions between line 35-80 must be kept! So keep all non-theorem lines, and include only the target theorem.
    # Let's build a skeleton by stripping all 13 theorem blocks (and their immediately preceding docstrings if any? No, keeping docstrings on defs is fine; just replace other 12 theorems with comments!).

    probe_dir_orb = "/var/tmp/fm-pre-w4-cex-fm31/audit/probes"
    probe_dir_mac = "/Users/silencehan/OrbStack/ubuntu" + probe_dir_orb
    os.makedirs(probe_dir_mac, exist_ok=True)

    # Check if aesop is available in current imports
    test_aesop_file = os.path.join(probe_dir_mac, "TestAesop.lean")
    with open(test_aesop_file, "w", encoding="utf-8") as fp:
        fp.write("module\npublic import Chan.Defs.Base.Fractal\npublic import Chan.Defs.Path.History\n")
        fp.write("theorem _test_aesop : True := by aesop\n")

    results: dict[str, dict[str, dict]] = {name: {} for name, _, _, _ in theorems}

    # Generate one Lean file per tactic containing all 13 theorems? No, if one fails, Lean still checks others,
    # BUT running individually guarantees zero cross-interference and clean exit codes!
    # 78 files: generate all 78 files and run a single bash loop inside OrbStack (only 1 orb invocation!).
    files = []
    for idx, (name, start, end, block) in enumerate(theorems):
        # Build source with ONLY this theorem (replace all other 12 theorems with empty string)
        # Iterate from back to front
        for tac in TACTICS:
            out_src = src
            for j in range(len(theorems) - 1, -1, -1):
                t_name, t_s, t_e, t_blk = theorems[j]
                if j == idx:
                    new_blk = re.sub(r":=\s*by\s+sorry\s*$", f":= by {tac}", t_blk)
                    out_src = out_src[:t_s] + new_blk + out_src[t_e:]
                else:
                    out_src = out_src[:t_s] + f"-- omitted {t_name}" + out_src[t_e:]
            fname = f"Probe_{idx:02d}_{name}_{tac}.lean"
            with open(os.path.join(probe_dir_mac, fname), "w", encoding="utf-8") as fp:
                fp.write(out_src)
            files.append((name, tac, fname))

    # Write runner script inside OrbStack
    runner = os.path.join(probe_dir_mac, "run_all.sh")
    with open(runner, "w", encoding="utf-8") as fp:
        fp.write("#!/usr/bin/env bash\nset -u\n")
        fp.write("cd /var/tmp/fm-pre-w4-cex-fm31/repo\n")
        fp.write("source scripts/fm_env.sh >/dev/null\n")
        fp.write("cd formal_math\n")
        fp.write(f"PDIR={probe_dir_orb}\n")
        fp.write('echo "=== TEST AESOP ==="\n')
        fp.write('lake env lean -R "$PDIR" "$PDIR/TestAesop.lean" 2>&1; echo "AESOP_RC=$?"\n')
        for name, tac, fname in files:
            fp.write(f'OUT=$(lake env lean -R "$PDIR" "$PDIR/{fname}" 2>&1)\n')
            fp.write('RC=$?\n')
            fp.write('FIRST=$(printf "%s" "$OUT" | head -n 2 | tr "\\n" " ")\n')
            fp.write(f'printf "PROBE|%s|%s|%d|%s\\n" "{name}" "{tac}" "$RC" "$FIRST"\n')

    proc = subprocess.run(
        ["orb", "-m", "ubuntu", "bash", f"{probe_dir_orb}/run_all.sh"],
        capture_output=True,
        text=True,
        check=False,
    )
    log_path = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/logs/tactic-probes.log"
    with open(log_path, "w", encoding="utf-8") as fp:
        fp.write(proc.stdout)
        if proc.stderr:
            fp.write("\n--- STDERR ---\n" + proc.stderr)
    print(proc.stdout)


if __name__ == "__main__":
    main()
