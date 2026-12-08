#!/usr/bin/env python3
"""Run trivial tactic probes (rfl, decide, simp, omega, grind, aesop) on all 13 statements of Fm31Stmts.lean."""

from __future__ import annotations
import os
import re
import subprocess

STMTS_PATH = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/inputs/Fm31Stmts.lean"
TACTICS = ["rfl", "decide", "simp", "omega", "grind", "aesop"]


def parse_theorems(src: str) -> list[tuple[str, int, int, str]]:
    """Find each `theorem fm31_... := by sorry` block without touching docstrings or defs."""
    pattern = re.compile(
        r"(theorem\s+(fm31_\w+)\b[\s\S]*?:=\s*by\s+sorry)",
        re.MULTILINE,
    )
    res = []
    for m in pattern.finditer(src):
        res.append((m.group(2), m.start(), m.end(), m.group(1)))
    return res


def main() -> None:
    src = open(STMTS_PATH, encoding="utf-8").read()
    theorems = parse_theorems(src)
    assert len(theorems) == 13, f"Expected 13 theorems, got {len(theorems)}"

    probe_dir_orb = "/var/tmp/fm-pre-w4-cex-fm31/audit/probes2"
    probe_dir_mac = "/Users/silencehan/OrbStack/ubuntu" + probe_dir_orb
    os.makedirs(probe_dir_mac, exist_ok=True)

    files = []
    for idx, (name, start, end, block) in enumerate(theorems):
        for tac in TACTICS:
            new_blk = re.sub(r":=\s*by\s+sorry\s*$", f":= by {tac}", block)
            out_src = src[:start] + new_blk + src[end:]
            fname = f"Probe_{idx:02d}_{name}_{tac}.lean"
            with open(os.path.join(probe_dir_mac, fname), "w", encoding="utf-8") as fp:
                fp.write(out_src)
            files.append((name, tac, fname))

    runner = os.path.join(probe_dir_mac, "run_all.sh")
    with open(runner, "w", encoding="utf-8") as fp:
        fp.write("#!/usr/bin/env bash\nset -u\n")
        fp.write("cd /var/tmp/fm-pre-w4-cex-fm31/repo\n")
        fp.write("source scripts/fm_env.sh >/dev/null\n")
        fp.write("cd formal_math\n")
        fp.write(f"PDIR={probe_dir_orb}\n")
        for name, tac, fname in files:
            fp.write(f'OUT=$(lake env lean -R "$PDIR" "$PDIR/{fname}" 2>&1)\n')
            fp.write('RC=$?\n')
            fp.write('ERRS=$(printf "%s\\n" "$OUT" | grep -E "error:" | head -n 2 | tr "\\n" " ")\n')
            fp.write('SORRIES=$(printf "%s\\n" "$OUT" | grep -c "uses .sorry." || true)\n')
            fp.write(f'printf "PROBE|%s|%s|%d|sorries=%s|%s\\n" "{name}" "{tac}" "$RC" "$SORRIES" "$ERRS"\n')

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
