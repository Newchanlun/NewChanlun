#!/usr/bin/env python3
"""Run trivial tactic probes on the 6 replacement theorems + 4 suggested addition theorems."""

from __future__ import annotations
import os
import re
import subprocess

REVISED_PATH = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/Fm31Stmts.revised.lean"
ADDITIONS_PATH = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/Fm31Stmts.additions.lean"
TACTICS = ["rfl", "decide", "simp", "omega", "grind", "aesop"]
NEW_REVISED_NAMES = {
    "fm31_merged_output_append",
    "fm31_merged_countUpTo_causal_one",
    "fm31_raw_settled_hasCenter_causal_one",
    "fm31_raw_settled_kind_causal_one",
    "fm31_raw_settled_extreme_causal_one",
    "fm31_raw_settled_countUpToEnd_causal_one",
}


def parse_theorems(src: str) -> list[tuple[str, int, int, str]]:
    pattern = re.compile(r"(theorem\s+(fm31_\w+)\b[\s\S]*?:=\s*by\s+sorry)", re.MULTILINE)
    return [(m.group(2), m.start(), m.end(), m.group(1)) for m in pattern.finditer(src)]


def main() -> None:
    pdir_orb = "/var/tmp/fm-pre-w4-cex-fm31/audit_revised/probes"
    pdir_mac = "/Users/silencehan/OrbStack/ubuntu" + pdir_orb
    os.makedirs(pdir_mac, exist_ok=True)

    rev_src = open(REVISED_PATH, encoding="utf-8").read()
    add_src = open(ADDITIONS_PATH, encoding="utf-8").read()

    jobs = []
    for name, s, e, blk in parse_theorems(rev_src):
        if name not in NEW_REVISED_NAMES:
            continue
        for tac in TACTICS:
            new_blk = re.sub(r":=\s*by\s+sorry\s*$", f":= by {tac}", blk)
            fname = f"Rev_{name}_{tac}.lean"
            with open(os.path.join(pdir_mac, fname), "w", encoding="utf-8") as fp:
                fp.write(rev_src[:s] + new_blk + rev_src[e:])
            jobs.append(("revised", name, tac, fname, 12))

    for name, s, e, blk in parse_theorems(add_src):
        for tac in TACTICS:
            new_blk = re.sub(r":=\s*by\s+sorry\s*$", f":= by {tac}", blk)
            fname = f"Add_{name}_{tac}.lean"
            with open(os.path.join(pdir_mac, fname), "w", encoding="utf-8") as fp:
                fp.write(add_src[:s] + new_blk + add_src[e:])
            jobs.append(("additions", name, tac, fname, 3))

    runner = os.path.join(pdir_mac, "run_new_probes.sh")
    with open(runner, "w", encoding="utf-8") as fp:
        fp.write("#!/usr/bin/env bash\nset -u\n")
        fp.write("cd /var/tmp/fm-pre-w4-cex-fm31/repo\n")
        fp.write("source scripts/fm_env.sh >/dev/null\n")
        fp.write("cd formal_math\n")
        fp.write("ADIR=/var/tmp/fm-pre-w4-cex-fm31/audit_revised\n")
        fp.write(f"PDIR={pdir_orb}\n")
        fp.write('LP="$ADIR:$(lake env printenv LEAN_PATH)"\n')
        for kind, name, tac, fname, exp_sorries in jobs:
            fp.write(f'OUT=$(LEAN_PATH="$LP" lake env lean -R "$PDIR" "$PDIR/{fname}" 2>&1)\n')
            fp.write('RC=$?\n')
            fp.write('SORRIES=$(printf "%s\\n" "$OUT" | grep -c "uses .sorry." || true)\n')
            fp.write('ERRS=$(printf "%s\\n" "$OUT" | grep -E "error:" | head -n 1 | tr "\\n" " ")\n')
            fp.write(f'printf "NEWPROBE|%s|%s|%s|%d|sorries=%s/%d|%s\\n" "{kind}" "{name}" "{tac}" "$RC" "$SORRIES" "{exp_sorries}" "$ERRS"\n')

    proc = subprocess.run(
        ["orb", "-m", "ubuntu", "bash", f"{pdir_orb}/run_new_probes.sh"],
        capture_output=True,
        text=True,
        check=False,
    )
    log_path = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/logs/tactic-probes-new.log"
    with open(log_path, "w", encoding="utf-8") as fp:
        fp.write(proc.stdout)
        if proc.stderr:
            fp.write("\n--- STDERR ---\n" + proc.stderr)
    lines = [ln for ln in proc.stdout.splitlines() if ln.startswith("NEWPROBE|")]
    ok_zero = [ln for ln in lines if "|0|" in ln]
    print(f"Total new probes: {len(lines)}, one-step closed: {len(ok_zero)}")
    for ln in ok_zero:
        print("  CLOSED:", ln)
    bad_sorry = [ln for ln in lines if not any(f"sorries={n}/{n}|" in ln for n in (12, 3))]
    print(f"Unexpected sorry counts: {len(bad_sorry)}")
    for ln in bad_sorry[:10]:
        print("  BAD:", ln)


if __name__ == "__main__":
    main()
