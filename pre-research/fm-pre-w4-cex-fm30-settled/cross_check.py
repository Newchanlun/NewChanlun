#!/usr/bin/env python3
"""Cross-check Python exhaustive enumerator against Lean native enumerator."""

import sys
from pathlib import Path

sys.path.insert(0, "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm30-settled")
from enumerate_independent import run_exhaustive

lean_log = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm30-settled/enumerate-lean.log").read_text(encoding="utf-8")
lean_lines = [line.strip() for line in lean_log.splitlines() if line.startswith("Fin ")]

py_lines = []
for n, ml in [(0, 5), (1, 5), (2, 6), (3, 5), (4, 4)]:
    for pol in ("up", "down"):
        st = run_exhaustive(n, ml, pol)
        line = (
            f"Fin {n} len<={ml} policy={pol}: "
            f"hist={st['histories_total']} "
            f"uniqViol={st['span_uniqueness_violations']} "
            f"s1Cmp={st['s1_comparisons']} "
            f"(bothSome={st['s1_both_some_eq']}, strictSome={st['s1_both_some_eq_strict_prefix']}, "
            f"bothNone={st['s1_both_none']}, pSomeFNone={st['s1_prefix_some_full_none']}, "
            f"pNoneFSome={st['s1_prefix_none_full_some']}, neq={st['s1_both_some_neq']}) "
            f"s2Dis={st['s2_disagreements']} "
            f"s3Chk={st['s3_settled_checks']} "
            f"s3Fail={len(st['s3_counterexamples'])} "
            f"s4Chk={st['s4_settled_checks']} "
            f"s4Fail=({st['s4_branch1_fail']},{st['s4_branch2_fail']},{st['s4_branch3_fail']})"
        )
        py_lines.append(line)

assert len(py_lines) == len(lean_lines), f"Line count mismatch: {len(py_lines)} vs {len(lean_lines)}"
mismatches = 0
for p, l in zip(py_lines, lean_lines):
    if p != l:
        print("MISMATCH:")
        print("  PY:  ", p)
        print("  LEAN:", l)
        mismatches += 1
    else:
        print("MATCH:", p)

print(f"\nTotal compared: {len(py_lines)}, mismatches: {mismatches}")
sys.exit(0 if mismatches == 0 else 1)
