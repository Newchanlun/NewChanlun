#!/usr/bin/env python3
"""Run trivial tactic probes (rfl, decide, simp, omega, grind, aesop) on each of the 4 theorems."""

import subprocess
import sys
from pathlib import Path

THEOREMS = [
    (
        "fm30SettledRangeAtEnd_causal_one",
        """theorem fm30SettledRangeAtEnd_causal_one (policy : InitIncludePolicy) :
    DelayedCausal (fm30SettledRangeAtEnd (P := P) policy) 1 := by
  {tactic}""",
    ),
    (
        "fm30SettledRangeAtEnd_not_causal_zero",
        """theorem fm30SettledRangeAtEnd_not_causal_zero [Nontrivial P] (policy : InitIncludePolicy) :
    ¬ DelayedCausal (fm30SettledRangeAtEnd (P := P) policy) 0 := by
  {tactic}""",
    ),
    (
        "fm30Settled_getElem_append",
        """theorem fm30Settled_getElem_append (policy : InitIncludePolicy) (xs ys : History (Bar P))
    (j : Nat) (a : MergedBar P)
    (ha : (klineNormalize policy xs).dropLast[j]? = some a) :
    (klineNormalize policy (xs ++ ys)).dropLast[j]? = some a := by
  {tactic}""",
    ),
    (
        "fm30Settled_getElem_end_window",
        """theorem fm30Settled_getElem_end_window (policy : InitIncludePolicy) (h : History (Bar P))
    (j : Nat) (a : MergedBar P)
    (ha : (klineNormalize policy h).dropLast[j]? = some a) :
    a.source.last + 1 < h.length ∧
      (klineNormalize policy (h.take (a.source.last + 1))).dropLast[j]? = none ∧
      (klineNormalize policy (h.take (a.source.last + 2))).dropLast[j]? = some a := by
  {tactic}""",
    ),
]

TACTICS = ["rfl", "decide", "simp", "omega", "grind", "aesop"]

HEADER = """module

public import Chan.Proofs.Fm30SettledStmts
public import Aesop

@[expose] public section

namespace ProbeCheck

open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path Chan.Proofs.KlineBasics

variable {P : Type*} [LinearOrder P]

"""

FOOTER = """

end ProbeCheck
"""

def main() -> None:
    fm_dir = Path("/var/tmp/fm-pre-w4-cex-fm30-settled/repo/formal_math")
    tmp_file = fm_dir / "ChanTest" / "ProbeTmp.lean"
    summary_lines = []
    detail_lines = []
    try:
        for thm_name, template in THEOREMS:
            row = []
            for tac in TACTICS:
                src = HEADER + template.format(tactic=tac) + FOOTER
                tmp_file.write_text(src, encoding="utf-8")
                proc = subprocess.run(
                    ["lake", "env", "lean", str(tmp_file)],
                    cwd=str(fm_dir),
                    capture_output=True,
                    text=True,
                    timeout=120,
                )
                ok = proc.returncode == 0
                status = "PASS" if ok else f"FAIL(rc={proc.returncode})"
                row.append(f"{tac}:{status}")
                detail_lines.append(f"=== {thm_name} | {tac} | {status} ===")
                out = (proc.stdout + "\n" + proc.stderr).strip()
                detail_lines.append(out[:1500])
                detail_lines.append("")
                print(f"{thm_name} | {tac} -> {status}", flush=True)
            summary_lines.append(f"{thm_name}: " + ", ".join(row))
    finally:
        if tmp_file.exists():
            tmp_file.unlink()

    out_dir = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm30-settled")
    (out_dir / "probes-summary.log").write_text("\n".join(summary_lines) + "\n", encoding="utf-8")
    (out_dir / "probes-detail.log").write_text("\n".join(detail_lines) + "\n", encoding="utf-8")
    print("\nSUMMARY:")
    for line in summary_lines:
        print(line)

if __name__ == "__main__":
    main()
