#!/usr/bin/env python3
"""Run individual trivial tactic probes (rfl, decide, simp, omega, grind, aesop) on the 2 original and 2 replacement appended statements."""

import pathlib
import subprocess

LOG_DIR = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm32/logs")
LOG_DIR.mkdir(parents=True, exist_ok=True)
SCRATCH = pathlib.Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-rev-fm32/repo/formal_math/ScratchProbe.lean")

TACTICS = ["rfl", "decide", "simp", "omega", "grind", "aesop"]

STMTS = [
    (
        "orig_merged",
        """theorem probe_stmt (h6 : fm32HasSixOrdered P) (r : PenRule)
    (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (MergedBar P)) (i : Nat),
      IsInclusionFree h ∧ i + k < h.length ∧
      (fm32MergedSettledPenEndingAt r tie (h.take (i + k + 1)) i).isSome ∧
      fm32MergedHasPivotAt r tie (h.take (i + k + 1)) i = true ∧
      fm32MergedHasPivotAt r tie h i = false ∧
      parsePens r h tie = [] := by
  {tac}""",
    ),
    (
        "orig_raw",
        """theorem probe_stmt (h6 : fm32HasSixOrdered P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (Bar P)) (i : Nat),
      i + k < h.length ∧
      (fm32RawSettledPenEndingAtEnd policy r tie (h.take (i + k + 1)) i).isSome ∧
      fm32RawHasPivotAtEnd policy r tie (h.take (i + k + 1)) i = true ∧
      fm32RawHasPivotAtEnd policy r tie h i = false ∧
      parsePens r (klineNormalize policy h) tie = [] := by
  {tac}""",
    ),
    (
        "repl_merged",
        """theorem probe_stmt (h6 : fm32HasSixOrdered P) (r : PenRule)
    (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (MergedBar P)) (i d : Nat),
      IsInclusionFree h ∧ k ≤ d ∧ i + d < h.length ∧
      (fm32MergedSettledPenEndingAt r tie (h.take (i + d + 1)) i).isSome ∧
      fm32MergedHasPivotAt r tie (h.take (i + d + 1)) i = true ∧
      fm32MergedHasPivotAt r tie h i = false ∧
      parsePens r h tie = [] := by
  {tac}""",
    ),
    (
        "repl_raw",
        """theorem probe_stmt (h6 : fm32HasSixOrdered P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (Bar P)) (i d : Nat),
      k ≤ d ∧ i + d < h.length ∧
      (fm32RawSettledPenEndingAtEnd policy r tie (h.take (i + d + 1)) i).isSome ∧
      fm32RawHasPivotAtEnd policy r tie (h.take (i + d + 1)) i = true ∧
      fm32RawHasPivotAtEnd policy r tie h i = false ∧
      parsePens r (klineNormalize policy h) tie = [] := by
  {tac}""",
    ),
]

HEADER = """import Chan.Proofs.PenBasics
import Aesop

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path Chan.Proofs.PenBasics

variable {P : Type*} [LinearOrder P]
"""

lines = []
for name, tmpl in STMTS:
    for tac in TACTICS:
        imp = "import Aesop\n" if tac == "aesop" else ""
        src = (
            "import Chan.Proofs.PenBasics\n"
            + imp
            + "open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path Chan.Proofs.PenBasics\n"
            + "variable {P : Type*} [LinearOrder P]\n\n"
            + tmpl.format(tac=tac)
            + "\n"
        )
        SCRATCH.write_text(src, encoding="utf-8")
        proc = subprocess.run(
            [
                "orb", "-m", "ubuntu", "bash", "-c",
                "cd /var/tmp/fm-pre-w4-rev-fm32/repo/formal_math && source ../scripts/fm_env.sh >/dev/null && lake env lean ScratchProbe.lean",
            ],
            capture_output=True,
            text=True,
        )
        status = "CLOSED (UNEXPECTED!)" if proc.returncode == 0 else "FAILED (expected)"
        first_err = ""
        for ln in (proc.stdout + "\n" + proc.stderr).splitlines():
            if "error" in ln:
                first_err = ln.strip()
                break
        msg = f"{name:12s} | {tac:6s} | rc={proc.returncode} | {status} | {first_err}"
        print(msg, flush=True)
        lines.append(msg)

(LOG_DIR / "probes.log").write_text("\n".join(lines) + "\n", encoding="utf-8")
