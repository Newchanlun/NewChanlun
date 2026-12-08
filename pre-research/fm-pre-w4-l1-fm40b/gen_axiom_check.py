#!/usr/bin/env python3
"""Generate a temporary Lean file outside the repo to check #print axioms on all 60+23 theorems."""
import re
from pathlib import Path

FROZEN = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm40b/frozen/Fm40bFrozen.lean")
WITNESS = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm40b/frozen/Fm40bWitnesses.lean")
OUT = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm40b/AxiomCheck.lean")

f_thms = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", FROZEN.read_text(encoding="utf-8"), re.MULTILINE)
w_thms = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", WITNESS.read_text(encoding="utf-8"), re.MULTILINE)

lines = [
    "import Chan.Proofs.StructImpulseBasics",
    "import ChanTest.StructImpulseWitnesses",
    "",
]
for t in f_thms:
    lines.append(f"#print axioms Chan.Proofs.StructImpulseBasics.{t}")
for t in w_thms:
    lines.append(f"#print axioms ChanTest.StructImpulseWitnesses.{t}")

OUT.write_text("\n".join(lines) + "\n", encoding="utf-8")
print(f"Generated {OUT} with {len(f_thms)} proof theorems + {len(w_thms)} witness theorems")
