#!/usr/bin/env python3
import re
from pathlib import Path

frozen_p = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm30/Fm30Frozen.lean").read_text(encoding="utf-8")
names = re.findall(r"^(?:def|theorem)\s+([A-Za-z0-9_']+)\b", frozen_p, re.M)
assert len(names) == 29

checks = "\n".join([
    "set_option pp.universes true",
    "set_option pp.binderTypes true",
] + [f"#check @Chan.Proofs.KlineBasics.{n}" for n in names])

Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm30/sig_frozen.lean").write_text(
    frozen_p + "\n" + checks + "\n", encoding="utf-8"
)
Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm30/sig_actual.lean").write_text(
    "import Chan.Proofs.KlineBasics\n" + checks + "\n", encoding="utf-8"
)
print("Wrote sig_frozen.lean and sig_actual.lean")
