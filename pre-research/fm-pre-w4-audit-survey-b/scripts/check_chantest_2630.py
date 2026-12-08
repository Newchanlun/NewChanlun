#!/usr/bin/env python3
import re
from pathlib import Path

root = Path("/tmp/fm-pre-w4-audit-survey-b-src/unpacked/formal_math")
files = [
    "ChanTest/Fm10bPerfect.lean",
    "ChanTest/CleanSplitWitnesses.lean",
    "ChanTest/RhythmWitnesses.lean",
    "ChanTest/RhythmTimelineWitnesses.lean",
    "ChanTest/Fm10dBaseRegressions.lean",
    "ChanTest/Fm10dBaseRegressionsB.lean",
]
THM_RE = re.compile(r'^(?:(?:protected|noncomputable)\s+)*(theorem|lemma)\s+([A-Za-z0-9_.\']+)')
for rel in files:
    f = root / rel
    lines = f.read_text(encoding="utf-8").splitlines()
    hits = []
    for i, raw in enumerate(lines, 1):
        m = THM_RE.match(raw)
        if m:
            hits.append((i, m.group(2), raw[:140]))
    print(f"\n=== {rel} ({len(hits)} public thms) ===")
    for i, name, raw in hits[:25]:
        print(f"  L{i}: {name} | {raw}")
    if len(hits) > 25:
        print(f"  ... ({len(hits)-25} more)")
