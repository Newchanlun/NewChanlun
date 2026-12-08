#!/usr/bin/env python3
import re
from pathlib import Path

root = Path("/tmp/fm-pre-w4-audit-survey-b-src/unpacked/formal_math")
dirs = ["Chan/Audit", "Chan/Defs", "Chan/Hypotheses", "Chan/Proofs", "Chan/Proxy", "ChanDyn", "ChanTest", "ChanExplore"]

terms = [
    r"b16_", r"b20_", r"b22_", r"b23_", r"b31_", r"m19bD0_", r"m14_", r"b36_", r"b37_", r"b38_", r"b42_",
    r"DivergenceObs", r"NestLevelRecord", r"UpTrendCandidate", r"B31PairwiseLeaveCase",
    r"M19bD0StrengthenedPullbackModel", r"SubOscillation",
    r"循环", r"circular", r"不穷尽", r"nonExhaustive", r"empty.*tower", r"空塔", r"silentRule",
    r"D2", r"FM60A-026", r"FM60A-043", r"fm60a", r"AS6"
]
rx = re.compile("|".join(terms), re.IGNORECASE)

by_term_file = {}
for d in dirs:
    p = root / d
    if not p.exists():
        continue
    for f in sorted(p.rglob("*.lean")):
        rel = str(f.relative_to(root))
        for lineno, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            m = rx.search(line)
            if m:
                key = rel
                by_term_file.setdefault(key, []).append((lineno, m.group(0), line.strip()[:140]))

out = []
for rel, hits in sorted(by_term_file.items()):
    out.append(f"=== {rel} ({len(hits)} hits) ===")
    for lineno, tok, txt in hits[:30]:
        out.append(f"  L{lineno} [{tok}]: {txt}")
    if len(hits) > 30:
        out.append(f"  ... ({len(hits)-30} more)")

out_path = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-survey-b/logs/cross-grep.txt")
out_path.write_text("\n".join(out), encoding="utf-8")
print(f"Matched {len(by_term_file)} files. Wrote {out_path}")
for rel, hits in sorted(by_term_file.items()):
    print(f"  {rel}: {len(hits)}")
