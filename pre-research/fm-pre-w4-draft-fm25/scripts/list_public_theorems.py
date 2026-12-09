#!/usr/bin/env python3
import os, re

ROOT = "/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-draft-fm25/formal_math"
FILES = [
    "Chan/Proofs/RhythmBasics.lean",
    "Chan/Proofs/RhythmTimelineBasics.lean",
    "Chan/Proofs/DirectionReadersCoupling.lean",
    "Chan/Proofs/DirectionReadersStructure.lean",
    "Chan/Proofs/DirectionReadersDefs.lean",
    "Chan/Proofs/SecondPointCandidatesDefs.lean",
    "Chan/Proofs/SecondPointCandidatesAgreement.lean",
    "Chan/Proofs/SecondPointCandidatesMirror.lean",
    "Chan/Audit/Cases/Fm82BottomThirdSell.lean",
    "Chan/Audit/Separation/Fm82SecondBuy.lean",
    "Chan/Audit/Separation/Fm82ThirdPoints.lean",
    "Chan/Audit/Separation/Fm82Oscillation.lean",
    "Chan/Audit/Separation/Fm83Turn.lean",
    "ChanTest/Fm10bChoiceSignal.lean",
    "ChanTest/RhythmWitnesses.lean",
    "ChanTest/RhythmTimelineWitnesses.lean",
]

pat = re.compile(r'^(theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z0-9_.\'?]+)')
ns_pat = re.compile(r'^namespace\s+([A-Za-z0-9_.]+)')

for rel in FILES:
    p = os.path.join(ROOT, rel)
    if not os.path.exists(p):
        print(f"MISSING: {rel}")
        continue
    print(f"=== {rel} ===")
    ns = ""
    with open(p, "r", encoding="utf-8") as f:
        for i, line in enumerate(f, 1):
            m_ns = ns_pat.match(line)
            if m_ns:
                ns = m_ns.group(1)
            m = pat.match(line)
            if m:
                kind, name = m.group(1), m.group(2)
                if kind in ("theorem", "lemma"):
                    print(f"  L{i}: {ns}.{name}")
