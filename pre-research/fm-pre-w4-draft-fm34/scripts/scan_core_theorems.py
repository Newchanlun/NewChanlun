#!/usr/bin/env python3
import os, re, glob

ROOT = "/var/tmp/fm-pre-w4-draft-fm34/repo/formal_math"

def list_public_theorems(rel_path):
    path = os.path.join(ROOT, rel_path)
    lines = open(path, encoding="utf-8").read().splitlines()
    res = []
    ns = []
    in_public = True
    for idx, line in enumerate(lines, 1):
        m_ns = re.match(r"^\s*namespace\s+(\S+)", line)
        if m_ns:
            ns.append(m_ns.group(1))
        m_end = re.match(r"^\s*end\s+(\S+)", line)
        if m_end and ns:
            ns.pop()
        m = re.match(r"^(?:@\S+\s+)*theorem\s+(\S+)", line)
        if m:
            sig_lines = [line]
            j = idx
            while j < len(lines) and ":=" not in sig_lines[-1] and len(sig_lines) < 12:
                sig_lines.append(lines[j])
                j += 1
            sig = " ".join(s.strip() for s in sig_lines)
            if ":=" in sig:
                sig = sig[:sig.index(":=")].strip()
            res.append((idx, ".".join(ns) + "." + m.group(1) if ns else m.group(1), sig))
    return res

key_files = [
    "Chan/Proofs/CanonicalTowerBase.lean",
    "Chan/Proofs/CanonicalTowerExistence.lean",
    "Chan/Proofs/CanonicalTowerHistory.lean",
    "Chan/Proofs/LevelTowerBasics.lean",
    "Chan/Proofs/TrendTypeBasics.lean",
    "Chan/Proofs/CenterBasics.lean",
    "Chan/Proofs/SegLandPipeline.lean",
    "Chan/Proofs/SegmentBasics.lean",
    "Chan/Proofs/SegmentBasicsMain.lean",
    "Chan/Proofs/PenBasics.lean",
    "Chan/Proofs/FractalBasics.lean",
    "Chan/Proofs/KlineBasics.lean",
    "Chan/Proofs/AltBasics.lean",
    "Chan/Proofs/HistoryBasics.lean",
    "Chan/Proofs/LivenessBasics.lean",
]

for rf in key_files:
    thms = list_public_theorems(rf)
    print(f"\n=== {rf} ({len(thms)} public theorems) ===")
    for idx, name, sig in thms:
        if any(k in sig for k in ["BaseInterface", "BaseOutput", "segmentBase", "fractalDirectBase", "klineOverlapBase", "tickBase", "AltSeq", "LevelTower", "LocalCanonicalDecomp", "CanonicalDecomp", "History", "extract"]):
            print(f"  L{idx}: {name}")
            print(f"    {sig[:200]}")
