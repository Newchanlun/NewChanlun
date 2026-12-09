#!/usr/bin/env python3
import os, re, glob

ROOT = "/var/tmp/fm-pre-w4-draft-fm34/repo/formal_math"

def scan_theorems():
    pats = [
        "BaseInterface", "BaseOutput", "BaseLevel", "BaseTag",
        "segmentBase", "fractalDirectBase", "klineOverlapBase", "tickBase",
        "directPivots", "priceRuns", "rangeStep"
    ]
    print("=== 1. Theorems mentioning BaseInterface/BaseOutput/BaseLevel/BaseTag/4-bases ===")
    for folder in ["Chan/Defs", "Chan/Proofs", "Chan/Audit", "ChanTest"]:
        for path in sorted(glob.glob(os.path.join(ROOT, folder, "**/*.lean"), recursive=True)):
            rel = os.path.relpath(path, ROOT)
            text = open(path, encoding="utf-8").read()
            if not any(p in text for p in pats):
                continue
            lines = text.splitlines()
            ns = []
            for idx, line in enumerate(lines, 1):
                m_ns = re.match(r"^\s*namespace\s+(\S+)", line)
                if m_ns:
                    ns.append(m_ns.group(1))
                m_end = re.match(r"^\s*end\s+(\S+)", line)
                if m_end and ns:
                    ns.pop()
                m_thm = re.match(r"^(?:@\S+\s+)*(?:private\s+)?(theorem|lemma)\s+(\S+)", line)
                if m_thm:
                    # capture signature up to :=
                    sig_lines = [line]
                    j = idx
                    while j < len(lines) and ":=" not in sig_lines[-1] and len(sig_lines) < 15:
                        sig_lines.append(lines[j])
                        j += 1
                    sig = " ".join(s.strip() for s in sig_lines)
                    hits = [p for p in pats if p in sig]
                    if hits:
                        priv = "private " if line.startswith("private") else ""
                        full_ns = ".".join(ns)
                        print(f"{rel}:{idx}: {priv}{m_thm.group(1)} {full_ns}.{m_thm.group(2)} | hits={hits}")
                        print(f"    {sig[:220]}")

    print("\n=== 2. Check all files in Chan/Defs/Level and Chan/Proofs mentioning BaseInterface or extractor ===")
    for folder in ["Chan/Defs", "Chan/Proofs"]:
        for path in sorted(glob.glob(os.path.join(ROOT, folder, "**/*.lean"), recursive=True)):
            rel = os.path.relpath(path, ROOT)
            text = open(path, encoding="utf-8").read()
            if "BaseInterface" in text or "BaseOutput" in text or "BaseLevel" in text or "BaseTag" in text:
                print("FILE WITH Base*:", rel)

scan_theorems()
