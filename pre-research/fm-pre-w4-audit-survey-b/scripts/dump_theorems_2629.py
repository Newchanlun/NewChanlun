#!/usr/bin/env python3
import re
from pathlib import Path

root = Path("/tmp/fm-pre-w4-audit-survey-b-src/unpacked/formal_math")
files = [
    "ChanTest/DynamicsCrossingWitnesses.lean",
    "ChanTest/Closeout2322Witnesses.lean",
    "ChanTest/Fm2556ExtremeRefWitnesses.lean",
    "ChanTest/Fm2556InternalBranchWitnesses.lean",
    "ChanTest/Fm2556NestedAndLimitsWitnesses.lean",
    "ChanTest/Fm2556Replay2479Witnesses.lean",
    "ChanTest/Fm2556SmallToBigWitnesses.lean",
    "ChanTest/Closeout2320Witnesses.lean",
    "ChanTest/Fm2555BridgeFramesWitnesses.lean",
    "ChanTest/Fm2555CouplingWitnesses.lean",
    "ChanTest/Fm2597SmallToBigWitnesses.lean",
    "ChanTest/Closeout2322Regressions.lean",
]

THM_RE = re.compile(r'^(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma)\s+([A-Za-z0-9_.\']+)')
NS_RE = re.compile(r'^namespace\s+([A-Za-z0-9_.]+)')
END_RE = re.compile(r'^end(?:\s+([A-Za-z0-9_.]+))?\s*$')
SEC_RE = re.compile(r'^section(?:\s+([A-Za-z0-9_.]+))?')

out = []
for rel in files:
    f = root / rel
    lines = f.read_text(encoding="utf-8").splitlines()
    stack = []
    out.append(f"\n================ {rel} ================")
    i = 0
    while i < len(lines):
        raw = lines[i]
        m_ns = NS_RE.match(raw)
        if m_ns:
            stack.append(("ns", m_ns.group(1).split(".")))
            i += 1
            continue
        m_sec = SEC_RE.match(raw)
        if m_sec:
            stack.append(("sec", [m_sec.group(1)] if m_sec.group(1) else []))
            i += 1
            continue
        m_end = END_RE.match(raw)
        if m_end:
            if stack:
                stack.pop()
            i += 1
            continue
        m_thm = THM_RE.match(raw)
        if m_thm:
            name = m_thm.group(2)
            ns = [p for k, parts in stack if k == "ns" for p in parts]
            fqn = ".".join(ns + [name])
            sig_lines = [raw]
            j = i + 1
            while j < len(lines) and ":= by" not in sig_lines[-1] and " :=" not in sig_lines[-1] and j - i < 15:
                sig_lines.append(lines[j])
                j += 1
            sig = " ".join(s.strip() for s in sig_lines)
            if ":=" in sig:
                sig = sig.split(":=", 1)[0].strip()
            out.append(f"  L{i+1}: {fqn}")
            out.append(f"      {sig[:300]}")
        i += 1

out_path = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-survey-b/logs/theorems-2629.txt")
out_path.write_text("\n".join(out), encoding="utf-8")
print(f"Wrote {len(out)} lines to {out_path}")
