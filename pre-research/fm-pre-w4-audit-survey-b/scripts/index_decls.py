#!/usr/bin/env python3
import re, json
from pathlib import Path

root = Path("/tmp/fm-pre-w4-audit-survey-b-src/unpacked/formal_math")
dirs = ["Chan/Audit", "Chan/Defs", "Chan/Hypotheses", "Chan/Proofs", "Chan/Proxy", "ChanDyn", "ChanTest", "ChanExplore"]

DECL_RE = re.compile(
    r'^(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*'
    r'(theorem|lemma|def|abbrev|structure|inductive|class|opaque|axiom|example)\s+'
    r'([A-Za-z0-9_.\'\u0080-\uffff]+)?'
)
NS_RE = re.compile(r'^namespace\s+([A-Za-z0-9_.]+)')
END_RE = re.compile(r'^end(?:\s+([A-Za-z0-9_.]+))?\s*$')
SEC_RE = re.compile(r'^section(?:\s+([A-Za-z0-9_.]+))?')

records = []
for d in dirs:
    p = root / d
    if not p.exists():
        continue
    for f in sorted(p.rglob("*.lean")):
        rel = str(f.relative_to(root))
        stack = []  # list of (kind, parts)
        lines = f.read_text(encoding="utf-8").splitlines()
        in_block_comment = 0
        for lineno, raw in enumerate(lines, 1):
            # rough block comment tracking
            s = raw.strip()
            if s.startswith("/-"):
                in_block_comment += s.count("/-") - s.count("-/")
                continue
            if in_block_comment > 0:
                in_block_comment += s.count("/-") - s.count("-/")
                continue
            if s.startswith("--"):
                continue
            m_ns = NS_RE.match(raw)
            if m_ns:
                stack.append(("ns", m_ns.group(1).split(".")))
                continue
            m_sec = SEC_RE.match(raw)
            if m_sec:
                stack.append(("sec", [m_sec.group(1)] if m_sec.group(1) else []))
                continue
            m_end = END_RE.match(raw)
            if m_end:
                if stack:
                    stack.pop()
                continue
            m_decl = DECL_RE.match(raw)
            if m_decl:
                kind = m_decl.group(1)
                name = m_decl.group(2) or "<example>"
                ns_parts = []
                for k, parts in stack:
                    if k == "ns":
                        ns_parts.extend(parts)
                fqn = ".".join(ns_parts + [name]) if name != "<example>" else (".".join(ns_parts) + ".<example>")
                records.append({
                    "file": rel,
                    "line": lineno,
                    "kind": kind,
                    "name": name,
                    "fqn": fqn,
                    "raw": raw[:200],
                })

out_path = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-survey-b/logs/decl-index.json")
out_path.write_text(json.dumps(records, ensure_ascii=False, indent=2), encoding="utf-8")
print(f"Indexed {len(records)} declarations across {len(dirs)} dirs.")
by_top = {}
for r in records:
    top = "/".join(r["file"].split("/")[:2]) if r["file"].startswith("Chan/") else r["file"].split("/")[0]
    by_top[top] = by_top.get(top, 0) + 1
for k, v in sorted(by_top.items()):
    print(f"  {k}: {v}")
