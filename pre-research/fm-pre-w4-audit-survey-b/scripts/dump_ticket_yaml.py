#!/usr/bin/env python3
import yaml
from pathlib import Path

root = Path("/tmp/fm-pre-w4-audit-survey-b-src/unpacked/formal_math")
data = yaml.safe_load((root / "formalization.yaml").read_text(encoding="utf-8"))
entries = {e["id"]: e for e in (data["entries"] if isinstance(data, dict) else data)}

hist_lines = (root / "HISTORY.md").read_text(encoding="utf-8").splitlines()
hist_map = {}
for idx, line in enumerate(hist_lines, 1):
    for i in range(1, 47):
        tag = f"B-{i}"
        if f"| {tag} |" in line or f"| **{tag}** |" in line or line.startswith(f"| {tag} "):
            hist_map[tag] = (idx, line[:400])

groups = [
    ("2629", range(15, 24)),
    ("2630", range(24, 41)),
    ("2631", range(41, 47)),
]

out_dir = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-survey-b/logs")
for ticket, rng in groups:
    buf = []
    for i in rng:
        bid = f"B-{i}"
        e = entries[bid]
        buf.append(f"=== {bid}: {e.get('title')} ===")
        buf.append(f"disposition: {e.get('disposition')}")
        buf.append(f"audit_status: {e.get('audit_status')}")
        buf.append(f"target_audit_status: {e.get('target_audit_status')}")
        buf.append(f"target_modules: {e.get('target_modules')}")
        buf.append(f"literal_lean_defs: {e.get('literal_lean_defs')}")
        buf.append(f"exact_proposition: {e.get('exact_proposition')}")
        buf.append(f"history_revision: {e.get('history_revision')}")
        if e.get("notes"):
            buf.append(f"notes: {e.get('notes')}")
        if bid in hist_map:
            hl, ht = hist_map[bid]
            buf.append(f"HISTORY.md:{hl}: {ht}")
        buf.append("")
    (out_dir / f"yaml-ticket-{ticket}.txt").write_text("\n".join(buf), encoding="utf-8")
print("Done.")
