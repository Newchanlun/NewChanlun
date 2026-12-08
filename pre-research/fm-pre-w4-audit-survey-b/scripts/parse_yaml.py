#!/usr/bin/env python3
import yaml, json, sys
from pathlib import Path

root = Path("/tmp/fm-pre-w4-audit-survey-b-src/unpacked/formal_math")
yaml_path = root / "formalization.yaml"
text = yaml_path.read_text(encoding="utf-8")
data = yaml.safe_load(text)

entries = data["entries"] if isinstance(data, dict) and "entries" in data else data
target_ids = {f"B-{i}" for i in range(15, 47)}

lines = text.splitlines()
id_lines = {}
for idx, line in enumerate(lines, 1):
    s = line.strip()
    if s.startswith("- id:") or s.startswith("id:"):
        val = s.split(":", 1)[1].strip().strip('"').strip("'")
        id_lines[val] = idx

out = []
for e in entries:
    eid = e.get("id")
    if eid in target_ids:
        out.append({
            "id": eid,
            "yaml_line": id_lines.get(eid),
            "title": e.get("title"),
            "disposition": e.get("disposition"),
            "audit_status": e.get("audit_status"),
            "target_audit_status": e.get("target_audit_status"),
            "literal_lean_defs": e.get("literal_lean_defs"),
            "target_modules": e.get("target_modules"),
            "exact_proposition": (e.get("exact_proposition") or "")[:300],
            "history_revision": (e.get("history_revision") or "")[:300],
            "notes": (e.get("notes") or "")[:300],
            "extra_keys": [k for k in e.keys() if k not in {
                "id","title","disposition","audit_status","target_audit_status",
                "literal_lean_defs","target_modules","exact_proposition",
                "history_revision","citations","notes"
            }],
        })

out_path = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-survey-b/logs/yaml-b15-b46.json")
out_path.write_text(json.dumps(out, ensure_ascii=False, indent=2), encoding="utf-8")
print(f"Wrote {len(out)} entries to {out_path}")
for item in out:
    print(f"{item['id']} (L{item['yaml_line']}): disp={item['disposition']} | audit={item['audit_status']} -> {item['target_audit_status']} | lit={len(item['literal_lean_defs'] or [])} | mods={item['target_modules']}")
