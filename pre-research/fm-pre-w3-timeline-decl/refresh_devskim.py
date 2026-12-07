#!/usr/bin/env python3
"""Refresh .github/devskim-reviewed-1488.json for changed files only, preserving all other entries."""
import hashlib
import json
import sys
from pathlib import Path

if len(sys.argv) != 4:
    raise SystemExit("Usage: refresh_devskim.py <repo> <sarif_path> <target_relpath>")

repo = Path(sys.argv[1])
sarif_path = Path(sys.argv[2])
target_rel = sys.argv[3]

allow_path = repo / ".github" / "devskim-reviewed-1488.json"
old_allow = json.loads(allow_path.read_text(encoding="utf-8"))
sarif = json.loads(sarif_path.read_text(encoding="utf-8"))


def result_identity(res):
    raw = json.dumps(res, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    return list(hashlib.sha256(raw).digest())


by_file = {}
for run in sarif.get("runs", []):
    for res in run.get("results", []):
        loc = res.get("locations", [{}])[0].get("physicalLocation", {})
        uri = loc.get("artifactLocation", {}).get("uri", "?")
        rule = res.get("ruleId", "?")
        by_file.setdefault(uri, []).append({"rule": rule, "identity_bytes": result_identity(res)})

print("SARIF findings by file:")
for uri, items in sorted(by_file.items()):
    rules = sorted({x["rule"] for x in items})
    print(f"  {uri}: count={len(items)} rules={rules}")

other_files = [u for u in by_file if u != target_rel]
if other_files:
    print(f"WARNING: findings in other scanned files: {other_files}", file=sys.stderr)

target_bytes = (repo / target_rel).read_bytes()
target_sha256_bytes = list(hashlib.sha256(target_bytes).digest())
target_results = by_file.get(target_rel, [])
if not target_results:
    raise SystemExit(f"ERROR: expected findings in {target_rel}, got 0")

new_files = []
replaced = 0
for entry in old_allow["files"]:
    if entry["path"] == target_rel:
        replaced += 1
        new_files.append({
            "path": target_rel,
            "sha256_bytes": target_sha256_bytes,
            "results": target_results,
        })
    else:
        new_files.append(entry)

if replaced != 1:
    raise SystemExit(f"ERROR: expected 1 existing entry for {target_rel}, found {replaced}")

new_allow = {
    "schema": old_allow["schema"],
    "issue": old_allow["issue"],
    "files": new_files,
}

allow_path.write_text(
    json.dumps(new_allow, ensure_ascii=False, separators=(",", ":")) + "\n",
    encoding="utf-8",
)

print(f"UPDATED {target_rel}: sha256={hashlib.sha256(target_bytes).hexdigest()} results={len(target_results)}")
