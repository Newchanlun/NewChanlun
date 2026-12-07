#!/usr/bin/env python3
"""Verify old statement-lock.json keys/values are 100% unchanged and print added keys."""
import json
import subprocess
import sys
from pathlib import Path

if len(sys.argv) != 3:
    raise SystemExit("Usage: verify_lock_diff.py <repo> <base_sha>")

repo = Path(sys.argv[1])
base_sha = sys.argv[2]

old_raw = subprocess.check_output(
    ["git", "-C", str(repo), "show", f"{base_sha}:formal_math/statement-lock.json"]
)
new_raw = (repo / "formal_math" / "statement-lock.json").read_bytes()

old_data = json.loads(old_raw)
new_data = json.loads(new_raw)

removed = sorted(set(old_data) - set(new_data))
changed = sorted(k for k in old_data if k in new_data and old_data[k] != new_data[k])
added = sorted(set(new_data) - set(old_data))

expected_fmt = (
    json.dumps(new_data, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
).encode("utf-8")
fmt_ok = new_raw == expected_fmt

print(f"base_keys={len(old_data)}")
print(f"head_keys={len(new_data)}")
print(f"removed={len(removed)}")
print(f"changed={len(changed)}")
print(f"added={len(added)}")
print(f"format_ok={fmt_ok}")

if removed or changed or not fmt_ok:
    print("VERIFY_FAIL", file=sys.stderr)
    sys.exit(1)

for k in added:
    print(f"+ {k}: {new_data[k]}")
print("VERIFY_OK")
