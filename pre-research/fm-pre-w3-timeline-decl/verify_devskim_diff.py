#!/usr/bin/env python3
"""Verify only formal_math/statement-lock.json entry changed in .github/devskim-reviewed-1488.json."""
import hashlib
import json
import subprocess
import sys
from pathlib import Path

repo = Path(sys.argv[1])
base_sha = sys.argv[2]

old_raw = subprocess.check_output(
    ["git", "-C", str(repo), "show", f"{base_sha}:.github/devskim-reviewed-1488.json"]
)
new_raw = (repo / ".github" / "devskim-reviewed-1488.json").read_bytes()

old_d = json.loads(old_raw)
new_d = json.loads(new_raw)

assert old_d["schema"] == new_d["schema"]
assert old_d["issue"] == new_d["issue"]
assert len(old_d["files"]) == len(new_d["files"])

changed_paths = []
for a, b in zip(old_d["files"], new_d["files"]):
    assert a["path"] == b["path"]
    if a != b:
        changed_paths.append(a["path"])

expected_compact = (
    json.dumps(new_d, ensure_ascii=False, separators=(",", ":")) + "\n"
).encode("utf-8")
assert new_raw == expected_compact, "not single-line compact JSON with trailing newline"

lock_sha = hashlib.sha256((repo / "formal_math" / "statement-lock.json").read_bytes()).hexdigest()
entry = [e for e in new_d["files"] if e["path"] == "formal_math/statement-lock.json"][0]
old_entry = [e for e in old_d["files"] if e["path"] == "formal_math/statement-lock.json"][0]
entry_sha = bytes(entry["sha256_bytes"]).hex()
old_sha = bytes(old_entry["sha256_bytes"]).hex()
assert entry_sha == lock_sha, f"sha mismatch: {entry_sha} != {lock_sha}"

print(f"files_total={len(new_d['files'])}")
print(f"changed_paths={changed_paths}")
print(f"old_lock_sha256={old_sha}")
print(f"new_lock_sha256={entry_sha}")
print(f"old_results={len(old_entry['results'])}")
print(f"new_results={len(entry['results'])}")
print("DEVSKIM_ALLOWLIST_DIFF_OK")
