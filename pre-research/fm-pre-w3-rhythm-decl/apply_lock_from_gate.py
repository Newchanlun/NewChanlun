#!/usr/bin/env python3
"""Update formal_math/statement-lock.json from gate step 7 LOCK_UNLISTED output."""
import json
import re
import sys
from pathlib import Path

if len(sys.argv) != 3:
    raise SystemExit("Usage: apply_lock_from_gate.py <gate_log> <statement_lock_json>")

log_path = Path(sys.argv[1])
lock_path = Path(sys.argv[2])

text = log_path.read_text(encoding="utf-8")

if "LOCK_CHANGED" in text or "LOCK_REMOVED" in text:
    raise SystemExit("ERROR: gate log contains LOCK_CHANGED or LOCK_REMOVED!")

# Format from run.py:
# FM RED env LOCK_UNLISTED formal_math/Chan/Defs/Signal/Rhythm.lean:<name> 现算 <digest>
pat = re.compile(
    r"^FM RED env LOCK_UNLISTED formal_math/Chan/Defs/Signal/Rhythm\.lean:(\S+) 现算 ([0-9a-f]{64})$",
    re.MULTILINE,
)
added = {}
for m in pat.finditer(text):
    name, digest = m.group(1), m.group(2)
    if name in added:
        raise SystemExit(f"ERROR: duplicate LOCK_UNLISTED key: {name}")
    added[name] = digest

# Ensure no other LOCK_UNLISTED lines exist outside Rhythm.lean
all_unlisted = re.findall(r"^FM RED env LOCK_UNLISTED .*$", text, re.MULTILINE)
if len(all_unlisted) != len(added):
    raise SystemExit(
        f"ERROR: found {len(all_unlisted)} LOCK_UNLISTED lines but only {len(added)} matched Rhythm.lean"
    )
if not added:
    raise SystemExit("ERROR: no LOCK_UNLISTED lines found in gate log")

old_data = json.loads(lock_path.read_text(encoding="utf-8"))
for k in added:
    if k in old_data:
        raise SystemExit(f"ERROR: key already exists in old lock: {k}")

new_data = dict(old_data)
new_data.update(added)

lock_path.write_text(
    json.dumps(new_data, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
    encoding="utf-8",
)

print(f"OLD_COUNT={len(old_data)}")
print(f"ADDED_COUNT={len(added)}")
print(f"NEW_COUNT={len(new_data)}")
for k in sorted(added):
    print(f"ADDED {k} {added[k]}")
