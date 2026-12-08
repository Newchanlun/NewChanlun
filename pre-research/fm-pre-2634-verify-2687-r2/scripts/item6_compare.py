#!/usr/bin/env python3
"""Compare Item 6 outputs between new_head and new_base."""
import hashlib
import json
import sys
from pathlib import Path

HEAD_DIR = Path("/var/tmp/fm-pre-2634-verify-2687-r2/out-item6-head")
BASE_DIR = Path("/var/tmp/fm-pre-2634-verify-2687-r2/out-item6-base")

EXACT_FILES = [
    "objects.tsv",
    "always.json",
    "classes.json",
    "Candidates.lean",
    "candidates.jsonl",
]

all_ok = True
for name in EXACT_FILES:
    ha = (HEAD_DIR / name).read_bytes()
    hb = (BASE_DIR / name).read_bytes()
    sa = hashlib.sha256(ha).hexdigest()
    sb = hashlib.sha256(hb).hexdigest()
    same = ha == hb
    print(f"EXACT {name}: same={same} bytes={len(ha)}/{len(hb)} sha256={sa}")
    if not same:
        all_ok = False

def strip_probe_ms(path: Path):
    lines = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        obj = json.loads(raw)
        obj.pop("probe_ms", None)
        lines.append(json.dumps(obj, ensure_ascii=False, separators=(",", ":")))
    return lines

ba = strip_probe_ms(HEAD_DIR / "basis.jsonl")
bb = strip_probe_ms(BASE_DIR / "basis.jsonl")
same_basis = ba == bb
print(f"BASIS_STRIP_PROBE_MS: same={same_basis} lines={len(ba)}/{len(bb)}")
if not same_basis:
    all_ok = False
    for idx, (la, lb) in enumerate(zip(ba, bb), 1):
        if la != lb:
            print(f"  first diff line {idx}:\n    head={la}\n    base={lb}")
            break

if not all_ok:
    sys.exit(1)
print("ITEM6_ALL_MATCH_OK")
