#!/usr/bin/env python3
import hashlib
import io
import re
import subprocess
import sys
import tarfile
from pathlib import Path

ROOT = Path("/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-bridge")
RESEARCH = ROOT / "research"
STEP6_EXPLORE = Path("/Volumes/AgentStorage/fm/tmp/fm33-pre-2474-step6/research/ChanExplore")
REPO = "/Users/silencehan/Projects/NewChanlun"
BASE_COMMIT = "56f70b38e3fe81603b9c17deff0d778587386483"

def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()

# 1. Verify every mainline file in research/ against git archive
raw_tar = subprocess.check_output(
    ["git", "-C", REPO, "archive", BASE_COMMIT, "formal_math"]
)
archive_files = {}
with tarfile.open(fileobj=io.BytesIO(raw_tar), mode="r:") as tf:
    for m in tf.getmembers():
        if not m.isfile():
            continue
        rel = Path(m.name).relative_to("formal_math")
        if rel.parts[0] in ("sources", "verification"):
            continue
        archive_files[rel] = tf.extractfile(m).read()

checked_main = 0
mismatches = []
missing = []
for rel, expected_bytes in sorted(archive_files.items()):
    fp = RESEARCH / rel
    if not fp.exists():
        missing.append(str(rel))
        continue
    actual_bytes = fp.read_bytes()
    if actual_bytes != expected_bytes:
        mismatches.append(str(rel))
    checked_main += 1

print(f"MAINLINE_CHECK checked={checked_main} missing={len(missing)} mismatches={len(mismatches)}")
if missing or mismatches:
    print("MISSING:", missing)
    print("MISMATCHES:", mismatches)
    sys.exit(1)

# 2. Check extra files in research/ outside .lake
extra_files = []
for p in sorted(RESEARCH.rglob("*")):
    if not p.is_file() or p.is_symlink():
        continue
    rel = p.relative_to(RESEARCH)
    if rel.parts[0] == ".lake":
        continue
    if rel not in archive_files:
        extra_files.append(rel)

step6_ref = []
new_files = []
for rel in extra_files:
    if rel.parts[0] == "ChanExplore" and len(rel.parts) == 2:
        ref = STEP6_EXPLORE / rel.name
        if ref.exists():
            assert (RESEARCH / rel).read_bytes() == ref.read_bytes(), f"Ref mismatch: {rel}"
            step6_ref.append(str(rel))
        else:
            new_files.append(str(rel))
    else:
        print(f"UNEXPECTED_EXTRA: {rel}")
        sys.exit(1)

print(f"EXTRA_FILES step6_ref={len(step6_ref)} new_files={new_files}")

# 3. Static hygiene scan on new Lean files
FORBIDDEN = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\baxiom\b", "axiom"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"\bextern\b", "extern"),
    (r"\bpartial\b", "partial"),
]

hits = []
for rel in new_files:
    fp = RESEARCH / rel
    lines = fp.read_text(encoding="utf-8").splitlines()
    print(f"NEW_FILE {rel} lines={len(lines)} sha256={sha256_bytes(fp.read_bytes())}")
    for idx, line in enumerate(lines, 1):
        for pat, name in FORBIDDEN:
            if re.search(pat, line):
                hits.append((rel, idx, name, line.strip()))

print(f"HYGIENE_HITS count={len(hits)}")
for h in hits:
    print("  HIT:", h)
if hits:
    sys.exit(1)
