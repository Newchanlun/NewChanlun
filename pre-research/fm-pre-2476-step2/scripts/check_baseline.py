#!/usr/bin/env python3
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import hashlib, subprocess, sys

root = Path(__file__).resolve().parent.parent
ref = "405fb24662acd41e689149b9f3dd318ab6b2e6e9"
manifest = root / "baseline-before.sha256"
entries = []
for line in manifest.read_text(encoding="utf-8").splitlines():
    if not line.strip():
        continue
    sha, rel = line.split(None, 1)
    entries.append((sha, rel.strip()))

def check(item):
    expected_sha, rel = item
    fp = root / rel
    local_bytes = fp.read_bytes()
    local_sha = hashlib.sha256(local_bytes).hexdigest()
    assert local_sha == expected_sha, f"Local SHA mismatch for {rel}"
    raw = subprocess.check_output([
        "gh", "api",
        f"repos/Newchanlun/NewChanlun/contents/{rel}?ref={ref}",
        "-H", "Accept: application/vnd.github.raw",
    ])
    assert local_bytes == raw, f"GitHub raw mismatch for {rel}"
    return f"OK {local_sha}  {rel}"

with ThreadPoolExecutor(4) as ex:
    results = list(ex.map(check, entries))

for r in results:
    print(r)
print(f"VERIFIED_BASELINE_TOTAL={len(results)} REF={ref}")
