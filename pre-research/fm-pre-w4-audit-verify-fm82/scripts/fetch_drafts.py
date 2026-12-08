#!/usr/bin/env python3
import hashlib
import subprocess
import sys

REF = "f166def29868cd2c2c5ff03d04868f6b3bfb1ec8"
EXPECTED = {
    "Chan/Audit/Cases/Fm82BottomThirdSell.lean": "fa8a41ef71b62903866e38f33c93999c135d85842cc267448869cee07faf4ff5",
    "Chan/Audit/Cases/Fm82Lesson54.lean": "cff98fbc582c5512a202766f9effd7e4b8d2e6510de12181d3f3f3135b09df10",
    "Chan/Audit/Math/Fm82ThirdPointRefutation.lean": "01ded19048c3eb9927a8f35dcae4beed2f39c7234037a1b7c9469b191b4000f2",
    "Chan/Audit/Separation/Fm82Oscillation.lean": "da6ab09c315af12da5362134da568b2ff6eb436258a9bdf7ddc0052bb67e998a",
    "Chan/Audit/Separation/Fm82SecondBuy.lean": "96d3c14d18ecee477e255dd99a40f9f32fe11e576ef1286dc543243f52ffac12",
    "Chan/Audit/Separation/Fm82ThirdPoints.lean": "2c32b41bf2ccab4970a7c7cab677f86cf8b647531e1fcc9f062fcb83e39efa29",
    "Chan/Audit/Separation/Fm82WeakSafety.lean": "f5254e8e90da55054151be07238e03a70ea1149f9fb8e2d65431f1db1d95c149",
}

all_ok = True
for rel, exp in EXPECTED.items():
    api_path = f"pre-research/fm-pre-w4-audit-draft-fm82/draft/formal_math/{rel}"
    data = subprocess.check_output(
        ["gh", "api", f"repos/Newchanlun/NewChanlun/contents/{api_path}?ref={REF}", "-H", "Accept: application/vnd.github.raw"]
    )
    actual = hashlib.sha256(data).hexdigest()
    ok = (actual == exp)
    if not ok:
        all_ok = False
    dest = f"/var/tmp/fm-pre-w4-audit-verify-fm82/draft/formal_math/{rel}"
    subprocess.run(
        ["orb", "-m", "ubuntu", "bash", "-lc", f'mkdir -p "$(dirname "{dest}")" && cat > "{dest}"'],
        input=data,
        check=True,
    )
    print(f"{'MATCH' if ok else 'MISMATCH'}\t{actual}\t{rel}")

sys.exit(0 if all_ok else 1)
