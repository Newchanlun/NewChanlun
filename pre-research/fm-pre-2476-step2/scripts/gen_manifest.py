#!/usr/bin/env python3
from pathlib import Path
import hashlib

root = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2476-step2")

# 1. Verify all 56 baseline files and write baseline-after.sha256
before = (root / "baseline-before.sha256").read_text(encoding="utf-8").splitlines()
after_lines = []
for line in before:
    if not line.strip():
        continue
    exp_sha, rel = line.split(None, 1)
    rel = rel.strip()
    data = (root / rel).read_bytes()
    sha = hashlib.sha256(data).hexdigest()
    assert sha == exp_sha, f"Baseline drift: {rel}"
    after_lines.append(f"{sha}  {rel}")
(root / "baseline-after.sha256").write_text("\n".join(after_lines) + "\n", encoding="utf-8")

# 2. Compute sha256 for all new / task-produced source, script, sample, and log artifacts
artifact_paths = [
    "lean.sh",
    "rebuild.py",
    "baseline-before.sha256",
    "baseline-after.sha256",
    "samples_2476_step2.txt",
    "formal_math/ChanExplore/CleanSplit2476/Defs.lean",
    "formal_math/ChanExplore/CleanSplit2476/Laws.lean",
    "formal_math/ChanExplore/CleanSplit2476/Relations.lean",
    "formal_math/ChanExplore/CleanSplit2476/Witnesses.lean",
    "formal_math/ChanExplore/CleanSplit2476/CrossCheck.lean",
    "formal_math/ChanExplore/CleanSplit2476/AuditAllAxioms.lean",
    "scripts/check_baseline.py",
    "scripts/parse_btc.py",
    "scripts/measure_2476_step2.cpp",
    "scripts/measure_2476_step2.cpp.txt",
    "scripts/gen_crosscheck.py",
    "scripts/hygiene_check.py",
    "scripts/extract_theorems.py",
    "scripts/gen_manifest.py",
    "logs/baseline-verify.log",
    "logs/baseline-after-verify.log",
    "logs/baseline-build.log",
    "logs/clean-build.log",
    "logs/axioms.log",
    "logs/hygiene.log",
    "logs/btc-parse.log",
    "logs/btc-segs.txt",
    "logs/market.log",
    "logs/measure.log",
    "logs/exh05_len14.log",
    "logs/samples-export.log",
    "logs/witness-search.log",
]

art_lines = []
for rel in artifact_paths:
    fp = root / rel
    assert fp.exists(), f"Missing artifact: {rel}"
    sha = hashlib.sha256(fp.read_bytes()).hexdigest()
    sz = fp.stat().st_size
    art_lines.append((sha, sz, rel))

(root / "artifacts.sha256").write_text(
    "\n".join(f"{sha}  {rel}" for sha, _, rel in art_lines) + "\n",
    encoding="utf-8",
)
print(f"Wrote baseline-after.sha256 ({len(after_lines)} files) and artifacts.sha256 ({len(art_lines)} files)")
for sha, sz, rel in art_lines:
    print(f"| `{rel}` | {sz} | `{sha}` |")
