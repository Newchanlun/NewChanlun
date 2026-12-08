#!/usr/bin/env python3
import hashlib
import pathlib
import subprocess
import sys

OUT_DIR = pathlib.Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-rev-fm32/inputs")
OUT_DIR.mkdir(parents=True, exist_ok=True)

ITEMS = [
    (
        "Fm32Stmts.revised.lean",
        "pack/w4-stmts/draft/Fm32Stmts.revised.lean",
        "98405b01b2573d0cc2fc731f9c48944db45128ed",
        "4083687d05abbc09e3f511ebb257b37b56b5edcd175ac61cf5ed218be0b38f42",
    ),
    (
        "Fm32Witnesses.revised.lean",
        "pack/w4-stmts/draft/Fm32Witnesses.revised.lean",
        "98405b01b2573d0cc2fc731f9c48944db45128ed",
        "5e472f3c4658e38bfd425e1eb3dd9a22037de399c6df80a75e0b25e538ad881d",
    ),
    (
        "Fm32Stmts.draft.lean",
        "pack/w4-stmts/draft/Fm32Stmts.lean",
        "8ad2a9594647c0644f09829004ed243b8058a4c8",
        None,
    ),
    (
        "Fm32Witnesses.draft.lean",
        "pack/w4-stmts/draft/Fm32Witnesses.lean",
        "8ad2a9594647c0644f09829004ed243b8058a4c8",
        None,
    ),
    (
        "cex_REPORT.md",
        "pack/w4-stmts/cex-local/fm32/REPORT.md",
        "98405b01b2573d0cc2fc731f9c48944db45128ed",
        None,
    ),
    (
        "draft_REPORT.md",
        "pre-research/fm-pre-w4-draft-fm32/REPORT.md",
        "a026de91a3369ab39625d72e1ad69f44e097b88a",
        None,
    ),
]

ok = True
for local_name, repo_path, ref, expected_sha in ITEMS:
    url = f"repos/Newchanlun/NewChanlun/contents/{repo_path}?ref={ref}"
    data = subprocess.check_output(["gh", "api", url, "-H", "Accept: application/vnd.github.raw"])
    sha = hashlib.sha256(data).hexdigest()
    (OUT_DIR / local_name).write_bytes(data)
    status = "OK"
    if expected_sha is not None and sha != expected_sha:
        status = f"MISMATCH (expected {expected_sha})"
        ok = False
    print(f"{local_name}: {len(data)} bytes, sha256={sha} [{status}]")

if not ok:
    sys.exit(1)
