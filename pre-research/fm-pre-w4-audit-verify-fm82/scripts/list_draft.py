#!/usr/bin/env python3
import json
import subprocess
import sys

REF = "f166def29868cd2c2c5ff03d04868f6b3bfb1ec8"
ROOT = "pre-research/fm-pre-w4-audit-draft-fm82/draft/formal_math"

def walk(path):
    out = subprocess.check_output(
        ["gh", "api", f"repos/Newchanlun/NewChanlun/contents/{path}?ref={REF}"],
        text=True,
    )
    items = json.loads(out)
    files = []
    for item in items:
        if item["type"] == "dir":
            files.extend(walk(item["path"]))
        else:
            files.append(item["path"])
    return files

for f in sorted(walk(ROOT)):
    print(f)
