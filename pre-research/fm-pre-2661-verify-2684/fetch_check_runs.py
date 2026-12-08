#!/usr/bin/env python3
import json
import subprocess
from pathlib import Path

CASES = [
    ("2641", "269ce23235c469365f6875a94839a75a064e62ee"),
    ("2644", "8dde87bbca74145fbdba18cfb15e7f07f040dfad"),
    ("2654-1", "830a08c6f89e0e3f517ebab09b8d7575071ba0eb"),
    ("2654-2", "a678c5b9e3a9e049758f71e818785a24cf7f303c"),
    ("2663", "26292422fe785e2aa55f3d2f84108f5b239c3e40"),
    ("2665", "6791ac5798a6eeb72720beafa5fb1c03445d801e"),
    ("2671", "427d01c8ba32a8fdb7a045214638fed1d11a00e8"),
    ("2681", "fdb3cdfc7a699a10103bf3c71ea8fee320b126ca"),
]

out = {}
for label, sha in CASES:
    res = subprocess.run(
        ["gh", "api", f"repos/Newchanlun/NewChanlun/commits/{sha}/check-runs?per_page=100"],
        capture_output=True, text=True, check=True,
    )
    data = json.loads(res.stdout)
    runs = []
    for r in data.get("check_runs", []):
        if r.get("name") in ("ci-ok", "DevSkim", "formal-math-pr"):
            runs.append({
                "id": r.get("id"),
                "name": r.get("name"),
                "status": r.get("status"),
                "conclusion": r.get("conclusion"),
                "app_id": (r.get("app") or {}).get("id"),
                "app_slug": (r.get("app") or {}).get("slug"),
                "completed_at": r.get("completed_at"),
            })
    out[label] = {"sha": sha, "total_count": data.get("total_count"), "selected": runs}

Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2661-verify-2684/check_runs.json").write_text(
    json.dumps(out, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
)
print(json.dumps(out, ensure_ascii=False, indent=2))
