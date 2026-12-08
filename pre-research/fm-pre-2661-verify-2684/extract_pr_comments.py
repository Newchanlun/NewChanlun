#!/usr/bin/env python3
import json
from pathlib import Path

BASE = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2661-verify-2684")
PRS = [2641, 2644, 2654, 2663, 2665, 2671, 2681]

for num in PRS:
    data = json.loads((BASE / f"pr-{num}.json").read_text(encoding="utf-8"))
    print("=" * 80)
    print(f"PR #{num}: {data['title']} | state={data['state']} | base={data['baseRefName']}({data['baseRefOid']}) | head={data['headRefOid']}")
    print(f"mergeCommit={data.get('mergeCommit')} | commits_count={len(data.get('commits', []))}")
    for c in data.get("commits", []):
        msg = c.get("messageHeadline", "")
        print(f"  commit {c['oid'][:12]} {msg}")
    for idx, cm in enumerate(data.get("comments", []), 1):
        body = cm.get("body", "")
        first_line = body.splitlines()[0] if body.splitlines() else ""
        if "重绑定" in body or "独立验收" in body or "独立评审" in body or "PASS" in body or "BLOCK" in body:
            print(f"\n  --- Comment #{idx} ({cm.get('url', '')}) created={cm.get('createdAt', '')} ---")
            print(body)
