#!/usr/bin/env python3
import json

for num in [2626, 2630, 2624]:
    d = json.load(open(f"/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm34/logs/issue-{num}.json"))
    cs = json.load(open(f"/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm34/logs/issue-{num}-comments.json"))
    out_path = f"/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm34/logs/issue-{num}-summary.txt"
    with open(out_path, "w") as f:
        f.write(f"=== ISSUE #{num}: {d['title']} (state={d['state']}) ===\n")
        f.write(f"Comments count: {len(cs)}\n")
        for idx, c in enumerate(cs):
            body = c.get("body", "")
            first_line = body.splitlines()[0] if body.splitlines() else ""
            f.write(f"\n--- Comment #{idx+1} id={c['id']} created={c['created_at']} len={len(body)} ---\n")
            f.write(body + "\n")
    print(f"Issue #{num}: {d['title']} | comments={len(cs)} | wrote {out_path}")
    for idx, c in enumerate(cs):
        body = c.get("body", "")
        first = body.splitlines()[0][:100] if body.splitlines() else ""
        if any(k in body for k in ["对账", "结论", "收尾", "Fm80", "Fm84", "MACD", "大周期", "级别", "基底", "FM-40a"]):
            print(f"  C#{idx+1} (len={len(body)}): {first}")
