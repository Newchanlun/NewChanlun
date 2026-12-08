#!/usr/bin/env python3
import json, glob, os

gh_dir = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-closeout-proof-check/gh"
out_dir = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-closeout-proof-check/gh/txt"
os.makedirs(out_dir, exist_ok=True)

for path in sorted(glob.glob(os.path.join(gh_dir, "*.json"))):
    data = json.load(open(path))
    base = os.path.splitext(os.path.basename(path))[0]
    lines = []
    lines.append(f"# {base}: {data.get('title', '')}")
    lines.append(f"URL: {data.get('url', '')}")
    if "mergeCommit" in data and data["mergeCommit"]:
        lines.append(f"mergeCommit: {data['mergeCommit']}")
    if "headRefOid" in data:
        lines.append(f"headRefOid: {data['headRefOid']}")
    lines.append("\n## BODY\n")
    lines.append(data.get("body", "") or "")
    lines.append("\n## COMMENTS\n")
    for i, c in enumerate(data.get("comments", []), 1):
        author = (c.get("author") or {}).get("login", "unknown")
        lines.append(f"### Comment {i} | {c.get('url','')} | {c.get('createdAt','')} | {author}")
        lines.append(c.get("body", "") or "")
        lines.append("")
    if "reviews" in data and data["reviews"]:
        lines.append("\n## REVIEWS\n")
        for i, r in enumerate(data["reviews"], 1):
            author = (r.get("author") or {}).get("login", "unknown")
            lines.append(f"### Review {i} | {r.get('state','')} | {r.get('submittedAt','')} | {author}")
            lines.append(r.get("body", "") or "")
            lines.append("")
    with open(os.path.join(out_dir, base + ".md"), "w") as f:
        f.write("\n".join(lines))
print("Rendered", len(glob.glob(os.path.join(out_dir, "*.md"))), "files")
