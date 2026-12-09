import json
import os
import subprocess
import time
from pathlib import Path

OUT_DIR = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm25/logs")
OUT_DIR.mkdir(parents=True, exist_ok=True)

ISSUES = [2555, 2570]

ENV = os.environ.copy()
ENV["GODEBUG"] = "http2client=0"

def run_gh_api(args, retries=15):
    for attempt in range(1, retries + 1):
        try:
            return subprocess.check_output(["gh", "api"] + args, env=ENV)
        except subprocess.CalledProcessError:
            if attempt == retries:
                raise
            time.sleep(1.0)

for num in ISSUES:
    out_path = OUT_DIR / f"issue-{num}.md"
    if out_path.exists():
        print(f"Exists #{num}")
        continue
    issue_raw = run_gh_api([f"repos/Newchanlun/NewChanlun/issues/{num}"])
    issue = json.loads(issue_raw)
    comments_raw = run_gh_api(["--paginate", f"repos/Newchanlun/NewChanlun/issues/{num}/comments"])
    text = comments_raw.decode("utf-8").strip()
    comments = []
    if text.startswith("["):
        decoder = json.JSONDecoder()
        idx = 0
        while idx < len(text):
            while idx < len(text) and text[idx].isspace():
                idx += 1
            if idx >= len(text):
                break
            chunk, end = decoder.raw_decode(text, idx)
            comments.extend(chunk)
            idx = end

    lines = [
        f"# Issue #{num}: {issue.get('title', '')}",
        f"State: {issue.get('state')} | Created: {issue.get('created_at')} | Updated: {issue.get('updated_at')}",
        f"Labels: {[l['name'] for l in issue.get('labels', [])]}",
        "",
        "## Body",
        issue.get("body") or "(empty)",
        "",
        f"## Comments ({len(comments)})",
    ]
    for i, c in enumerate(comments, 1):
        lines.append(f"\n### Comment {i} (id={c.get('id')}, url={c.get('html_url')}, author={c.get('user', {}).get('login')}, created={c.get('created_at')})")
        lines.append(c.get("body") or "")
    out_path.write_text("\n".join(lines), encoding="utf-8")
    print(f"Fetched #{num}: {len(comments)} comments -> {out_path}")
