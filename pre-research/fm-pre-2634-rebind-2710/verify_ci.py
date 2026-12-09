#!/usr/bin/env python3
import json
import subprocess
import sys

CHECK_RUNS_FILE = "/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2710/check-runs.json"
LOG_FILE = "/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2710/formal-lab-job.log"

with open(CHECK_RUNS_FILE, "r", encoding="utf-8") as f:
    data = json.load(f)

runs = data.get("check_runs", [])
print(f"total_count={data.get('total_count')} fetched={len(runs)}")

targets = ["ci-ok", "DevSkim", "formal-lab"]
found = {t: [] for t in targets}
for r in runs:
    name = r.get("name")
    if name in found:
        found[name].append({
            "id": r.get("id"),
            "status": r.get("status"),
            "conclusion": r.get("conclusion"),
            "app_id": (r.get("app") or {}).get("id"),
            "app_slug": (r.get("app") or {}).get("slug"),
            "html_url": r.get("html_url"),
        })

item5_ok = True
formal_lab_job_id = None
for t in targets:
    entries = found[t]
    print(f"check {t}: count={len(entries)} entries={json.dumps(entries, ensure_ascii=False)}")
    valid = [e for e in entries if e["app_id"] == 15368 and e["status"] == "completed" and e["conclusion"] == "success"]
    if not valid:
        item5_ok = False
    elif t == "formal-lab":
        formal_lab_job_id = valid[0]["id"]

if formal_lab_job_id is None:
    print("ERROR: formal-lab job id not found")
    sys.exit(1)

r_log = subprocess.run(
    ["gh", "run", "view", "--repo", "Newchanlun/NewChanlun", "--job", str(formal_lab_job_id), "--log"],
    capture_output=True,
    text=True,
)
print(f"fetch formal-lab job {formal_lab_job_id} logs: rc={r_log.returncode} bytes={len(r_log.stdout)}")
with open(LOG_FILE, "w", encoding="utf-8") as f:
    f.write(r_log.stdout)

if r_log.returncode != 0:
    print(r_log.stderr)
    item5_ok = False
else:
    log_text = r_log.stdout
    needles = [
        "LAB GREEN OK 368",
        "LAB SELFTEST GREEN 45/45",
        '{"selftest":"通过"}',
    ]
    for n in needles:
        matches = [line for line in log_text.splitlines() if n in line]
        print(f"needle {n!r}: count={len(matches)}")
        for m in matches[:3]:
            print(f"  {m}")
        if not matches:
            item5_ok = False

    # Also verify '{"selftest":"通过"}' is the last line of sm.py selftest output
    lines = log_text.splitlines()
    for i, line in enumerate(lines):
        if "sm.py selftest" in line:
            print(f"sm.py selftest context around line {i+1}:")
            for j in range(i, min(i + 25, len(lines))):
                print(f"  L{j+1}: {lines[j]}")

print(f"ITEM 5 RESULT: {'PASS' if item5_ok else 'BLOCK'}")
