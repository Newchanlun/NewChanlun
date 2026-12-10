#!/usr/bin/env python3
import json
import subprocess
import sys

NEW_HEAD = "0877a9f7b8965d6713f05a45a3d7eea3372c821f"
OUT_JSON = "/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2728/check-runs.json"
REQUIRED = ("ci-ok", "DevSkim", "formal-lab")


def main():
    cmd = [
        "gh", "api", "--paginate",
        f"repos/Newchanlun/NewChanlun/commits/{NEW_HEAD}/check-runs?per_page=100",
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        print(f"gh api failed ({res.returncode}): {res.stderr}", file=sys.stderr)
        sys.exit(2)

    with open(OUT_JSON, "w", encoding="utf-8") as f:
        f.write(res.stdout)

    # Note: --paginate may concatenate multiple JSON objects if >1 page; handle cleanly
    decoder = json.JSONDecoder()
    s = res.stdout.lstrip()
    check_runs = []
    while s:
        obj, idx = decoder.raw_decode(s)
        check_runs.extend(obj.get("check_runs", []))
        s = s[idx:].lstrip()

    by_name = {}
    for c in check_runs:
        name = c.get("name")
        if name in REQUIRED:
            by_name.setdefault(name, []).append(c)

    all_completed = True
    all_pass = True
    summary = {}
    for name in REQUIRED:
        runs = by_name.get(name, [])
        if not runs:
            print(f"{name}: MISSING")
            summary[name] = {"status": "missing"}
            all_completed = False
            all_pass = False
            continue
        # Pick latest by id if multiple
        latest = max(runs, key=lambda x: x["id"])
        app_id = (latest.get("app") or {}).get("id")
        status = latest.get("status")
        conclusion = latest.get("conclusion")
        print(f"{name}: id={latest['id']} status={status} conclusion={conclusion} app_id={app_id}")
        summary[name] = {
            "id": latest["id"],
            "status": status,
            "conclusion": conclusion,
            "app_id": app_id,
            "html_url": latest.get("html_url"),
        }
        if status != "completed":
            all_completed = False
        if not (status == "completed" and conclusion == "success" and app_id == 15368):
            all_pass = False

    pending_others = [c["name"] for c in check_runs if c.get("status") != "completed"]
    print(f"total_check_runs={len(check_runs)} pending_count={len(pending_others)}")
    if pending_others:
        print("pending:", pending_others[:15])

    with open("/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2728/verify_checks_results.json", "w", encoding="utf-8") as f:
        json.dump({"all_completed": all_completed, "all_pass": all_pass, "checks": summary}, f, indent=2, ensure_ascii=False)

    if not all_completed:
        sys.exit(10)  # still running
    sys.exit(0 if all_pass else 1)


if __name__ == "__main__":
    main()
