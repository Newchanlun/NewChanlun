#!/usr/bin/env python3
import json
import subprocess
import sys
from pathlib import Path

HEAD = "424c8be18cb40e472d97c055ff43427ba0881c70"
REQUIRED = ["ci-ok", "DevSkim", "formal-lab"]
OUT_JSON = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2723/check-runs.json")


def main():
    cmd = [
        "gh",
        "api",
        "--paginate",
        f"repos/Newchanlun/NewChanlun/commits/{HEAD}/check-runs?per_page=100",
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    if proc.returncode != 0:
        print(json.dumps({"rc": proc.returncode, "stderr": proc.stderr}, ensure_ascii=False))
        return 2

    # gh api --paginate may output concatenated JSON objects if multiple pages
    decoder = json.JSONDecoder()
    text = proc.stdout.strip()
    pos = 0
    all_runs = []
    pages = []
    while pos < len(text):
        obj, end = decoder.raw_decode(text, pos)
        pages.append(obj)
        all_runs.extend(obj.get("check_runs", []))
        pos = end
        while pos < len(text) and text[pos].isspace():
            pos += 1

    OUT_JSON.write_text(json.dumps({"total_count": len(all_runs), "check_runs": all_runs}, ensure_ascii=False, indent=2))

    summary = {}
    all_done = True
    all_pass = True
    for name in REQUIRED:
        matches = [r for r in all_runs if r.get("name") == name and (r.get("app") or {}).get("id") == 15368]
        # pick latest by id if multiple
        matches.sort(key=lambda r: r.get("id", 0), reverse=True)
        if not matches:
            summary[name] = {"present": False}
            all_done = False
            all_pass = False
        else:
            r = matches[0]
            status = r.get("status")
            conclusion = r.get("conclusion")
            summary[name] = {
                "present": True,
                "id": r.get("id"),
                "app_id": (r.get("app") or {}).get("id"),
                "status": status,
                "conclusion": conclusion,
                "html_url": r.get("html_url"),
                "count_same_name_app": len(matches),
            }
            if status != "completed":
                all_done = False
                all_pass = False
            elif conclusion != "success":
                all_pass = False

    in_progress = [
        {"name": r.get("name"), "status": r.get("status"), "id": r.get("id")}
        for r in all_runs
        if r.get("status") != "completed"
    ]
    print(
        json.dumps(
            {
                "rc": 0,
                "all_done": all_done,
                "all_pass": all_pass,
                "required": summary,
                "other_non_completed_count": len(in_progress),
            },
            ensure_ascii=False,
            indent=2,
        )
    )
    if not all_done:
        return 10
    return 0 if all_pass else 1


if __name__ == "__main__":
    sys.exit(main())
