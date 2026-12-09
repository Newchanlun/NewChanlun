#!/usr/bin/env python3
import json
import subprocess
import sys

NEW_HEAD = "f3f4335d354c33be2bd18d054143282b58dabc6b"
REQUIRED = ("ci-ok", "DevSkim", "formal-lab")


def main():
    cmd = [
        "gh",
        "api",
        "--paginate",
        f"repos/Newchanlun/NewChanlun/commits/{NEW_HEAD}/check-runs?per_page=100",
    ]
    res = subprocess.run(cmd, capture_output=True, text=True, check=False)
    if res.returncode != 0:
        print(f"gh api failed: rc={res.returncode}\n{res.stderr}", file=sys.stderr)
        sys.exit(2)

    # --paginate may concatenate multiple JSON objects if >1 page
    decoder = json.JSONDecoder()
    text = res.stdout.strip()
    idx = 0
    runs = []
    while idx < len(text):
        while idx < len(text) and text[idx].isspace():
            idx += 1
        if idx >= len(text):
            break
        obj, end = decoder.raw_decode(text, idx)
        runs.extend(obj.get("check_runs", []))
        idx = end

    by_name = {}
    for r in runs:
        name = r.get("name")
        if name in REQUIRED:
            by_name.setdefault(name, []).append(
                {
                    "id": r.get("id"),
                    "name": name,
                    "app_id": (r.get("app") or {}).get("id"),
                    "status": r.get("status"),
                    "conclusion": r.get("conclusion"),
                    "started_at": r.get("started_at"),
                    "completed_at": r.get("completed_at"),
                }
            )

    summary = {"head": NEW_HEAD, "required": by_name, "all_present": True, "all_completed": True, "all_passed": True}
    for name in REQUIRED:
        entries = by_name.get(name, [])
        if not entries:
            summary["all_present"] = False
            summary["all_completed"] = False
            summary["all_passed"] = False
            continue
        # Latest run by id
        latest = max(entries, key=lambda x: x["id"] or 0)
        if latest["status"] != "completed":
            summary["all_completed"] = False
            summary["all_passed"] = False
        elif latest["app_id"] != 15368 or latest["conclusion"] != "success":
            summary["all_passed"] = False

    print(json.dumps(summary, ensure_ascii=False, indent=2))
    if not summary["all_completed"]:
        sys.exit(10)
    sys.exit(0 if summary["all_passed"] else 1)


if __name__ == "__main__":
    main()
