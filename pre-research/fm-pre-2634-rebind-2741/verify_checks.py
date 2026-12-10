from __future__ import annotations

import json
import subprocess
from pathlib import Path

OUT = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2634-rebind-2741")
HEAD = "cb04557d2b90f31fbae77be87ceda34666fb91a3"
REQUIRED = ("ci-ok", "DevSkim", "formal-lab")
ENDPOINT = f"repos/Newchanlun/NewChanlun/commits/{HEAD}/check-runs?per_page=100"
command = ["gh", "api", "--paginate", ENDPOINT]
result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
(OUT / "check-runs-final.json").write_bytes(result.stdout)
log = [
    "$ " + " ".join(command),
    f"退出码：{result.returncode}",
]
if result.stderr:
    log.append(result.stderr.decode("utf-8", errors="replace"))
if result.returncode != 0:
    (OUT / "checks-verify.log").write_text("\n".join(log) + "\n", encoding="utf-8")
    raise SystemExit(result.returncode)

text = result.stdout.decode("utf-8")
decoder = json.JSONDecoder()
documents = []
position = 0
while position < len(text):
    while position < len(text) and text[position].isspace():
        position += 1
    if position >= len(text):
        break
    document, position = decoder.raw_decode(text, position)
    documents.append(document)
runs = [run for document in documents for run in document.get("check_runs", [])]
summary = {}
failed = []
for name in REQUIRED:
    candidates = [run for run in runs if run.get("name") == name]
    valid = [
        run for run in candidates
        if run.get("app", {}).get("id") == 15368
        and run.get("status") == "completed"
        and run.get("conclusion") == "success"
    ]
    summary[name] = [
        {
            "id": run.get("id"),
            "app_id": run.get("app", {}).get("id"),
            "status": run.get("status"),
            "conclusion": run.get("conclusion"),
            "html_url": run.get("html_url"),
        }
        for run in candidates
    ]
    if len(valid) != 1:
        failed.append(name)
    else:
        log.append(
            f"{name}：通过，check-run ID {valid[0]['id']}，App 15368，completed/success"
        )
summary["required_checks_pass"] = not failed
summary["failed_or_missing"] = failed
(OUT / "checks-summary.json").write_text(
    json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
)
log.append(f"三项检查整体通过：{not failed}")
(OUT / "checks-verify.log").write_text("\n".join(log) + "\n", encoding="utf-8")
print(json.dumps(summary, ensure_ascii=False, indent=2))
raise SystemExit(0 if not failed else 1)
