"""独审监督进程替身。只生成测试协议，不发模型请求。"""
import json
import os
import re
import subprocess
import sys
import uuid
from pathlib import Path

isolation_contract = ("2" if os.environ.get("SANDCASTLE_APPARMOR_ABSENT") == "accept" else "1") * 64

if sys.argv[1:] == ["--admission-only"]:  # 部署准入替身：controller=cwd 的 HEAD；.git/fake-admission 可注入失败或换镜像
    head = subprocess.run(["git", "rev-parse", "HEAD"], capture_output=True, text=True, check=True).stdout.strip()
    override = Path(".git/fake-admission").read_text().strip() if Path(".git/fake-admission").exists() else ""
    if override == "fail":
        sys.exit(2)
    print(json.dumps({"controller_code_head": head, "image_id": override or "sha256:" + "1" * 64,
                      "isolation_contract": isolation_contract}))
    sys.exit(0)
folder = Path(sys.argv[sys.argv.index("--output-dir") + 1])
launch = json.loads((folder / "launch.json").read_text())
runs = folder.parents[1]
with open(runs / "launches", "a") as log:
    log.write(launch["model"] + "\n")
verifier = folder.name.startswith("verifier-")
per_model = runs / f"fake-mode-{launch['model']}"
mode_file = per_model if per_model.exists() or verifier else runs / "fake-mode"
mode, _, flag = (mode_file.read_text().strip() if mode_file.exists() else
                 "VERIFIED" if verifier else "PASS").partition(":")
session = str(uuid.uuid4())
if verifier and flag == "duplicate-session":
    finder = next(p for p in folder.parent.glob("*/receipt.json") if p.parent != folder)
    session = json.loads(finder.read_text())["session_id"]
prompt = launch["prompt"]
command = re.search(r"先单独执行一条命令 (git diff --no-ext-diff --no-textconv [a-f0-9]{40} [a-f0-9]{40})", prompt)
assert command
diff = command[1].split()[1:]
read = f"/bin/bash -lc 'git {' '.join(diff)}'"
patch = subprocess.run(["git", "-C", launch["checkout"], *diff], capture_output=True, text=True, check=True).stdout
tool = [] if flag == "notool" else [  # 「BLOCK:notool」等：零工具调用的审查员（#1968）
    {"type": "item.completed", "item": {"type": "command_execution", "command": read, "aggregated_output": patch,
                                        "status": "completed", "exit_code": 0}}]
if verifier:
    fixture = runs / "fake-verify"
    overrides = json.loads(fixture.read_text()) if fixture.exists() else {}
    candidates = json.loads(prompt.split("逐条查证候选列表中的 finding_id：", 1)[1].splitlines()[0])
    findings = overrides if isinstance(overrides, list) else [
        json.dumps({"finding_id": row["finding_id"], "status": overrides.get(row["finding_id"], "成立"),
                    "evidence": "app.py:1 测试代码事实"}, ensure_ascii=False) for row in candidates
    ]
else:
    fixture = runs / f"fake-findings-{launch['model']}"
    if not fixture.exists():
        fixture = runs / "fake-findings"
    findings = json.loads(fixture.read_text()) if fixture.exists() else []
    if not fixture.exists() and mode == "BLOCK":
        findings = [json.dumps({"severity": "重要", "location": "app.py:1", "category": "bug",
                                "scenario": "测试阻断发现"}, ensure_ascii=False)]
status = {"BLOCK": "blocked", "PASS": "completed", "VERIFIED": "completed"}.get(mode, "failed")
output = {"status": status, "summary": f"VERDICT: {mode}", "findings": findings, "validation": ["测试替身"]}
fence = (folder.parents[1] / "fake-fence").read_text().strip() if (folder.parents[1] / "fake-fence").exists() else ""
text = json.dumps(output)
if fence == "nonstring":  # agent_message.text 不是字符串（结构化内容）
    text = output  # type: ignore[assignment]
elif fence:  # whole：整段一个围栏；prose：围栏前有说明文字
    text = ("结论如下\n" if fence == "prose" else "") + "```json\n" + text + "\n```"
events = [{"type": "thread.started", "thread_id": session}, *tool,
          {"type": "item.completed", "item": {"type": "agent_message", "text": text}},
          {"type": "turn.completed"}]
(folder / "events.jsonl").write_text("\n".join(json.dumps(e) for e in events) + "\n")
(folder / "session.jsonl").write_text(json.dumps({"type": "session_meta", "payload": {"id": session}}) + "\n")
record = {**launch, "status": "completed", "sandbox": "docker-read-only", "exit_code": 0, "container_closed": True,
          "image_id": "sha256:" + "1" * 64, "isolation_contract": isolation_contract,
          "container_id": launch["launch_id"].replace("-", ""),
          "usage": {"input_tokens": 100, "commands": len(tool), "reported": True},
          "filesystem": {"source_write": "EROFS", "git_write": "EROFS", "host_read": "ENOENT", "state_write": "ENOENT"},
          "session_id": session, "turn_completed": True, "result": output,
          "before": {"head": launch["head_sha"], "branch": "HEAD", "status": ""},
          "after": {"head": launch["head_sha"], "branch": "HEAD", "status": ""}}
(folder / "receipt.tmp").write_text(json.dumps(record))
os.replace(folder / "receipt.tmp", folder / "receipt.json")
