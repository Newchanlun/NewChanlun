"""独审监督进程替身。只生成测试协议，不发模型请求。"""
import json
import os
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
with open(folder.parents[1] / "launches", "a") as log:
    log.write(launch["model"] + "\n")
per_model = folder.parents[1] / f"fake-mode-{launch['model']}"  # 按模型覆盖，造混合结论
mode_file = per_model if per_model.exists() else folder.parents[1] / "fake-mode"
mode, _, flag = (mode_file.read_text().strip() if mode_file.exists() else "PASS").partition(":")
session = str(uuid.uuid4())
diff = ["diff", "--no-ext-diff", "--no-textconv", launch["merge_base_sha"], launch["head_sha"]]
read = f"/bin/bash -lc 'git {' '.join(diff)}'"
patch = subprocess.run(["git", "-C", launch["checkout"], *diff], capture_output=True, text=True, check=True).stdout
tool = [] if flag == "notool" else [  # 「BLOCK:notool」等：零工具调用的审查员（#1968）
    {"type": "item.completed", "item": {"type": "command_execution", "command": read, "aggregated_output": patch,
                                        "status": "completed", "exit_code": 0}}]
output = {"status": "blocked" if mode == "BLOCK" else "completed", "summary": f"VERDICT: {mode}",
          "findings": [], "validation": ["测试替身"]}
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
# 独立 Codex rollout：最终 assistant 消息和同一 turn 的 task_complete。
turn = str(uuid.uuid4())
rollout = [
    {"type": "session_meta", "payload": {"id": session}},
    {"type": "event_msg", "payload": {"type": "task_started", "turn_id": turn}},
    {"type": "response_item", "payload": {"type": "message", "role": "assistant", "phase": "final_answer",
                                         "content": [{"type": "output_text", "text": text}]}},
    {"type": "event_msg", "payload": {"type": "task_complete", "turn_id": turn, "last_agent_message": text}},
]
(folder / "session.jsonl").write_text("".join(json.dumps(row) + "\n" for row in rollout))
record = {**launch, "status": "completed", "sandbox": "docker-read-only", "exit_code": 0, "container_closed": True,
          "image_id": "sha256:" + "1" * 64, "isolation_contract": isolation_contract, "container_id": "a" * 64,
          "filesystem": {"source_write": "EROFS", "git_write": "EROFS", "host_read": "ENOENT", "state_write": "ENOENT"},
          "session_id": session, "turn_completed": True, "result": output,
          "before": {"head": launch["head_sha"], "branch": "HEAD", "status": ""},
          "after": {"head": launch["head_sha"], "branch": "HEAD", "status": ""}}
(folder / "receipt.tmp").write_text(json.dumps(record))
os.replace(folder / "receipt.tmp", folder / "receipt.json")
