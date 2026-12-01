"""独审监督进程替身。只生成测试协议，不发模型请求。"""
import json
import os
import posixpath
import re
import shlex
import subprocess
import sys
import time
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
verifier = folder.name.startswith("verifier-")
with open(runs / "launches", "a") as log:
    log.write(launch["model"] + "\n")
per_model = runs / f"fake-mode-{launch['model']}"  # 按模型覆盖，造混合结论
mode_file = per_model if (per_model.exists() or verifier) else runs / "fake-mode"
mode, _, flag = (mode_file.read_text().strip() if mode_file.exists() else "VERIFIED" if verifier else "PASS").partition(":")
session = str(uuid.uuid4())
if verifier and (runs / "fake-verifier-session").exists():
    model = (runs / "fake-verifier-session").read_text().strip()
    session = json.loads((folder.parent / model / "receipt.json").read_text())["session_id"]


def command_event(script, override=None):
    git_script, *filters = script.split(" | ")
    args = shlex.split(git_script)
    assert args[0] == "git"
    if override is None:
        stdout = subprocess.check_output(["git", "-C", launch["checkout"], *args[1:]])
    else:
        stdout = override.read_bytes()
    for line_filter in filters:
        args = shlex.split(line_filter)
        assert args[0] in {"nl", "sed", "head", "tail", "grep"}
        stdout = subprocess.run(args, input=stdout, capture_output=True, check=True).stdout
    return {"type": "item.completed", "item": {"type": "command_execution", "status": "completed", "exit_code": 0,
            "command": f"/bin/bash -lc {shlex.quote(script)}", "aggregated_output": stdout.decode(errors="replace")}}


def git_paths(*args):
    return subprocess.check_output(["git", "-C", launch["checkout"], *args]).split(b"\0")[:-1]


def blob_paths(rev):
    return {os.fsdecode(name) for entry in git_paths("ls-tree", "-r", "-z", rev)
            for meta, _, name in [entry.partition(b"\t")] if meta.split()[1:2] == [b"blob"]}


def source_scripts(candidates):
    """按测试发现生成真实 Git 读取，不借生产解析器决定预期。"""
    base, head = launch["merge_base_sha"], launch["head_sha"]
    head_paths = blob_paths(head)
    paths = head_paths | blob_paths(base)
    changed = {os.fsdecode(p) for p in git_paths("diff", "--name-only", "-z", base, head)} & paths
    found = set()
    fields = ((field, candidate[field]) for candidate in candidates for field in ("location", "scenario"))
    for field, remaining in fields:
        for path in sorted(paths, key=lambda p: (-len(p), p)):
            boundary = r"[A-Za-z0-9_./\\-]"
            remaining, count = re.subn(rf"(?<!{boundary})(?:/review/|\./|[ab]/)?{re.escape(path)}"
                                       rf"(?=第?\d+行|->|(?!{boundary}))", " ", remaining)
            if count:
                found.add(path)
        for token in re.split(r"[\s,;、，；与和及]+|->|=>", remaining):
            token = re.split(r":\d|#L\d|第?\d+行|\(L\d", token, maxsplit=1)[0].strip("`'\"()[]")
            suffix = posixpath.normpath(token.removeprefix("/review/"))
            matches = {p for p in changed if p.endswith("/" + suffix)}
            if suffix in paths:
                found.add(suffix)
            elif len(matches) == 1 and (field == "location" or "/" in suffix or "." in suffix):
                found.update(matches)
    return ["git show " + shlex.quote(f"{head if path in head_paths else base}:{path}") for path in sorted(found)]


full_diff = "git diff --no-ext-diff --no-textconv {merge_base_sha} {head_sha}".format(**launch)
scripts = [full_diff]
if verifier:
    candidates = json.loads(launch["prompt"].split("候选数据：\n", 1)[1].split("\n", 1)[0])
    commands, command = runs / "fake-verifier-cmds", runs / "fake-verifier-cmd"
    if commands.exists():
        scripts = [cmd.format(**launch) for cmd in json.loads(commands.read_text())]
    elif command.exists():
        scripts = [command.read_text().strip().format(**launch)]
    elif flag != "notool" and not (runs / "fake-verifier-skip-source").exists():
        scripts.extend(source_scripts(candidates))
    instruction = runs / "fake-verify"
    judgments = json.loads(instruction.read_text()) if instruction.exists() else "成立"
    findings = judgments if isinstance(judgments, list) else [json.dumps(
        {"finding_id": f["finding_id"], "status": judgments, "evidence": f"{f['location']}：测试证据"}, ensure_ascii=False)
        for f in candidates]
else:
    findings_file = runs / f"fake-findings-{launch['model']}"
    if not findings_file.exists():
        findings_file = runs / "fake-findings"
    findings = []
    if findings_file.exists():
        findings = json.loads(findings_file.read_text())
    elif mode == "BLOCK":
        findings = [json.dumps({"severity": "重要", "location": "changed-0:1", "category": "正确性",
                                "scenario": "测试失效场景"}, ensure_ascii=False)]
tool = []
if flag != "notool":
    override = runs / "fake-verifier-stdout"
    diff_override = runs / "fake-verifier-diff-stdout"
    for i, script in enumerate(scripts):
        # 只覆写第一条命令；单文件读取须用快照中真正的 Git 输出。
        output_override = None
        if verifier and i == 0:
            if script == full_diff and diff_override.exists():
                output_override = diff_override
            elif override.exists():
                output_override = override
        tool.append(command_event(script, output_override))
output = {"status": "blocked" if mode == "BLOCK" else "completed", "summary": f"VERDICT: {mode}",
          "findings": findings, "validation": ["测试替身"]}
fence = (runs / "fake-fence").read_text().strip() if (runs / "fake-fence").exists() else ""
text = json.dumps(output)
if fence == "nonstring":  # agent_message.text 不是字符串（结构化内容）
    text = output  # type: ignore[assignment]
elif fence:  # whole：整段一个围栏；prose：围栏前有说明文字
    text = ("结论如下\n" if fence == "prose" else "") + "```json\n" + text + "\n```"
events = [{"type": "thread.started", "thread_id": session}, *tool,
          {"type": "item.completed", "item": {"type": "agent_message", "text": text}},
          {"type": "turn.completed"}]
(folder / "events.jsonl").write_text("\n".join(json.dumps(e, ensure_ascii=False) for e in events) + "\n")
(folder / "session.jsonl").write_text(json.dumps({"type": "session_meta", "payload": {"id": session}}) + "\n")
record = {**launch, "status": "completed", "sandbox": "docker-read-only", "exit_code": 0, "container_closed": True,
          "image_id": "sha256:" + "1" * 64, "isolation_contract": isolation_contract, "container_id": uuid.uuid4().hex,
          "filesystem": {"source_write": "EROFS", "git_write": "EROFS", "host_read": "ENOENT", "state_write": "ENOENT"},
          "session_id": session, "turn_completed": True, "result": output,
          "before": {"head": launch["head_sha"], "branch": "HEAD", "status": ""},
          "after": {"head": launch["head_sha"], "branch": "HEAD", "status": ""}}
if verifier:
    record["usage"] = {"input_tokens": 333, "commands": len(tool), "reported": True}
    if (runs / "fake-verifier-container").exists():
        model = (runs / "fake-verifier-container").read_text().strip()
        record["container_id"] = json.loads((folder.parent / model / "receipt.json").read_text())["container_id"]
elif (runs / "fake-finder-input-tokens").exists():
    record["usage"] = {"input_tokens": int((runs / "fake-finder-input-tokens").read_text()),
                       "commands": len(tool), "reported": True}
if not verifier and (runs / "fake-finder-container").exists():
    record["container_id"] = (runs / "fake-finder-container").read_text().strip()
override = runs / "fake-verifier-receipt"
if verifier and override.exists():
    mutation = json.loads(override.read_text())
    if isinstance(mutation, str):
        (folder / "receipt.tmp").write_text(mutation)
        os.replace(folder / "receipt.tmp", folder / "receipt.json")
        sys.exit(0)
    record.update(mutation)
(folder / "receipt.tmp").write_text(json.dumps(record))
hold = runs / "fake-verifier-hold-receipt"
deadline = time.monotonic() + 10
while verifier and hold.exists():
    if time.monotonic() >= deadline:
        sys.exit("test did not release verifier receipt")
    time.sleep(0.01)
os.replace(folder / "receipt.tmp", folder / "receipt.json")
