"""在指定托管作业完成后运行一次，生成评论，不发评。"""
import json
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parent
repo = "Newchanlun/NewChanlun"
head = "8bfeeb08a0b96067c04dc83c29af15e3fc4bd181"
base = "0ed6ceb76e670fbc8f548e1d94d50735ed84adad"
job = 146896151393
run = 47895310223
runner = "ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0"
workflow = "a661678e15c3e567d559c4329f3785c1c7af1bf9"

def gh(*args):
    return subprocess.check_output(["gh", *map(str, args)], cwd=root)

def require(condition, message):
    if not condition:
        raise SystemExit(message)

checks = gh("api", f"repos/{repo}/commits/{head}/check-runs", "--paginate", "--jq",
            '.check_runs[] | select(.name == "formal-math-pr") | {id,head_sha,app_id:.app.id,status,conclusion,details_url,completed_at}')
rows = [json.loads(line) for line in checks.splitlines()]
require(len(rows) == 1, "须人工核对作业的唯一性")
record = rows[0]
(root / "check-run.json").write_bytes(checks)
require(record["id"] == job and record["head_sha"] == head and record["app_id"] == 15368, "作业绑定不符")
require(record["status"] == "completed", "作业尚未完成，未生成结论")
metadata = json.loads((root / "run.json").read_bytes())
require(metadata["event"] == "pull_request_target" and metadata["headSha"] == head and metadata["databaseId"] == run, "运行绑定不符")
log = gh("run", "view", run, "--repo", repo, "--job", job, "--log")
(root / "job.raw").write_bytes(log)
prefix = re.compile(r"^formal-math-pr\t[^\t]*\t\d{4}-\d{2}-\d{2}T\S+Z (.*)$")
lines = [m[1] for line in log.decode().splitlines() if (m := prefix.match(line))]
chosen = [line for line in lines if line.startswith(("FM_CI PREFLIGHT_OK", "FM MODE ", "FM RUNNER ", "FM STEP ", "FM RESULT ", "FM_CI GREEN"))]
(root / "gate-lines.log").write_text("\n".join(chosen) + "\n")
require(record["conclusion"] == "success", "作业未成功，请核对原始失败行并区分闸门失败与设施失败")
expect = [
    rf"FM_CI PREFLIGHT_OK mode=pr base={base} head={head}",
    rf"FM MODE baseline trusted={base} base={base} head={head} .*",
    rf"FM RUNNER blob={runner} from={base}:formal_math/verification/runner/run\.py",
    *(rf"FM STEP {n} {name} GREEN .*" for n, name in enumerate(
        ("precheck", "fetch", "auditor", "headers", "shape", "build", "env"), 1)),
    r"FM RESULT GREEN 七步全绿",
    rf"FM_CI GREEN mode=pr base={base} head={head}",
]
require(len(chosen) == len(expect) and all(re.fullmatch(p,s) for p,s in zip(expect,chosen)), "请逐行核对 gate-lines.log")
require(re.search(r"(?<!\d)3628 条锁行(?!\d)", chosen[9]) and "role=decl" in chosen[3], "第 7 步行数或角色不符")
proof = (f"[运行 {run}，作业 {job}]({record['details_url']})。"
         f"`formal-math-pr` 的 `app.id=15368`，状态 `completed/success`，"
         f"事件 `pull_request_target`，运行及作业头均为本轮 head。基线工作流 blob 为 `{workflow}`，"
         f"沿用[第四轮](https://github.com/Newchanlun/NewChanlun/pull/2607#issuecomment-7489485472)核对；"
         f"基线 runner blob 为 `{runner}`，与日志一致。取自本作业原始日志：\n\n```text\n"
         + "\n".join(chosen) + "\n```")
template = (root / "DRAFT.md").read_text()
main = gh("api", f"repos/{repo}/git/ref/heads/main", "--jq", ".object.sha").decode().strip()
snapshot = gh("pr", "view", 2607, "--repo", repo, "--json", "headRefOid,baseRefName,headRefName,body")
(root / "before-post.json").write_bytes(snapshot)
pr = json.loads(snapshot)
require(pr["headRefOid"] == head and pr["headRefName"] == "decl/fm-w3-rhythm" and pr["baseRefName"] == "main", "PR 绑定已变，停止发评")
require(pr["body"].encode() == (root / "body-final.txt").read_bytes(), "正文已变，须核对差异")
require(re.fullmatch(r"[0-9a-f]{40}", main), "主干读数无效")
(root / "COMMENT.md").write_text(template.replace("〔结论〕", "PASS").replace("〔闸门〕", proof).replace("〔主干〕", main))
print("待发评论：COMMENT.md，远端 main：" + main)
