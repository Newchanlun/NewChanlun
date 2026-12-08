"""镜像同步后重读 PR，一致才一次发评。"""
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import subprocess
import sys

repo = "Newchanlun/NewChanlun"
folder = Path(__file__).resolve().parent
def gh(*args):
    return subprocess.check_output(["gh", *args])
def main_sha():
    return gh("api", f"repos/{repo}/git/ref/heads/main", "--jq", ".object.sha").decode().strip()

if len(sys.argv) != 2 or not re.fullmatch(r"[0-9a-f]{40}", sys.argv[1]):
    sys.exit("需要已同步镜像的完整提交号")
mirror = sys.argv[1]
api = json.loads(gh("pr", "view", "2635", "--repo", repo, "--json", "headRefOid,baseRefOid,baseRefName,body"))
if api["headRefOid"] != "9b1e4a171d8c430438e5b320117855f481cb56a3":
    sys.exit("头已变：" + api["headRefOid"])
if api["baseRefName"] != "main" or api["baseRefOid"] != "6ee0c9cdf6ba31283d94883f2830aa833cde8109":
    sys.exit("基线已变：" + api["baseRefName"] + " " + api["baseRefOid"])
# 原任务的 gh ... -q .body 在正文末尾再输出一个换行。
content = api["body"].encode() + b"\n"
if content != (folder / "body.md").read_bytes():
    sys.exit("正文已变，未发评")
if len(content) != 16156:
    sys.exit(f"正文字节数有变：{len(content)}")
import hashlib
actual = hashlib.sha256(content).hexdigest()
if actual != "016419cd19d9fc2389f78403cfcdbff3f8b3bda98f413126fe67c697a534feff":
    sys.exit("正文摘要有变：" + actual)
before = main_sha()
stamp = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
record = (f"\n发评前复读同一响应中的头、基线、正文，正文 {len(content)} 字节，"
          f"SHA-256 为 `{actual}`，与送审版本相同。发评前远端 main（{stamp}）：`{before}`。"
          f"[第三轮核验证据与脚本](https://github.com/{repo}/tree/{mirror}/pre-research/fm-pre-verify-2635-r3)。\n")
path = folder / "posted.md"
path.write_text((folder / "COMMENT.md").read_text().rstrip() + "\n" + record)
print(f"main_before={before} time={stamp} body_bytes={len(content)} body_sha256={actual}", flush=True)
url = gh("pr", "comment", "2635", "--repo", repo, "--body-file", str(path)).decode().strip()
print("comment=" + url, flush=True)
print("main_after=" + main_sha(), flush=True)
num = re.search(r"issuecomment-(\d+)$", url).group(1)
print(gh("api", f"repos/{repo}/issues/comments/{num}", "--jq", "{created_at,html_url}").decode().strip())
