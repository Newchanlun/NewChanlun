from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

repo = "Newchanlun/NewChanlun"
mirror = sys.argv[1]
if not re.fullmatch("[a-f0-9]{40}", mirror):
    raise SystemExit("镜像提交无效，未发评")

def read(*args):
    return subprocess.check_output(["gh", *args])

pr = json.loads(read("pr", "view", "2635", "--repo", repo, "--json", "headRefOid,baseRefName,body"))
head = pr["headRefOid"]
body = pr["body"].encode() + b"\n"
digest = sha256(body).hexdigest()
print(f"发评前头 {head}，正文 {len(body)} 字节，摘要 {digest}", flush=True)
if head != "12a914d75c67193517c708c9422aee786c8379d6" or pr["baseRefName"] != "main":
    raise SystemExit("头或目标分支发生变化，未发评")
if digest != "e56805642766b0993d0cb24c5451ff36b36937b420b0e2967c94ce26b6d5fffc" or body != Path("body.md").read_bytes():
    raise SystemExit("正文发生变化，未发评")
main = read("api", f"repos/{repo}/git/ref/heads/main", "--jq", ".object.sha").decode().strip()
when = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")
print(f"发评前 main {main}，读取时刻 {when}", flush=True)
note = f"发评前复读的头及正文与上述绑定一致。远端 `main`（{when}）为 `{main}`。[第五轮核验记录](https://github.com/{repo}/tree/{mirror}/pre-research/fm-pre-verify-2635-r5)。"
posted = Path("posted.md")
posted.write_bytes(Path("COMMENT.md").read_bytes().rstrip() + b"\n\n" + note.encode() + b"\n")
subprocess.run(["gh", "pr", "comment", "2635", "--repo", repo, "--body-file", str(posted)], check=True)
