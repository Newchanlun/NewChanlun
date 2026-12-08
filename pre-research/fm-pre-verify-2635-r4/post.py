from pathlib import Path
from datetime import datetime,timezone
import sys,hashlib,subprocess,json,re

repo='Newchanlun/NewChanlun'
head='12a914d75c67193517c708c9422aee786c8379d6'
expected='d776bee5d954b52d97ad14e8df39851927c3f13f9e3e136eef210bd915fde6ad'
mirror=sys.argv[1]
if not re.fullmatch('[a-f0-9]{40}',mirror): raise SystemExit("invalid mirror commit")

def gh(*args):
    return subprocess.check_output(["gh",*args])

main=gh("api","repos/"+repo+"/git/ref/heads/main","-q",".object.sha").decode().strip()
stamp=datetime.now(timezone.utc).isoformat(timespec='seconds')
pr=json.loads(gh("pr","view","2635","--repo",repo,"--json","headRefOid,baseRefName,headRefName,body"))
body=(pr["body"]+"\n").encode()
digest=hashlib.sha256(body).hexdigest()
meta=dict(head=pr["headRefOid"],base_branch=pr["baseRefName"],branch=pr["headRefName"],body_bytes=len(body),body_sha256=digest,main=main,main_checked_at=stamp)
print(json.dumps(meta,ensure_ascii=False),flush=True)
if (pr["headRefOid"],pr["headRefName"],pr["baseRefName"],len(body),digest)!=(head,"proof/fm-w4-batch1","main",17738,expected) or body!=Path("body.md").read_bytes():
    raise SystemExit("binding changed, comment not sent")
url=f"https://github.com/{repo}/tree/{mirror}/pre-research/fm-pre-verify-2635-r4"
trailer=f"\n\n发评前复读：头仍为本轮头，正文 {len(body)} 字节，SHA-256 为 \x60{digest}\x60，与送审正文逐字节相同。发评前读取远端 main（{stamp}）：\x60{main}\x60。[本轮核验记录与脚本]({url})。\n"
Path("posted.md").write_text(Path("COMMENT.md").read_text().rstrip()+trailer)
print(gh("pr","comment","2635","--repo",repo,"--body-file","posted.md").decode().strip(),flush=True)
