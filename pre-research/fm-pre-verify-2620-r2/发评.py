from pathlib import Path
import hashlib, json, re, subprocess, sys
d=Path(__file__).resolve().parent
repo="Newchanlun/NewChanlun"
h="bfa12e3552f26941a7edb8b4edc5ffc0a3a0ac27"
b="dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7"
digest="0462af26a34ac9da918a252deab3f63e030f34cb41dd4615fbeebccb308ac8d8"
def gh(*args):
    return subprocess.check_output(["gh",*args])
log=(d/"同步.log").read_text()
m=re.search(r"(?:sha=|HEAD=)([a-f0-9]{40})\s*$",log)
if not m: sys.exit("未取到镜像提交，未发评。")
m=m.group(1)
if not (d/"已发布评论.md").exists():
    pass
else:
    sys.exit("已存在待发或已发文本，不重复发布。")
pr=json.loads(gh("pr","view","2620","--repo",repo,"--json","headRefOid,baseRefName,body"))
raw=(pr["body"]+"\n").encode()
got=hashlib.sha256(raw).hexdigest()
if pr["headRefOid"]!=h or pr["baseRefName"]!="main" or len(raw)!=8547 or got!=digest or raw!=(d/"body.md").read_bytes():
    sys.exit(f"发评前绑定变化，未发评。当前头 {pr['headRefOid']}，目标 {pr['baseRefName']}，正文 {len(raw)} 字节，SHA-256 {got}。")
main=gh("api","repos/"+repo+"/git/ref/heads/main","--jq",".object.sha").decode().strip()
assert re.fullmatch(r"[0-9a-f]{40}",main)
relation="与绑定基线相同。" if main==b else "与绑定基线不同；本裁定只绑定上列基线与头。"
url=f"https://github.com/{repo}/tree/{m}/pre-research/fm-pre-verify-2620-r2"
obs=f"\n**观察：** 发评前重读的头、目标分支及正文摘要均匹配。此时远端 `main` 为 `{main}`，{relation} [本轮核验镜像 `{m}`]({url})。\n"
out=d/"已发布评论.md"
out.write_text((d/"REPORT.md").read_text().rstrip()+"\n"+obs)
print(f"镜像提交 {m}\n远端 main {main}",flush=True)
subprocess.run(["gh","pr","comment","2620","--repo",repo,"--body-file",str(out)],check=True)

