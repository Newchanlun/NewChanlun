from pathlib import Path
import difflib, json, subprocess

root=Path(__file__).resolve().parent
work=root.parents[1]/"work/verify-2600-r4"
def git(*args):
    return subprocess.check_output(["git", "-C", str(work), *args])
def value(*args):
    return git(*args).decode().strip()
def save(name, data):
    (root/name).write_bytes(data)
base="8773b265ef978d80e515e435d837102298d12fb2"
head="e49ce6e2661bc19826a86d0582d3fe601c009b1c"
oldb="cf482eae3b411769f6e7de4813453fdbf59e94ec"
oldh="09315a3c1862ce5947233cebb954d99804fa5e6f"
def raw(b,h):
    return git("diff","--raw","-z","--no-renames","--no-abbrev",b,h)
def patch(b,h):
    return subprocess.check_output(["git","patch-id","--stable"],input=git("diff",b,h)).decode().strip()
a=raw(base,head); b=raw(oldb,oldh)
save("new.raw",a); save("old.raw",b)
print("git rev-list --parents -n 1 H:",value("rev-list","--parents","-n","1",head))
print("git merge-base B H:",value("merge-base",base,head))
print("git rev-parse --is-shallow-repository:",value("rev-parse","--is-shallow-repository"))
print("git diff --raw -z --no-renames --no-abbrev，两组输出（\\0 表示 NUL），逐字节相同：",a==b)
print("新、旧字节数：",len(a),len(b))
for i in (0,1):
    data=(a,b)[i]
    print(("新","旧")[i],repr(data))
print("cmp old.raw new.raw：退出", subprocess.run(["cmp",str(root/"old.raw"),str(root/"new.raw")]).returncode)
print("git diff B H | git patch-id --stable:",patch(base,head))
print("git diff b h | git patch-id --stable:",patch(oldb,oldh))
for c in (head,oldh,base,oldb):
    print(f"git rev-parse {c}:formal_math:",value("rev-parse",c+":formal_math"))
print("git diff --name-status B H:\n"+value("diff","--no-renames","--name-status",base,head))
print("git diff --name-only b B:\n"+value("diff","--name-only",oldb,base))
print("git diff --stat b B:\n"+value("diff","--stat",oldb,base))
print("与本轮受信路径或 formal_math 的交集：",git("diff","--name-only",oldb,base,"--","formal_math/","scripts/fm_env.sh",".github/workflows/formal-math*.yml").decode().strip() or "空")
print("基线提交的 shipping.md 排除 .github/ 规则：")
print(next(row for row in value("show",base+":.agents/playbooks/shipping.md").splitlines() if "追平引入改动" in row and "^.github" in row.replace("\\","")))
pr=json.loads((root/"current.json").read_bytes())
old=json.loads((root.parent/"fm-pre-verify-2600-r3/before-post.json").read_bytes())["body"].encode()
new=pr["body"].encode()
save("正文.md",new)
newrows=new.splitlines(keepends=True); oldrows=old.splitlines(keepends=True)
changes=[v for v in difflib.SequenceMatcher(None,oldrows,newrows,autojunk=False).get_opcodes() if v[0]!="equal"]
print("第三轮与本轮正文变化：",changes)
for _,s,e,ss,ee in changes:
    print(f"新行 {ss+1}:{ee}",b"".join(newrows[ss:ee]).decode().strip())
    print("删去该行，与上轮正文逐字节相同：",b"".join(newrows[:ss]+newrows[ee:])==old)
print("PR 头、分支、目标分支：",pr["headRefOid"],pr["headRefName"],pr["baseRefName"])

