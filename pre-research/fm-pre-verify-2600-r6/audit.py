from pathlib import Path
from subprocess import check_output, run
import json, difflib
d=Path(__file__).resolve().parent
r=d.parents[1]/"work/verify-2600-r6"
b0="a4984f9c1204ea7bc6bc12c4c78be0175323e3f0"
h0="c27f31d66244c15e1d5b1242970afff839edd47f"
b="cbad303db76b8496c8764e51ff1494ce2008c9f9"
h="cd9e89935693e3babb67f89b83fc11cb8a7240bd"
def git(*args): return check_output(["git","-C",str(r),*args])
def report(*args):
    v=git(*args).decode().rstrip()
    print("git"," ".join(args),v,sep="\n")
    return v
assert report("rev-list","--parents","-n","1",h).split()==[h,h0,b]
assert report("merge-tree","--write-tree",h0,b)==report("rev-parse",h+"^{tree}")
for n,x,y in [("r5",b0,h0),("r6",b,h)]:
    data=git("diff","--raw","-z","--no-renames","--no-abbrev",x,y)
    (d/(n+".raw")).write_bytes(data)
    print(n,"原始差分字节数",len(data))
rc=run(["cmp",d/"r5.raw",d/"r6.raw"]).returncode
print("cmp r5.raw r6.raw 退出码",rc); assert rc==0
patch=check_output(["git","patch-id","--stable"],input=git("diff",b,h)).decode().strip()
print("git diff B H | git patch-id --stable",patch);assert patch.split()[0]=="3a3d853a82e213ee043517163842a48082b2e613"
assert report("rev-parse",h0+":formal_math")==report("rev-parse",h+":formal_math")
report("diff","--name-status",b,h)
assert report("diff","--name-only",b0,b)==".github/workflows/ci.yml"
report("diff",b0,b,"--",".github/workflows/ci.yml")
old=json.loads((d.parent/"fm-pre-verify-2600-r5/before-post.json").read_bytes())["body"].encode()
new=json.loads((d/"current.json").read_bytes())["body"].encode()
o=old.splitlines(keepends=True);n=new.splitlines(keepends=True)
ops=[q for q in difflib.SequenceMatcher(None,o,n,autojunk=False).get_opcodes() if q[0]!="equal"]
print("正文差分操作",ops)
assert len(ops)==1
t,_,_,i,j=ops[0]
assert t=="insert" and j-i==1 and b"".join(n[:i]+n[j:])==old
print(f"正文新增第 {j} 行：",n[i].decode().strip())
print("shipping.md:19",git("show",b+":.agents/playbooks/shipping.md").decode().splitlines()[18])
p=check_output(["orb","python3","-I",str(r/"formal_math/verification/precheck/precheck.py"),str(r),b,h,"proof/fm-w3-foundation-batch1"]).decode().strip()
print("预检输出",p);assert p=="PRECHECK GREEN OK "+h+" role=proof"
