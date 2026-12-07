from pathlib import Path
import difflib,json,re,subprocess
d=Path(__file__).resolve().parent
w=d.parents[1]/"work/verify-2600-r5"
def git(*args): return subprocess.check_output(["git","-C",str(w),*args])
def g(*args): return git(*args).decode().strip()
b0="cf482eae3b411769f6e7de4813453fdbf59e94ec"
h0="09315a3c1862ce5947233cebb954d99804fa5e6f"
b1="8773b265ef978d80e515e435d837102298d12fb2"
h1="e49ce6e2661bc19826a86d0582d3fe601c009b1c"
b2="a4984f9c1204ea7bc6bc12c4c78be0175323e3f0"
h2="c27f31d66244c15e1d5b1242970afff839edd47f"
branch="proof/fm-w3-foundation-batch1"
pr=json.loads((d/"current.json").read_text())
assert (pr["headRefOid"],pr["baseRefName"],pr["headRefName"])==(h2,"main",branch)
print("git rev-parse --is-shallow-repository:",g("rev-parse","--is-shallow-repository"))
print("git rev-parse HEAD:",g("rev-parse","HEAD"))
print("objects/info/alternates:",(w/".git/objects/info/alternates").exists())
print("git merge-base B2 H2:",g("merge-base",b2,h2))
for prev,b,h in [(h0,b1,h1),(h1,b2,h2)]:
    parents=g("rev-list","--parents","-1",h)
    print("git rev-list --parents -1",parents)
    assert parents.split()==[h,prev,b]
    tree=g("merge-tree","--write-tree",prev,b)
    actual=g("rev-parse",h+"^{tree}")
    print("git merge-tree --write-tree / git rev-parse H^{tree}:",tree,actual)
    assert tree==actual
def raw(b,h):return git("diff","--raw","-z","--no-renames","--no-abbrev",b,h)
for i,(b,h) in enumerate([(b0,h0),(b1,h1),(b2,h2)]):
    data=raw(b,h)
    (d/f"delta{i}.raw").write_bytes(data)
    print(f"git diff --raw -z --no-renames --no-abbrev B{i} H{i}: {len(data)} 字节 {data!r}")
    patch=subprocess.check_output(["git","patch-id","--stable"],input=git("diff",b,h)).decode().strip()
    print(f"git diff B{i} H{i} | git patch-id --stable:",patch)
    assert patch.split()[0]=="3a3d853a82e213ee043517163842a48082b2e613"
    print(f"git rev-parse H{i}:formal_math:",g("rev-parse",h+":formal_math"))
for i in [1,2]:
    c=subprocess.run(["cmp",d/"delta0.raw",d/f"delta{i}.raw"])
    print(f"cmp delta0.raw delta{i}.raw: 退出",c.returncode)
    c.check_returncode()
print("git diff --name-status B2 H2:\n"+g("diff","--name-status",b2,h2))
for x,y in [(b0,b1),(b1,b2),(b0,b2)]:
    print("git diff --name-only",x,y,"\n"+g("diff","--name-only",x,y))
trusted=["formal_math/verification/","formal_math/lakefile.toml","formal_math/lake-manifest.json","formal_math/lean-toolchain","formal_math/ChanTest/Probe.lean","scripts/fm_env.sh",":(glob).github/workflows/formal-math*.yml","formal_math/statement-lock.json"]
filtered=g("diff","--name-only",b0,b2,"--",*trusted)
print("受信路径与声明锁差分：",repr(filtered));assert not filtered
for s in [b0,b2,h2]:
    print(s,"锁",g("rev-parse",s+":formal_math/statement-lock.json"))
seg="formal_math/Chan/Defs/Base/Segment.lean"
print(g("diff","-U3",b0,b2,"--",seg))
a=git("show",b0+":"+seg);z=git("show",b2+":"+seg)
words="请问老大,上图分几段,怎样分?==".encode()
assert a.count(words)==1 and a.replace(words,b"")==z
paths=g("diff","--name-only",b2,h2).splitlines()
def imports(path):
    text=g("show",h2+":"+path)
    return re.findall(r"^(?:(?:public|private|meta|all)\s+)*import\s+(\S+)",text,re.M)
for path in paths:
    direct=imports(path)
    todo=direct.copy();closure=set()
    while todo:
        n=todo.pop()
        if n in closure:continue
        closure.add(n)
        if n.split(".")[0].startswith("Chan"):
            todo.extend(imports("formal_math/"+n.replace(".","/")+".lean"))
    print(path,"直接导入",",".join(direct),"传递导入 Segment:", "Chan.Defs.Base.Segment" in closure)
    (d/(Path(path).stem+"-imports.txt")).write_text("\n".join(sorted(closure))+"\n")
for b,h in [(b1,h1),(b2,h2)]:
    cp=subprocess.run(["orb","python3","-I",str(w/"formal_math/verification/precheck/precheck.py"),str(w),b,h,branch],capture_output=True,text=True)
    print("Orb precheck.py:",cp.returncode,cp.stdout.strip(),cp.stderr.strip());cp.check_returncode()
    assert cp.stdout.strip()=="PRECHECK GREEN OK "+h+" role=proof"
new=pr["body"].encode();old=json.loads((d/"r3-before.json").read_bytes())["body"].encode()
rows=new.splitlines(keepends=True);prior=old.splitlines(keepends=True)
ops=[v for v in difflib.SequenceMatcher(None,prior,rows,autojunk=False).get_opcodes() if v[0]!="equal"]
print("第三轮到本轮的正文差分",ops)
assert len(ops)==1
typ,a,b,c,e=ops[0]
assert typ=="insert" and e-c==2 and b"".join(rows[:c]+rows[e:])==old
print("新增两行：")
print(b"".join(rows[c:e]).decode().rstrip())
print("shipping.md 第19行：",g("show",b2+":.agents/playbooks/shipping.md").splitlines()[18])

