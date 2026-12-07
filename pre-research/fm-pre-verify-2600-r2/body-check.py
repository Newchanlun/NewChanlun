from repair import Path,re,json,git,repo,paths,mapping,base,head,prev,fr
import subprocess,hashlib
raw=json.loads(Path("pr-start.json").read_text())["body"]
old="4f151271be6c716cac7cea797d02f02b5a54b4cd"
pre="65eb279c6fb1e3650bf61fc8cceab187495f30a8"
branch="proof/fm-w3-foundation-batch1"
prtable={row[0]:row[1:] for row in re.findall(r"^\| `(formal_math/[^`]+)` \| (\d+) \| (\d+) \| (\d+) \| (\d+) \| #(\d+)",raw,re.M)}
assert set(prtable)==set(paths)
local=Path("pack/w3-stmts")
r1=Path("../fm-pre-verify-2600-r1")
helper=(r1/"crosscheck.py").read_text()
exec(helper[helper.index("def strip"):helper.index("for path in paths:")])
total=[0]*6
for path in paths:
    name=Path(path).stem
    fname,issue=mapping[name]
    fb=(local/(fname+".lean")).read_bytes()
    actual=hashlib.sha256(fb).hexdigest()
    row=next(s for s in raw.splitlines() if s.startswith("| `"+fname+".lean`"))
    assert actual in row and actual in (local/"SHA256SUMS").read_text()
    i=json.loads(Path(f"issue-{issue}.json").read_text())
    fc=next(c for c in i["comments"] if c["body"].startswith("## 冻结"))
    blocks=re.findall(r"```lean\r?\n(.*?)```",fc["body"].replace("\r",""),re.S)
    assert fb.decode().rstrip("\n") in [x.rstrip("\n") for x in blocks]
    assert fc["url"] in raw
    src=git("show",head+":"+path).decode()
    cur=strip(src)
    dd=decls(cur)
    assert dd==decls(strip(fb.decode()))
    assert dd==decls(strip(git("show",pre+":"+path).decode()))
    th=sum(k=="theorem" for k,_ in dd.values())
    counts=[src.count("\n"),th,len(dd)-th,len(re.findall(r"^private theorem ",cur,re.M)),len(re.findall(r"^private def ",cur,re.M)),len(re.findall(r"^private abbrev ",cur,re.M))]
    assert counts[:4]==list(map(int,prtable[path][:4])) and int(prtable[path][4])==issue
    assert not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe|extern|implemented_by|partial|set_option)\b|#eval\b",src)
    total=[a+b for a,b in zip(total,counts)]
    print(name,*counts,actual)
assert total[:4]==[2099,133,16,36]
print("正文第 15 行另计 private def 1；源码 private def 与 private abbrev 分列",*total[4:])
print("合计",*total)
assert git("merge-base",base,head).decode().strip()==base
assert git("show","-s","--format=%P",prev).decode().strip()==pre+" "+base
parents=git("rev-list","--first-parent","--reverse",old+".."+pre).decode().splitlines()
assert len(parents)==4
targets=set()
for commit in parents:
    a,b=git("show","-s","--format=%P",commit).decode().split()
    assert b in raw and b in Path("remote-refs.txt").read_text()
    items=git("diff","--name-status",a,commit)
    assert items==git("diff","--name-status",old,b)
    for row in items.decode().splitlines():
        status,path=row.split("\t")
        assert status=="A" and path not in targets
        assert git("rev-parse",commit+":"+path)==git("rev-parse",b+":"+path)
        targets.add(path)
    print("合并",commit,b,items.decode().strip())
assert targets==set(paths)
for s in [pre,prev,head]:
    tree=git("rev-parse",s+":formal_math").decode().strip()
    assert tree in raw
    print(s,"formal_math",tree)
for b,h in [(old,pre),(base,prev),(base,head)]:
    patch=subprocess.check_output(["git","patch-id","--stable"],input=git("diff",b,h)).decode().split()[0]
    assert patch in raw
    print("稳定补丁",b,h,patch)
    output=subprocess.check_output(["orb","python3","-I",str(repo/"formal_math/verification/precheck/precheck.py"),str(repo),b,h,branch]).decode().strip()
    assert output in raw
    print(output)
dp=git("diff","--name-only",old,base).decode().splitlines()
assert len(dp)==3 and all(s.startswith(".github/") for s in dp)
print(*dp,sep="\n")
