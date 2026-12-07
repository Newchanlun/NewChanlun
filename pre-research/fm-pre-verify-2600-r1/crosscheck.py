from pathlib import Path
import re, subprocess, hashlib, json
r=Path("/Volumes/AgentStorage/fm/work/verify-2600-r1")
def git(*args):
    return subprocess.check_output(["git","-C",r,*args])
b="cf482eae3b411769f6e7de4813453fdbf59e94ec"
h="916353180ee9fe04fc55eadd01e1ed82776edb21"
old="4f151271be6c716cac7cea797d02f02b5a54b4cd"
pre="65eb279c6fb1e3650bf61fc8cceab187495f30a8"
body=json.loads(Path("pr.json").read_text())["body"]
paths=git("diff","--name-only",b,h).decode().splitlines()
fr=Path("pack/w3-stmts")
tab={"OrderIntervals":("Fm12Stmts",2590),"OrderIntervalsWitnesses":("Fm12Witnesses",2590),"HistoryBasics":("Fm13Stmts",2591),"SymmetryBasics":("Fm14Frozen",2592),"CutChainBasics":("Fm15AFrozen",2593)}
def strip(s):
    return re.sub(r"/-.*?-/|--[^\n]*","",s,flags=re.S)
def decls(s):
    matches=list(re.finditer(r"^(?:(?:@\[[^\]]+\]|private) )*(theorem|def|abbrev) (\S+)",s,re.M))
    d={}
    for i,m in enumerate(matches):
        if "private " in m.group(): continue
        tag,name=m.groups()
        t=s[m.start(1):matches[i+1].start() if i+1<len(matches) else len(s)]
        t=re.split(r"^(?:end\b|public section|@\[expose\] public section)",t,flags=re.M)[0]
        if tag=="theorem":
            # A let binding inside a proposition can also contain :=.
            t=re.split(r"\s+:=\s*(?:by\b|$)",t,flags=re.M)[0]
            if ":=" in t and not re.search(r"\blet\b",t):
                t=t.split(":=")[0]
        d[name]=(tag," ".join(t.split()))
    return d
for path in paths:
    src=git("show",h+":"+path)
    p=Path(path)
    assert src==(Path("source")/p.name).read_bytes()
    fm,ticket=tab[p.stem]
    frozen=(fr/(fm+".lean")).read_bytes()
    sha=hashlib.sha256(frozen).hexdigest()
    assert sha in body and sha in (fr/"SHA256SUMS").read_text()
    lines=[json.loads(x) for x in Path(f"{ticket}.json").read_text().splitlines()]
    FC=next(c for c in lines if c["body"].startswith("## 冻结"))
    assert str(FC['id']) in body
    assert frozen.decode().rstrip("\n") in FC["body"].replace("\r","")
    s=strip(src.decode())
    decl=decls(s)
    frozen_decl=decls(strip(frozen.decode()))
    assert set(decl)==set(frozen_decl)
    errs=[(k,v,frozen_decl[k]) for k,v in decl.items() if v!=frozen_decl[k]]
    print(p.stem, len(src.splitlines()),sum(t=="theorem" for t,_ in decl.values()),sum(t!="theorem" for t,_ in decl.values()),len(re.findall("^private theorem",s,re.M)),len(re.findall("^private def",s,re.M)),sha,"diffs",len(errs))
    for err in errs: print(err)
    assert not re.search(r"\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|partial|extern|set_option)\b|#eval\b",src.decode())
    assert src==git("show",pre+":"+path)
print("当前合并基线",git("merge-base",b,h).decode().strip())
for l in git("rev-list","--first-parent","--reverse",old+".."+pre).decode().splitlines():
    par=git("show","-s","--format=%P",l).decode().split()
    added=git("diff","--name-status",par[0],l)
    assert added==git("diff","--name-status",old,par[1])
    for x in added.decode().splitlines():
        status,path=x.split("\t")
        assert status=="A" and git("rev-parse",l+":"+path)==git("rev-parse",par[1]+":"+path)
    print(l,par[1],added.decode().strip())
print("两子树",git("rev-parse",pre+":formal_math",h+":formal_math").decode())
print("主干变化",git("diff","--name-only",old,b).decode())
print("追平前 patch-id",subprocess.check_output(["git","patch-id","--stable"],input=git("diff",old,pre)).decode())

