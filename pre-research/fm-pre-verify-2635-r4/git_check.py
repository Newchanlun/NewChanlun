from pathlib import Path
from collections import Counter
import subprocess as sp
import json
import tempfile

VB = "6ee0c9cdf6ba31283d94883f2830aa833cde8109"
VH = "9b1e4a171d8c430438e5b320117855f481cb56a3"
B = "ce46b9dbd552095e368e2dd0253bb966b048b5d2"
H = "12a914d75c67193517c708c9422aee786c8379d6"
IB = "37cb70ab3d02c490e6c244e5d694de530c5bad6b"
IH = "9dcefb30090d8a74deb5080ed10b0608dbe068fe"
P = "1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11"
IP = "7dda4b75a7b977b07fc206171da1387b6182479d"
RAW = ["diff","--raw","-z","--no-renames","--no-abbrev"]

def git(*args):
    return sp.check_output(["git",*args])

def paths(a,b):
    return git("diff","--no-renames","--name-only","-z",a,b).decode().strip("\0").split("\0")

def ancestry():
    for a,b in [(VB,VH),(VB,B),(B,H)]:
        p=sp.run(["git","merge-base","--is-ancestor",a,b],capture_output=True)
        print("ancestor",a,b,"rc",p.returncode,"stdout",p.stdout,"stderr",p.stderr)
        assert p.returncode==0
    parents=git("show","-s","--format=%P",H).decode().strip()
    print("parents",parents)
    assert parents==f"{VH} {B}"

def rawcmp(tmp, left, right):
    outs=[]
    for n,(a,b) in enumerate((left,right)):
        output=git(*RAW,a,b)
        target=tmp/str(n)
        target.write_bytes(output)
        print("raw",a,b,"rc 0 bytes",len(output),"records",len(output.strip(b"\0").split(b"\0"))//2)
        outs.append(target)
    p=sp.run(["cmp",*outs],capture_output=True)
    print("cmp","rc",p.returncode,"stdout",p.stdout,"stderr",p.stderr)
    assert p.returncode==0

def patch(a,b,expect):
    diff=git("diff",a,b)
    p=sp.run(["git","patch-id","--stable"],input=diff,capture_output=True,check=True)
    print("patch",a,b,"diff rc 0 patch-id rc",p.returncode,p.stdout.decode().strip())
    assert p.stdout.decode().split()[0]==expect

def tree(t):
    fs=git("ls-tree","-r","--name-only",t,"formal_math/").decode().splitlines()
    roots={"Chan","ChanTest","ChanDyn","ChanChallenge","ChanExplore","Chan.lean","ChanExplore.lean"}
    mods=[p for p in fs if p.endswith(".lean") and p.split("/")[1] in roots]
    print("modules",t,len(mods),dict(Counter(p.split("/")[1] for p in mods)))
    return len(mods)

if __name__=="__main__":
    ancestry()
    with tempfile.TemporaryDirectory(dir=Path.cwd().parent) as dd:
        tmp=Path(dd)
        rawcmp(tmp,(VB,VH),(B,H))
        rawcmp(tmp,(VH,H),(VB,B))
    patch(B,H,P)
    patch(VB,VH,P)
    patch(IB,IH,IP)
    ours=paths(B,H)
    incoming=paths(VB,B)
    print("diff paths rc 0, counts",len(ours),len(incoming),"overlap",sorted(set(ours)&set(incoming)))
    print("PR paths match API:",sorted(ours)==sorted(json.loads((Path(__file__).parent/"pr.json").read_text())["files"]))
    for a,b in [(B,H),(VB,B)]:
        print(git("diff","--no-renames","--name-status",a,b).decode(),end="")
    print("PR NUMSTAT")
    print(git("diff","--numstat",B,H).decode(),end="")
    print("run.py",git("rev-parse",B+":formal_math/verification/runner/run.py").decode().strip())
    print("base/head merge-base",git("merge-base",B,H).decode().strip())
    print("later main")
    print(git("log","--oneline",B+"..origin/main").decode(),end="")
    print(git("diff","--name-status",B,"origin/main").decode(),end="")
    for t in (VB,VH,B,H): tree(t)
