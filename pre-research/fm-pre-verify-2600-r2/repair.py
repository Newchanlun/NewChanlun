from pathlib import Path
import json,re,subprocess
repo=Path("/Volumes/AgentStorage/fm/work/verify-2600-r2")
def git(*args): return subprocess.check_output(["git","-C",repo,*args])
base="cf482eae3b411769f6e7de4813453fdbf59e94ec"
head="09315a3c1862ce5947233cebb954d99804fa5e6f"
prev="916353180ee9fe04fc55eadd01e1ed82776edb21"
fr="907fe04797fb00ff48ff659ed9ff2a50e3008b4b"
issues=[2590,2591,2592,2593]
mapping={"CutChainBasics":("Fm15AFrozen",2593),"OrderIntervals":("Fm12Stmts",2590),"OrderIntervalsWitnesses":("Fm12Witnesses",2590),"HistoryBasics":("Fm13Stmts",2591),"SymmetryBasics":("Fm14Frozen",2592)}
paths=git("diff","--name-only",base,head).decode().splitlines()
def main():
    comment=Path("r1-comment.md").read_text()
    body=json.loads(Path("pr-start.json").read_text())["body"]
    pairs=re.findall(r"\n原句：(.+?)\n\n替换：([^\n]+)",comment,re.S)
    assert len(pairs)==7
    assert git("show","-s","--format=%P",head).decode().strip()==prev
    added=Path("source"); added.mkdir(exist_ok=True)
    frozen=Path("pack/w3-stmts"); frozen.mkdir(parents=True,exist_ok=True)
    (frozen/"SHA256SUMS").write_bytes(git("show",fr+":pack/w3-stmts/SHA256SUMS"))
    seen=[]
    for path in paths:
        name=Path(path).stem
        raw=git("show",prev+":"+path); actual=git("show",head+":"+path)
        reconstructed=raw
        for i,(a,b) in enumerate(pairs):
            if a.encode() in raw:
                assert raw.count(a.encode())==1
                reconstructed=reconstructed.replace(a.encode(),b.encode())
                seen.append(i)
                print(name,actual[:actual.index(b.encode())].count(b"\n")+1,"逐字替换",i+1)
        assert actual==reconstructed, name
        (added/Path(path).name).write_bytes(actual)
        f=mapping[name][0]+".lean"
        (frozen/f).write_bytes(git("show",fr+":pack/w3-stmts/"+f))
    for i,(a,b) in enumerate(pairs):
        if i not in seen:
            assert a not in body and body.count(b)==1
            print("PR 正文",body[:body.index(b)].count("\n")+1,"逐字替换",i+1)
    assert len(seen)==len(set(seen))==5
if __name__=="__main__":main()
