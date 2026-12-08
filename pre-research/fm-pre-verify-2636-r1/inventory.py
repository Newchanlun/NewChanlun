from pathlib import Path
import re,subprocess
def g(*args):return subprocess.check_output(["git",*args])
a,b,c,d="37cb70ab3d02c490e6c244e5d694de530c5bad6b","8c2aa9ef804b29e2f3faebb4b04f3bb21a6cff8c","d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d","3d41ce2a727127a7068b85c2ec1b55c929cd5c78"
def raw(x,y):return g("diff","--raw","-z","--no-renames","--no-abbrev",x,y)
assert raw(a,b)==raw(c,d)
assert g("rev-parse",b+":formal_math")==g("rev-parse",d+":formal_math")
for x,y in ((a,b),(c,d)):
 print(x,y,subprocess.check_output(["git","patch-id","--stable"],input=g("diff",x,y)).decode().strip())
files=g("diff","--name-only",c,d).decode().splitlines()
assert all(s.startswith("A\t") for s in g("diff","--name-status",c,d).decode().splitlines())
body=Path("/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2636-r1/pr-body.log").read_text()
counts={p:(int(n),int(t)) for p,n,t in re.findall(r"\| `([^|`]+\.lean)` \| (\d+) \| (\d+) \|",body)}
nt=nl=0; different=0
for p in files:
 fn=Path(p).name
 grp=80 if "Fm80" in fn else 82 if "Fm82" in fn else 81
 sha={80:"d9fc2f635cec070c26258716b18c7093a7df091f",81:"779ee5c3261570cc1d1286224e1334973bbbb214",82:"f166def29868cd2c2c5ff03d04868f6b3bfb1ec8"}[grp]
 before=g("show",sha+":pre-research/fm-pre-w4-audit-draft-fm"+str(grp)+"/draft/"+p)
 after=Path(p).read_bytes()
 opts=[l for l in before.splitlines(True) if l.lstrip().startswith(b"set_option ")]
 assert b"".join(l for l in before.splitlines(True) if l not in opts)==after
 assert not re.search(rb'\b(?:sorry|admit|native_decide|axiom|unsafe|extern|implemented_by|partial|set_option)\b|#eval|^\s*(?:public\s+)?import Mathlib\s*$',after,re.M)
 n,t=after.count(b"\n"),len(re.findall(rb"^theorem ",after,re.M))
 assert counts[p.split("Chan/Audit/")[1]]==(n,t)
 nt+=t;nl+=n;different+=bool(opts)
 print(fn,n,t,"删选项行",len(opts))
print("合计",len(files),nl,nt,"原样",len(files)-different,"仅删选项",different)
def inventory(sha):
 paths=g("ls-tree","-r","--name-only",sha,"formal_math").decode().splitlines()
 return {p for p in paths if re.fullmatch(r"formal_math/(?:Chan(?:|Test|Challenge|Explore|Dyn)/.+|Chan(?:|Explore))\.lean",p)}
al,be=inventory(c),inventory(d)
assert be-al==set(files) and not(al-be)
print("基线",len(al),"头",len(be),"证明线",len(inventory("25f7bebb53895d491a4618eede89bb391db47676")))
for f in sorted(inventory("25f7bebb53895d491a4618eede89bb391db47676")-al):print("证明线新增",f)
for f in files:
 name=f.removeprefix("formal_math/").removesuffix(".lean").replace("/",".")
 assert Path("formal_math/.lake/build/lib/lean",name.replace(".","/")+".olean").exists()

