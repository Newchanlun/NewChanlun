from pathlib import Path
import re,subprocess
def g(*args): return subprocess.check_output(["git",*args])
def raw(x,y): return g("diff","--raw","-z","--no-renames","--no-abbrev",x,y)
def pid(x,y):return subprocess.check_output(["git","patch-id","--stable"],input=g("diff",x,y)).decode().split()[0]
a,v="37cb70ab3d02c490e6c244e5d694de530c5bad6b","8c2aa9ef804b29e2f3faebb4b04f3bb21a6cff8c"
d,old,f,b,h="d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d","3d41ce2a727127a7068b85c2ec1b55c929cd5c78","5fcbf7e0f791338c39fb43daa7b1d026b3334321","6ee0c9cdf6ba31283d94883f2830aa833cde8109","dc50ea726ed52eeab5741b63b15dc9564ddc0634"
for x,y in [(a,v),(d,old),(d,f),(b,h)]:print("基线，头，稳定补丁标识",x,y,pid(x,y),flush=True)
for x,y,i,j in [(a,v,d,old),(d,f,b,h)]:
 print("原始差分字节数、相等",len(raw(x,y)),raw(x,y)==raw(i,j))
 assert raw(x,y)==raw(i,j)
for s in [v,old,f,h]:print("父提交与 formal_math 树",g("show","-s","--format=%H %P",s).decode().strip(),g("rev-parse",s+":formal_math").decode().strip())
print("共同祖先",g("merge-base",b,h).decode().strip())
for x,y in [(a,d),(d,b)]: print("基线间差分",x,y,g("diff","--name-status",x,y).decode())
print("返修完整差分统计",g("diff","--numstat",old,f).decode(),sep="\n")
items=g("diff","--name-status","--no-renames",b,h).decode().splitlines()
print("本轮文件状态",*items,sep="\n")
assert len(items)==19 and all(s.startswith("A\tformal_math/Chan/Audit/") for s in items)
cur=oldn=nt=match=0
for s in items:
 p=s.split("\t")[1]
 fn=Path(p).name
 group=80 if "Fm80" in fn else 82 if "Fm82" in fn else 81
 sha={80:"d9fc2f635cec070c26258716b18c7093a7df091f",81:"779ee5c3261570cc1d1286224e1334973bbbb214",82:"f166def29868cd2c2c5ff03d04868f6b3bfb1ec8"}[group]
 draft=g("show",f"{sha}:pre-research/fm-pre-w4-audit-draft-fm{group}/draft/{p}")
 previous=g("show",old+":"+p);now=g("show",h+":"+p)
 nolines=b"".join(l for l in draft.splitlines(True) if not l.lstrip().startswith(b"set_option "))
 assert previous==nolines
 option=len(draft.splitlines())-len(previous.splitlines())
 n=now.count(b"\n");t=len(re.findall(rb"^theorem\s",now,re.M))
 print(fn,"旧行",previous.count(b"\n"),"现行",n,"定理",t,"删选项",option,"改文档",previous!=now,"草稿相同",draft==now,flush=True)
 cur+=n;oldn+=previous.count(b"\n");nt+=t;match+=draft==now
print("首轮与本轮行数、定理数、与草稿相同文件数",oldn,cur,nt,match)
def contents(x):
 return {p for p in g("ls-tree","-r","--name-only",x,"formal_math").decode().splitlines() if re.fullmatch(r"formal_math/(?:Chan(?:Test|Challenge|Explore|Dyn)?/.+|Chan(?:Explore)?)\.lean",p)}
for x in [d,b,old,h,"25f7bebb53895d491a4618eede89bb391db47676"]:print("内容模块",x,len(contents(x)))
