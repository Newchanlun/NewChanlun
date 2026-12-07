from repair import Path,re
pre=Path("refs-src")
pre.mkdir(exist_ok=True)
compare=Path("OriginalCompare.lean").read_text()
ops={(a,b,c) for a,b,c in re.findall(r"^run_meta verifyFrozen `(\S+) `Review2600\.(\S+) (true|false)$",compare,re.M)}
axioms=set(re.findall(r"^#print axioms (\S+)$",Path("Axioms.lean").read_text(),re.M))
found=set()
theorems=set()
for fp in sorted(Path("pack/w3-stmts").glob("*.lean")):
    s=fp.read_text()
    ns=re.findall(r"^namespace (\S+)$",s,re.M)
    assert len(ns)==1
    ns=ns[0]
    x=s.replace("namespace "+ns+"\n","namespace Review2600."+ns+"\n").replace("end "+ns+"\n","end Review2600."+ns+"\n")
    assert x.replace("Review2600."+ns,ns)==s
    (pre/fp.name).write_text(x)
    for k,n in re.findall(r"^(?:@\[expose\] )?(theorem|def|abbrev) (\S+)",s,re.M):
        fn=ns+"."+n
        found.add((fn,fn,"false" if k=="theorem" else "true"))
        if k=="theorem": theorems.add(fn)
assert found==ops and len(ops)==149
assert theorems==axioms and len(axioms)==133
print("原稿与比对程序同名配对 149 项，其中逐条打印公理 133 项。")
