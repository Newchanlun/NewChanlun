from pathlib import Path
import re,subprocess
d=Path(__file__).resolve().parent
w=d.parents[1]/"work/verify-2600-r5"
fr="907fe04797fb00ff48ff659ed9ff2a50e3008b4b"
hd="c27f31d66244c15e1d5b1242970afff839edd47f"
base="a4984f9c1204ea7bc6bc12c4c78be0175323e3f0"
def git(*args):return subprocess.check_output(["git","-C",w,*args]).decode()
mapping={"OrderIntervals":"Fm12Stmts","OrderIntervalsWitnesses":"Fm12Witnesses","HistoryBasics":"Fm13Stmts","SymmetryBasics":"Fm14Frozen","CutChainBasics":"Fm15AFrozen"}
def declarations(source):
    ns,=re.findall(r"^namespace (\S+)$",source,re.M)
    return {(ns+"."+n,k) for k,n in re.findall(r"^(?:@\[[^\]]+\] )?(theorem|abbrev|def) (\S+)",source,re.M)}
ban=re.compile(r"\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|partial|extern|set_option)\b|#eval\b")
(d/"refs-src").mkdir(exist_ok=True)
all_decls=set()
for path in git("diff","--name-only",base,hd).splitlines():
    s=git("show",hd+":"+path)
    mod=mapping[Path(path).stem]
    ref=git("show",fr+":pack/w3-stmts/"+mod+".lean")
    a,b=declarations(s),declarations(ref)
    assert a==b
    assert not (all_decls & a)
    all_decls.update(a)
    matches=ban.findall(s)
    nt=sum(k=="theorem" for _,k in a)
    print(path,"定理",nt,"辅助定义",len(a)-nt,"清单差",a^b,"禁用命中",matches)
    assert not matches
    ns,=re.findall(r"^namespace (\S+)$",ref,re.M)
    isolated=ref.replace("namespace "+ns+"\n","namespace Review2600."+ns+"\n").replace("end "+ns+"\n","end Review2600."+ns+"\n")
    assert isolated.replace("Review2600."+ns,ns)==ref
    (d/"refs-src"/(mod+".lean")).write_text(isolated)
ops={(a,b,c) for a,b,c in re.findall(r"^run_meta verifyFrozen \x60(\S+) \x60Review2600\.(\S+) (true|false)$",(d/"OriginalCompare.lean").read_text(),re.M)}
assert ops=={(n,n,"false" if k=="theorem" else "true") for n,k in all_decls}
ax=set(re.findall(r"^#print axioms (\S+)$",(d/"Axioms.lean").read_text(),re.M))
assert ax=={n for n,k in all_decls if k=="theorem"}
assert len(ops)==149 and len(ax)==133
print("候选、冻结原稿、第二轮比对程序：149 对，133 条公理查询。")

