from pathlib import Path
import re, subprocess as s, json
root=Path("checkout/formal_math")
def git(*args): return s.check_output(["git","-C","checkout",*args],text=True)
def paths(a,b): return set(git("diff","--name-only",a,b).splitlines())
def modules(p): return {x[12:-5].replace("/",".") for x in p if x.endswith(".lean")}
a="ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb"
u,p=paths(a,"HEAD^2"), paths("HEAD^2","HEAD")
print("路径交集",sorted(u&p))
def closure(mods):
    seen=set(); todo=list(mods)
    while todo:
        m=todo.pop()
        if m in seen: continue
        seen.add(m)
        path=root/(m.replace(".","/")+".lean")
        imports=re.findall(r"^\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)",path.read_text(),re.M)
        todo.extend(x for x in imports if x.startswith(("Chan.","ChanTest.")))
    return seen
for left,right in [(u,p),(p,u)]:
    print("传递导入交集",sorted(closure(modules(left))&modules(right)))
for f in ["formalization.yaml","HISTORY.md","statement-lock.json"]:
    patch=git("diff","-U0","HEAD^2","HEAD","--","formal_math/"+f)
    print(f,"变更引用对侧新模块",sorted(m for m in modules(u) if m in patch or m.rsplit(".",1)[1] in patch))
f="formal_math/statement-lock.json"
old=json.loads(git("show","HEAD^2:"+f)); new=json.loads((Path("checkout")/f).read_text())
print("新增",sorted(new.keys()-old.keys()),"修改",sum(new[k]!=old[k] for k in new.keys()&old.keys()),"删除",len(old.keys()-new.keys()))
