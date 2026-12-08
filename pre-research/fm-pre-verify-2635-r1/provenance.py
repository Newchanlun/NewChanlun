import re, collections
from inspect_local import root,pack,files,fm,Path
early=root/'early'
def read(path):
    s=re.sub(r'/-.*?-/|--[^\n]*','',path.read_text(),flags=re.S)
    return {n:' '.join(body.split(':= by sorry')[0].split()) for n,body in re.findall(r'(?ms)^theorem ([\w?!\']+)\s*(.*?)(?=^(?:(?:noncomputable |private )*(?:def |theorem |abbrev )|end\b|namespace |open )|\Z)',s)}
for before,after in [(early/'Original40b.lean',early/'r1/Fm40bStmts.lean'),(early/'r1/Fm40bStmts.lean',early/'r2/Fm40bStmts.lean'),(early/'Original40b.lean',pack/'Fm40bFrozen.lean')]:
    x,y=read(before),read(after)
    print(before.name,after.name,'相同',sum(x[k]==y[k] for k in x.keys()&y.keys()),'改写',[k for k in x.keys()&y.keys() if x[k]!=y[k]],'删除',x.keys()-y.keys(),'新增',y.keys()-x.keys())
for n in ['20','30','40a','40b']:
    s=(early/f'L{n}.md').read_text()
    rows=re.findall(r'(?m)^\|\s*\d+\s*\|[^\n]+\|\s*(\d+)\s*\|\s*$',s)
    print(n,'轮',collections.Counter(rows))
for a,b in files():
    if a.stem=='CenterBasicsWitnesses':
        print('冻结、提交 evens 导入',a.read_text().splitlines()[:13])
    if 'Witnesses' in a.stem:
        print(a.name,'逐字节相同',a.read_bytes()==b.read_bytes())
d=Path(__file__).parent
found=[]
for f in d.glob('lean-Audit*.log'):
    s=f.read_text()
    assert 'error:' not in s
    groups=re.findall(r"'([\w.?!']+)' depends on axioms: \[([^\]]*)\]",s)
    empty=re.findall(r"'([\w.?!']+)' does not depend on any axioms",s)
    found.extend(a for a,_ in groups)
    found.extend(empty)
    print(f.name,'公理',len(groups)+len(empty),sorted({t.strip() for _,g in groups for t in g.split(',')}))
assert len(found)==len(set(found))==265
