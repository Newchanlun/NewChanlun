from pathlib import Path
from subprocess import check_output
import re,yaml,difflib
w=Path(__file__).resolve().parents[1]
def git(*a):return check_output(['git','-C',w/'src',*a]).decode()
p='c53ec011704d22115c90d7bd335afb774d189eae'
h='560ae8a6b5d34972c20583c8ee6acbe5b12e5119'
b='703d9e2c18c6b604016e41f6fcc149f0f4abe38e'
def blob(t,s):return git('show',t+':formal_math/'+s)
def ledger(t):return yaml.safe_load(blob(t,'formalization.yaml'))
def hist(t):
    y=ledger(t)
    x={i['id']:i['history_revision'] for i in y if i['history_revision']}
    pairs=re.findall(r'^- \*\*(B-\d+)\*\*（[^）]+）：(.+)$',blob(t,'HISTORY.md'),re.M)
    z={k:v.replace('`','').replace('**','') for k,v in pairs}
    assert len(y)==46 and len(x)==len(z)==len(pairs)==35 and x==z
    return x
def ledcheck(a):
    old,new=ledger(a),ledger(h)
    changes=[(v['id'],k) for u,v in zip(old,new) for k in u.keys()|v.keys() if u.get(k)!=v.get(k)]
    assert changes==[('B-10','history_revision'),('B-21','history_revision')]
    print(a,'至本头，字段差异',changes,'；46 条的四个状态字段全部不变。')
for revision in (b,p):ledcheck(revision)
prev,now=hist(p),hist(h)
body=(w/'records/PR.md').read_text().splitlines()
old=(w.parent/'fm-pre-verify-2606-r1/records/PR.md').read_text().splitlines()
changes=[(t,i+1,j,k+1,l) for t,i,j,k,l in difflib.SequenceMatcher(None,old,body,autojunk=False).get_opcodes() if t!='equal']
print('正文差分，旧新版行号',changes)
assert body[101]==now['B-10']
for k,i,j in [('B-10',136,140),('B-21',145,149)]:
    a,b2=body[i-1].strip(),body[j-1].strip()
    assert prev[k].count(a)==1 and prev[k].replace(a,b2)==now[k]
for f,rows in [('formalization.yaml',[806,1377]),('HISTORY.md',[14,25])]:
    a,b2=[blob(t,f).splitlines(True) for t in (p,h)]
    assert len(a)==len(b2) and [i for i,(x,y) in enumerate(zip(a,b2),1) if x!=y]==rows
assert not git('diff',p,h,'--','formal_math/Chan/Defs/Signal/Points.lean')
assert not git('diff',b,h,'--','formal_math/statement-lock.json')
print('修订 35/35 与 HISTORY 同句；正文 B-10 第 102 行逐字相等；末节的两组改前改后均能唯一替换还原现头。Points 相对第一轮、声明锁相对基线零差分。')
