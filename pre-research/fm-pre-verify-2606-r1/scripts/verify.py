from pathlib import Path
from subprocess import check_output
import re, json, yaml
from copy import deepcopy
w=Path(__file__).resolve().parent.parent
r=w/'src'
def g(*args): return check_output(['git','-C',r,*args])
base='cbad303db76b8496c8764e51ff1494ce2008c9f9'; head='c53ec011704d22115c90d7bd335afb774d189eae'
ps='formal_math/Chan/Defs/Signal/Points.lean'; ys='formal_math/formalization.yaml'; hs='formal_math/HISTORY.md'
def blob(rev,f):return g('show',f'{rev}:{f}')
def span(b,i,j):return b.splitlines(keepends=True)[i-1:j]
def strip(b):
    # Points.lean 的字符串、行注释与可嵌套的块注释分开处理。
    i=d=0; out=bytearray()
    while i<len(b):
        if d:
            if b.startswith(b'/-',i):d+=1;i+=2
            elif b.startswith(b'-/',i):d-=1;i+=2
            else:i+=1
        elif b.startswith(b'/-',i):d=1;i+=2
        elif b.startswith(b'--',i):
            n=b.find(b'\n',i);i=n if n>=0 else len(b)
        elif b[i]==34:
            j=i+1
            while b[j]!=34:
                j+=2 if b[j]==92 else 1
            out.extend(b[i:j+1]);i=j+1
        else:out.append(b[i]);i+=1
    assert not d
    return bytes(out)
P,Q=(blob(t,ps) for t in (base,head)); S,T=map(strip,(P,Q))
assert S==T
def norm(s):return b''.join(x.rstrip()+b'\n' for x in s.splitlines() if x.strip())
assert norm(S)==norm(T)
print('去注释，基线及头',len(S),len(T),'；再规范化',len(norm(S)),len(norm(T)))
def quotes(s): return [x for x in s.splitlines(keepends=True) if re.match(rb'^\[\d{3}:\d+\]',x)]
assert quotes(P)==quotes(Q)
print('原引文行逐字节不变',len(quotes(Q)))
e=[133,155,162]
assert b''.join(x for i,x in enumerate(Q.splitlines(keepends=True),1) if i not in e)==P
assert not g('diff',base,head,'--','formal_math/statement-lock.json')
f=(w/'records/FINAL.md').read_text().splitlines()[12].removeprefix('  > ')
assert f.replace('`secondStrength?`','`Chan.Defs.Signal.secondStrength?`')==Q.decode().splitlines()[132]
print('定稿第13行仅作全限定名替换，三处新增行删除后复原基线，声明锁差分为空')
def obj(t):return yaml.safe_load(blob(t,ys))
a,b=map(obj,(base,head));assert len(a)==len(b)==46
states=['disposition','delivery_state','audit_status','target_audit_status']
for u,v in zip(a,b):
    assert all(u[k]==v[k] for k in states)
    if u['id']=='B-10':
        z=deepcopy(v); z['history_revision']=u['history_revision']; assert z==u
        assert u['history_revision'].split('，与答疑')[1]==v['history_revision'].split('；上述版本四口径与答疑')[1]
    else: assert u==v
for path,line in [(ys,806),(hs,14)]:
    before=blob(base,path).splitlines(keepends=True); after=blob(head,path).splitlines(keepends=True)
    assert [i for i,(x,y) in enumerate(zip(before,after),1) if x!=y]==[line] and len(after)==len(before)
def histories(t):
    x={v['id']:v['history_revision'] for v in obj(t) if v['history_revision']}
    y=re.findall(r'^- \*\*(B-\d+)\*\*（[^）]+）：(.+)$',blob(t,hs).decode(),re.M)
    assert len(x)==len(y)==len(dict(y))==35
    for k,j in y:assert j.replace('`','').replace('**','')==x[k]
for t in (base,head):histories(t)
print('台账46条，仅 B-10 一字段变化；四状态未动；两版均35/35对齐；原句“与答疑”之后逐字保留')
# 每条引文都须存在，不跳过无法定位的课程或行。
blogs={p.name[:3]:p.read_text().splitlines() for p in (r/'docs/chanlun/text/blog').glob('[0-9][0-9][0-9]-*.md')}
cit=0
for v in b:
    for c in v['citations']:
        lesson,n=c['cite'].split(':'); assert c['quote'] in blogs[lesson][int(n)-1];cit+=1
print('台账逐条引文可定位，对应行含原串',cit)
body=json.loads((w/'records/pr.json').read_bytes())['body']
(w/'records/PR.md').write_bytes(body.encode())
blocks=re.findall(r'^```text\n(.*?)\n```$',body,re.M|re.S)
expected=[b''.join(span(s,i,j)).decode().rstrip('\n') for s,i,j in [(P,130,137),(Q,130,138),(P,153,154),(Q,154,156),(P,159,161),(Q,161,164)]]
expected +=[next(v for v in tab if v['id']=='B-10')['history_revision'] for tab in (a,b)]
for i,(p,q) in enumerate(zip(expected,blocks),1): print('正文摘录',i,p==q)
assert blocks==expected
for t in (base,head):
    assert re.findall(r'`([0-9:]+)`',blob(t,hs).decode().splitlines()[13])==['052:516','013:26','086:80','053:30']
names=sorted(set(re.findall(r'Chan\.Defs\.[a-zA-Z0-9_.?]+','\n'.join([Q.decode().splitlines()[i-1] for i in e]+[expected[-1]]))))
assert len(names)==7
short=[n.removeprefix('Chan.Defs.Signal.').removeprefix('Chan.Defs.Alt.') for n in names]
driver='import Chan.Defs.Signal.Points\n'+'\n'.join('#check @'+n for n in names)+'\nopen Chan.Defs.Signal Chan.Defs.Alt\n'+'\n'.join('#check @'+n for n in short)+'\n'
(w/'scripts/Names.lean').write_text(driver)
print('待解析名称',names,short)
changed=[Q.decode().splitlines()[i-1] for i in e]+[expected[-1]]
assert all(not re.search(r'[\u2013\u2014]|--|淘汰|[\U0001f300-\U0001faff\u2600-\u27bf]|唯一|完整',s.replace('不作为唯一完整定义冻结','')) for s in changed)
toks='第二类|二类|二买|二卖|secondStrength'
for fp in (ys,hs):
    hits=[]
    for i,line in enumerate(blob(head,fp).decode().splitlines(),1):
        m=re.match(r'- id: "(B-\d+)"|^- \*\*(B-\d+)\*\*',line)
        if m: ident=m[1] or m[2]
        if re.search(toks,line):hits.append(f'{i} {ident} {line}')
    (w/'logs'/('命中-'+Path(fp).name+'.txt')).write_text('\n'.join(hits)+'\n')
    print(fp, '命中行',len(hits), '条目',sorted({x.split()[1] for x in hits},key=lambda s:int(s[2:])))
