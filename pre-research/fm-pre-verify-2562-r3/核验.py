from pathlib import Path
import itertools, re, subprocess as sp, yaml, collections, json
D=Path(__file__).resolve().parent
R=D/'target'
base='c2b2586c5504c5f022fa0bc1ef8d35e4e87c0ca6'
def git(*a): return sp.check_output(['git','-C',str(R),*a]).decode()
def read(rev,f): return (R/f).read_text() if rev=='head' else git('show',rev+':'+str(f))
# 先取完整注释块。注释外引号内的斜杠不打开注释。
def lex(s):
    i=0; match=re.compile(r'--|/-|"')
    while m:=match.search(s,i):
        a=m.start()
        if m[0]=='"':
            i=m.end()
            while i<len(s) and s[i]!='"':
                i+=2 if s[i]=='\\' else 1
            i+=1; continue
        if m[0]=='--':
            z=s.find('\n',a); z=len(s) if z<0 else z
            yield a,z,a+2,z
        else:
            bal=1
            for q in re.finditer(r'/-|-/',s[a+2:]):
                bal+=1 if q[0]=='/-' else -1
                if not bal: break
            assert bal==0
            z=a+2+q.end()
            yield a,z,a+2+(s[a+2:a+3] in ('-','!')),z-2
        i=z
def stripped(s):
    t=[]; p=0
    for a,z,_,_ in lex(s):
        i=s.rfind('\n',0,a)+1
        # 整行皆为注释时，连同行首空格和行终止一并去掉；保留其他一切字节
        if i>=p and not s[i:a].strip() and s[z:z+1]=='\n': a,z=i,z+1
        t.append(s[p:a]); p=z
    return ''.join(t)+s[p:]
files=[p for p in git('ls-files','formal_math/*.lean').splitlines() if '/verification/' not in p and '/Chan/Audit/Literal/' not in p]
changed=git('diff','--name-only',base,'HEAD').splitlines()
for f in changed:
    if f.endswith('.lean'):
        a,b=[stripped(read(rev,f)) for rev in (base,'head')]
        print('剥除注释',f,a==b); assert a==b
def norm(s):return s.replace('`','').replace('**','')
Y='formal_math/formalization.yaml'; H='formal_math/HISTORY.md'
def ledger(rev):
    data=yaml.safe_load(read(rev,Y)); by={a['id']:a for a in data}; assert len(data)==len(by)
    pairs=re.findall(r'^- \*\*(B-\d+)\*\*（[^\n）]*）：(.*)$',read(rev,H),re.M)
    hist=dict(pairs); non={k:v['history_revision'] for k,v in by.items() if v['history_revision']}
    assert len(pairs)==len(hist) and set(hist)==set(non) and all(norm(hist[k])==norm(v) for k,v in non.items())
    return by,non
old,_=ledger(base); new,non=ledger('head')
assert set(old)==set(new) and all(old[k][v]==new[k][v] for k in new for v in ('disposition','delivery_state','audit_status','target_audit_status'))
print('台账',len(new),len(non),{k for k in new if old[k]!=new[k]})
for k in ('B-7','B-36','B-42'):print(k,new[k]['title'])
docs={p.name[:3]:p.read_text().splitlines() for p in (R/'docs/chanlun/text/blog').glob('[0-9][0-9][0-9]-*.md')}
tag=re.compile(r'\[(?:(二级旁证)\s+)?(\d+):(\d+)\]\s*(.+)')
nums='[零〇一二三四五六七八九十百0-9]+'
ref=re.compile(r'(?<![0-9])(\d{1,3})(?:-第\d+课\.md)?\s*[:：]\s*(\d+)|第\s*('+nums+r')\s*课[的\s]*第?\s*('+nums+r')\s*行')
def audit(rev):
    rows=[]; refs=[]; odd=[]; follow=[]; qlines=[]; asian=collections.Counter()
    for f in files:
        s=read(rev,f)
        for a,z,b,e in lex(s):
            n=s.count('\n',0,b)+1; texts=s[b:e].splitlines()
            for j,line in enumerate(texts):
                t=line.strip(); number=n+j
                if m:=tag.fullmatch(t):
                    tier=2 if m[1] else 1
                    lesson=m[2]; idx=int(m[3]); q=m[4]
                    wrapped=q.startswith('「') and q.endswith('」')
                    if wrapped: q=q[1:-1]
                    src=docs[lesson]; orig=src[idx-1]; position=orig.find(q)
                    ok=position>=0
                    if tier==1:
                        ok &= idx<next(k for k,u in enumerate(src,1) if '↑正文' in u)
                        ok &= not bool(re.match(r'^\s*(?:[（(]\s*)?(?:娇注|编者注|娇|注)\s*[:：]',orig))
                    # 明示注释即使注记位于摘录左方，也比较整个注释的区间
                    for marker in re.finditer(r'[（(]\s*(?:娇注|编者注|娇|注)\s*[:：]',orig):
                        depth=1; end=marker.end()
                        while end<len(orig) and depth:
                            depth+=int(orig[end] in '(（')-int(orig[end] in ')）');end+=1
                        if position<end and position+len(q)>marker.start(): ok=False
                    rows.append((f,number,lesson,idx,tier,wrapped,q,ok,orig))
                    rest=[u.strip() for u in texts[j+1:] if u.strip()]
                    if rest and not tag.fullmatch(rest[0]): follow.append((f,number,rest[0]))
                else:
                    for m in ref.finditer(t):
                        lesson=(m[1] or m[3]).zfill(3); idx=int(m[2] or m[4]); assert 1<=idx<=len(docs[lesson])
                        refs.append((f,number,lesson,idx,t))
                    if any(c in t for c in '「」“”『』‘’"') and re.search(r'[\u3400-\u9fff]',t):
                        qlines.append((f,number,t))
                    if re.search(r'[:：]\s*\d|\.md|课.{0,15}行|【.{0,8}课',t): odd.append((f,number,t))
    return rows,refs,odd,follow,qlines
for rev in (base,'head'):
    rows,refs,odd,follow,qlines=audit(rev)
    print(rev,len(files),len(rows),'一级',sum(r[4]==1 for r in rows),'裸',sum(not r[5] for r in rows),'叙述',len(refs),'错误',[(r[0],r[1]) for r in rows if not r[7]],'续行',follow)
print('省略号',sum(bool(re.search(r'…|\.{3}',r[6])) for r in rows))
print('外层带括号源行命中',sum(bool(re.search('[（(]',r[8])) for r in rows),'括号或娇不同摘文',len({r[6] for r in rows if re.search('[（()）娇]',r[6])}))
for name,data in [('叙述',refs),('其他线索',odd),('叙述引号',qlines)]:
    (D/(name+'.txt')).write_text('\n'.join('\t'.join(map(str,r)) for r in data))
bare=[r for r in rows if not r[5]]
# 取不同课行、兼顾带括号的节引、长短句与正文及二级，用固定等距索引补足。
uniq={}; sample=[]
for r in bare:uniq.setdefault((r[2],r[3]),r)
u=list(uniq.values())
for r in [min(u,key=lambda r:len(r[6])),max(u,key=lambda r:len(r[6])),*([r for r in u if r[4]==2][:3]),*([r for r in u if re.search('[（(]',r[8])][:4]),*[u[i*len(u)//30] for i in range(30)]]:
    if r not in sample: sample.append(r)
    if len(sample)==30:break
with (D/'抽查.txt').open('w') as o:
    for r in sample:
        f,n,l,i,_,_,q,_,src=r
        code=(R/f).read_text().splitlines()
        print(f'{f}:{n} [{l}:{i}]\n前：{code[n-2]}\n摘：{q}\n后：{code[n]}\n源：{src}\n',file=o)
with (D/'含括号来源.txt').open('w') as o:
    for l,i,src in sorted({(r[2],r[3],r[8]) for r in rows if re.search('[()（）娇]',r[8])}):
        print(l,i,src,file=o)

for pat in (r'[（(][^）)]*注[：:][^）)]*[）)]',r'[（(]\s*(?:娇注|编者注|娇|注)\s*[:：]'):
    hit=collections.Counter(f'{r[2]}:{r[3]}' for r in rows if re.search(pat,r[8]))
    print('括注来源',sum(hit.values()),dict(sorted(hit.items())))
print('非指定引号行开引号',sum(any(c in line for c in '「“') for _,_,line in qlines),'含任一中文引号',sum(any(c in line for c in '「」“”') for _,_,line in qlines))
print('含原文省略符号处',[(r[2],r[3]) for r in rows if re.search(r'…|\.{3}',r[6])])
