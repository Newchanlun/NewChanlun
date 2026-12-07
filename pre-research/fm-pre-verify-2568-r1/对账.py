from pathlib import Path as P
import re,collections,difflib,json
W=P(__file__).resolve().parent
cd=W/'checkout'; pkg=cd/'formal_math'
new=sorted([*pkg.glob('Chan/Proofs/DivergenceLimits*.lean'),*pkg.glob('ChanTest/Fm2556*.lean')])
src=sorted((W/'原料/pre-research').glob('*/*.lean'))
def decls(files):
    found={}
    for f in files:
        s=f.read_text()
        s=re.sub(r'/\-.*?\-/|--[^\n]*',lambda m:'\n'*m[0].count('\n'),s,flags=re.S)
        ls=s.splitlines(); ns=[]
        anchors=re.compile(r'^(?:(?:private |noncomputable )?(?:theorem|def|inductive|example|lemma|axiom|abbrev|structure)\b|end\b|namespace\b|#|set_option\b|universe\b|open\b)')
        for j,line in enumerate(ls):
            if line.startswith('namespace '): ns.append(line.split()[1]);continue
            if line.startswith('end '):ns.pop();continue
            m=re.match(r'^(private )?(theorem|lemma|def|inductive|example|axiom|abbrev|structure) ([^ :({]+)',line)
            if not m:continue
            k=next((k for k in range(j+1,len(ls)) if anchors.match(ls[k])),len(ls))
            body=' '.join(' '.join(ls[j:k]).split());name='.'.join(ns+[m[3]])
            assert name not in found,name
            found[name]=(f,j+1,'私有' if m[1] else '公开',m[2],body)
    return found
S,D=decls(src),decls(new)
def norm(s):
    s=re.sub(r'(Research2556\.Part[1-5]|ChanTest\.Fm2556\w+|Chan\.Proofs\.DivergenceLimits\w+)\.', '',s)
    return s.replace('private def ','def ')
def sig(s):
    return re.split(r' :=\s*(?:by\b|rfl\b|fun\b|Iff\.rfl|⟨|$)',s,maxsplit=1)[0]
rows=re.findall(r'^\| `(fm-pre-[^`]+)` \| (\d+) \| (公开|私有) \| `([^`]+)` \| `([^`]+)` \| `([^`]+)` \|$',(W/'PR.md').read_text(),re.M)
ss=[];dd=[];stats=collections.Counter(); detail=[]
for file,line,vis,a,path,b in rows:
    A=S[a];B=D[b];ss.append(a);dd.append(b)
    assert A[0]==W/'原料/pre-research'/file and A[1]==int(line) and A[2]==B[2]==vis and B[0]==cd/path,(a,b,A[:4],B[:4])
    x,y=norm(A[4]),norm(B[4])
    if x!=y:
        detail.append((a,b,'陈述一致' if sig(x)==sig(y) else '查差异',[(t,i) for t,i in []],list(difflib.unified_diff(x.split(),y.split(),n=6))))
    stats[(file.split('/')[0],vis)]+=1
assert len(ss)==len(set(ss))==len(dd)==len(set(dd))==127
assert set(ss)=={k for k,v in S.items() if v[3] in ('theorem','lemma')}
assert set(dd)=={k for k,v in D.items() if v[3] in ('theorem','lemma')}
print('去向表',len(ss),stats)
for a,b,label,_,df in detail:print('差异',a,b,label,' '.join(df))
print('其余定理（含证明体）在命名空间和空白归一后相同：',127-len(detail))
ds=[v for k,v in D.items() if v[3] in ('def','inductive')]
print('源/目的辅助声明数',len(S)-len(ss),len(ds))
unmatched=[]
for k,v in S.items():
    if k in ss:continue
    candidates=[(dk,dv) for dk,dv in D.items() if dk.split('.')[-1]==k.split('.')[-1] and dv[3]==v[3]]
    matches=[(dk,dv) for dk,dv in candidates if norm(v[4])==norm(dv[4])]
    if not matches:
        unmatched.append((k,candidates))
        print('辅助差异',k)
        for dk,dv in candidates:print(dk,' '.join(difflib.unified_diff(norm(v[4]).split(),norm(dv[4]).split(),n=3))[:1400])
    if v[2]=='私有':
        print('辅助可见性',k,[(dk,dv[2]) for dk,dv in candidates])
print('与源码正文一致的辅助声明',len(ds)-len(unmatched))
modules=['.'.join(f.relative_to(pkg).with_suffix('').parts) for f in new]
imports=''.join('import '+m+'\n' for m in modules)
(W/'逐条公理.lean').write_text(imports+''.join('#print axioms '+k+'\n' for k,v in D.items() if v[3]=='theorem' and v[2]=='公开'))
(W/'逐条去向.txt').write_text('\n'.join(f'{fil}:{ln} {a} {path}:{D[b][1]} {b} {vis}' for fil,ln,vis,a,path,b in rows)+'\n')
docs=[];full=set();bare=[];others=[]
for f in new:
    s=f.read_text(); base=modules[new.index(f)]
    for m in re.finditer(r'/(?:-!|--)(.*?)-/',s,re.S):
        n=s.count('\n',0,m.start())+1
        for q in re.findall(r'`([^`\n]+)`',m[1]):
            docs.append((f.name,n,q))
            if q.startswith(('Chan.','ChanTest.')) and re.fullmatch(r'[\w.?]+',q) and q not in modules:
                full.add(q)
            if re.fullmatch(r'[\w?.]+',q) and q not in modules:bare.append((f.name,n,q))
(W/'引文标记.txt').write_text('\n'.join(f'{p}:{n} {q}' for p,n,q in docs))
print('全限定名',len(full),sorted(full))

