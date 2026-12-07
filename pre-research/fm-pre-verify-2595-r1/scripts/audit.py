from pathlib import Path
import subprocess as sp,re,yaml
root=Path(__file__).resolve().parents[1]; co=root/'checkout'; logs=root/'logs'
H='479b57481a69ea784588d961b18328f45a7d0bcf'; B='e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4'
def blob(r,p):
    return sp.check_output(['git','-C',str(co),'show',f'{r}:formal_math/{p}']).decode()
s=(logs/'PR正文.md').read_text().splitlines()
def lines(f,a,b):return '\n'.join(f.splitlines()[a-1:b])
def excerpt(a,b):return '\n'.join(s[a-1:b])
for ref,p,a,b,i,j in [(B,'Chan/Defs/Path/History.lean',89,90,20,21),(H,'Chan/Defs/Path/History.lean',89,90,26,27),(B,'Chan/Defs/Level/Canonical.lean',71,75,42,46),(H,'Chan/Defs/Level/Canonical.lean',71,76,51,56)]:
    assert lines(blob(ref,p),a,b)==excerpt(i,j);print(p,a,b,'正文',i,j,'相等')
for y,h,i,j in [(207,7,74,84),(1304,23,107,117),(1348,24,139,149)]:
    for ref,shift in [(B,0),(H,5)]:
        x=lines(blob(ref,'formalization.yaml'),y,y); t=yaml.safe_load(x)['history_revision'].partition('。')[0]+'。'
        z=lines(blob(ref,'HISTORY.md'),h,h).split('）：',1)[1].partition('。')[0]+'。'
        assert t==s[i+shift-1] and z==s[j+shift-1]
        print('台账',y,h,'正文',i+shift,j+shift,'相等')
ce=(root/'scripts/counterexamples.lean').read_text()
for a,b in ((32,34),(61,66),(94,99),(127,131),(159,163),(165,167)):
    x=excerpt(a,b);assert x in ce; print('正文反例摘录',a,b,'相等')
y=blob(H,'formalization.yaml')
d=blob(H,'Chan/Defs/Dynamics/Divergence.lean')
# 剥去块注释但保留行数，对全文件声明逐个取显式签名与定义体
d=re.sub(r'/-.*?-/',lambda m:'\n'*m[0].count('\n'),d,flags=re.S)
d=re.sub(r'--[^\n]*','',d)
defs=list(re.finditer(r'^(?:def|abbrev|structure|inductive) (\S+)',d,re.M)); found=[]
for n,m in enumerate(defs):
    a=d[m.start():defs[n+1].start() if n+1<len(defs) else len(d)]
    sig,_,body=a.partition(':=')
    if '(mode : ForceCompareMode)' not in sig:continue
    assert re.search(r'\bmode\b',body) and not re.search(r'\.(?:strict|nonStrict)\b',body)
    name=m[1]; found.append(name); print(d[:m.start()].count('\n')+1,name, ' '.join(sig.split()))
b3=next(t['history_revision'] for t in yaml.safe_load(y) if t['id']=='B-3')
enum=b3.split('Divergence.lean 中的 ')[1].split(' 这 22 条')[0]
assert re.findall(r'Chan\.Defs\.Dynamics\.([A-Za-z.0-9_?]+)',enum)==found and len(found)==22
for ref in (B,H):
    yy=yaml.safe_load(blob(ref,'formalization.yaml')); hist=blob(ref,'HISTORY.md')
    cs=[c for row in yy for c in row['citations']]
    for c in cs:
        l,n=str(c['cite']).split(':'); f,=list((co/'docs/chanlun/text/blog').glob(f'{int(l):03}-*.md'))
        assert c['quote'] and c['quote'] in f.read_text().splitlines()[int(n)-1]
    print(ref,'引文',len(cs))
for p in ('HISTORY.md','formalization.yaml'):
    old,new=[blob(r,p).splitlines(keepends=True) for r in (B,H)]
    for n,(a,b) in enumerate(zip(old,new,strict=True),1):
        if a!=b:assert a.partition('。')[2]==b.partition('。')[2];print(p,n,'首句后逐字节相等')
