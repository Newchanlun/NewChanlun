from pathlib import Path
import re,collections
P=Path('checkout/pre-research/fm-pre-2597-second/lean/Research2597')
def uncomment(s):
    i=d=0; o=[]
    while i<len(s):
        if s[i:i+2]=='/-': d+=1;i+=2;continue
        if d and s[i:i+2]=='-/': d-=1;i+=2;continue
        if not d and s[i:i+2]=='--':
            i=s.find('\n',i)
            if i<0:break
        if not d:o.append(s[i])
        elif s[i]=='\n':o.append('\n')
        i+=1
    return ''.join(o)
names=[]
with open('logs/全部公开定理.txt','w') as fp:
    for name in ['Defs','Structure','CasesAndWitnesses','AxiomsCheck']:
        f=P/(name+'.lean');s=f.read_text();u=uncomment(s)
        assert not re.search(r'\b(sorry|sorryAx|admit|native_decide|axiom|axioms)\b', re.sub(r'(?m)^#print axioms .*$','',u))
        for m in re.finditer(r'(?ms)^theorem (\w+).*?(?= :=\s*by)',s):
            print(f.name,'行',s[:m.start()].count('\n')+1,m.group(),file=fp)
            names.append(m.group(1))
s=Path('logs/Research2597.AxiomsCheck.log').read_text()
c=re.findall(r"'Research2597\.(\w+)' depends on axioms: \[([^\]]*)\]",s)
assert len(c)==len(names)==len(set(names))==56 and set(names)=={n for n,_ in c}
counts=collections.Counter(tuple(a.split()) for n,a in c)
allow={'propext','Classical.choice','Quot.sound'}
assert all(set(re.findall(r'[\w.]+',a))<=allow for n,a in c)
print('研究稿公开定理、清单、编译输出同集，共',len(names),'条。源码去注释检查通过。')
for k,v in counts.items():print(v,'条：',' '.join(k))
