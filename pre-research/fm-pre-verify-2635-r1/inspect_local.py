import re
from pathlib import Path
root=Path('/var/tmp/fm-pre-verify-2635-r1')
fm=root/'repo/formal_math'
d=Path(__file__).parent
pack=root/'pack/pack/w4-stmts'
pairs=[('20','CenterBasics','CenterBasicsWitnesses'),('30','KlineBasics','KlineBasicsWitnesses'),('40a','ProxyKernel','ProxyKernelWitnesses'),('40b','StructImpulseBasics','StructImpulseWitnesses')]
def decls(s):
    starts=list(re.finditer(r'(?m)^(?:(private) )?(?:noncomputable )?(theorem|abbrev|def) ([\w?!\x27]+)',s))
    for m in starts:
        k,name=m[2],m[3]
        start=m.start()
        if k=='theorem':
            finish=s.index(':=',m.end())
            sig=s[m.end():finish].strip()
        else:
            b=re.search(r'(?m)^(?:\S(?!>)|$)',s[m.end():].lstrip('\n')) if False else None
            end=re.search(r'\n(?=(?:/[-]|--|end\b|namespace\b|(?:private |noncomputable )*(?:abbrev|theorem|def)\s)|\s*\Z)',s[m.end():])
            finish=m.end()+end.start() if end else len(s)
            sig=s[m.end():finish].strip()
        yield (m[1] or '',k,name,sig,s.count('\n',0,start)+1)
def files():
    for id,a,w in pairs:
        yield fm/f'Chan/Proofs/{a}.lean', pack/f'Fm{id}Frozen.lean'
        yield fm/f'ChanTest/{w}.lean', pack/f'Fm{id}Witnesses.lean'
def clean(x):return ' '.join(x.split())
if __name__=='__main__':
    import collections
    for a,b in files():
        s=a.read_text()
        items=list(decls(s))
        print(a.name,len(s.splitlines()),collections.Counter((z[0],z[1]) for z in items))
        print('禁项',re.findall(r'\b(?:sorry|admit|native_decide|axiom|unsafe|extern|implemented_by|partial|set_option)\b|#eval|^import Mathlib$',s,re.M))
        out=[]
        for c in re.finditer(r'(?ms)^/-(?:!|\*|/)?(.*?)-/',s):
            line=s.count('\n',0,c.start())+1
            stmt=re.match(r'\s*((?:private |noncomputable )*(?:theorem|def|abbrev)\s+([\w?!\x27]+))',s[c.end():])
            if stmt and stmt[1].startswith('private'):continue
            sig=next((z[3] for z in items if stmt and z[2]==stmt[2]),'')
            out.append(str(line)+' '+clean(c[0])+' '+(stmt[1]+' '+clean(sig) if stmt else ''))
        (d/f'doc-{a.stem}.log').write_text('\n'.join(out)+'\n')
        fa={n:(k,clean(t)) for p,k,n,t,l in decls(b.read_text()) if not p}
        fb={n:(k,clean(t)) for p,k,n,t,l in items if not p}
        print('仅冻结',fa.keys()-fb.keys(),'仅提交',fb.keys()-fa.keys())
        for n in fa.keys()&fb.keys():
            if fa[n]!=fb[n]:print('差异',n,fa[n],fb[n])
