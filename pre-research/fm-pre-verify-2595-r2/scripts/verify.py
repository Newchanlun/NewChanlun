from pathlib import Path
import re, subprocess as sp, yaml
from mechanical import strip_comments_raw
W=Path(__file__).resolve().parents[1]
C=W/'checkout'
def git(*a): return sp.check_output(['git','-C',C,*a])
def t(rev,path): return git('show',rev+':formal_math/'+path).decode()
B='ee083f94e12b6bcba2e8b906810f1495d1c0f33d'
A='479b57481a69ea784588d961b18328f45a7d0bcf'
H='HEAD'
p=(W/'logs/PR正文.md').read_text().splitlines()
for f,i,n,j in [('Chan/Defs/Path/History.lean',89,1,210),('Chan/Defs/Level/Canonical.lean',71,2,214)]:
    a,b=[strip_comments_raw(t(r,f).encode()) for r in (B,H)]
    assert a==b
    assert t(H,f).splitlines()[i-1:i-1+n]==[l.removeprefix('     ') for l in p[j-1:j-1+n]]
    print(f,'正文与源码逐字相等；剥注释后相等，字节',len(a))
fy='formalization.yaml'; fm='HISTORY.md'
def ledger(r):return {e['id']:e for e in yaml.safe_load(t(r,fy))}
def hist(r):return dict(re.findall(r'^- \*\*(B-\d+)\*\*（[^）]*）：(.+)$',t(r,fm),re.M))
def norm(s):return s.replace('`','').replace('**','')
for r in (B,H):
    y=ledger(r); h=hist(r)
    assert len(y)==46 and len(h)==35 and {k:norm(v['history_revision']) for k,v in y.items() if v.get('history_revision')}=={k:norm(v) for k,v in h.items()}
    print(r, '35/35 台账相符')
yb,yh=ledger(B),ledger(H)
assert [(k,col) for k in yb for col in set(yb[k])|set(yh[k]) if yb[k].get(col)!=yh[k].get(col)]==[(k,'history_revision') for k in ('B-3','B-19','B-20')]
print('46 条目四个状态字段与所有其他字段相等')
for key,iy,im in [('B-3',79,89),('B-19',112,122),('B-20',144,154)]:
    for old,new,prefix in [(ledger(A)[key]['history_revision'],yh[key]['history_revision'],p[iy-1]),(hist(A)[key],hist(H)[key],p[im-1])]:
        assert old.startswith(prefix)
        if key=='B-3':
            a,b=re.search(r'自「([^」]+)」起到「([^」]+)」止',p[220]).groups()
            target=prefix[:prefix.index(a)]+p[222].strip()
            assert prefix.endswith(b)
        elif key=='B-19':target=p[218].strip()
        else:
            target=prefix
            for a,b in re.findall(r'「([^」]+)」换成「([^」]+)」',p[224]):
                assert a in target
                target=target.replace(a,b)
        assert new==target+old[len(prefix):]
    print(key,'两份逐字套用第五节还原成功，后文不变')
names=set(re.findall(r'\bChan(?:\.[a-zA-Z0-9_?]+)+',' '.join([p[209],p[213],p[214],p[218],p[222]]+[yh[k]['history_revision'].split('。')[0] for k in ('B-3','B-20')])))
driver=['import Chan.Defs.Path.History','import Chan.Defs.Level.Canonical','import Chan.Defs.Dynamics.Divergence','import Chan.Proxy.Macd','import Chan.Audit.Literal.DynamicsAndAudit']+['#check @'+n for n in sorted(names)]
driver += ['open Chan.Defs Chan.Defs.Level Chan.Defs.Alt','universe u','variable (onBase : {A : Type u} → [LinearOrder A] → AltSeq A → GlobalPref)','#check Chan.Defs.Level.GlobalPrefLaws onBase']
(W/'scripts/名字.lean').write_text('\n'.join(driver)+'\n')
print('全限定名',len(names),'另检查完整法则应用')
