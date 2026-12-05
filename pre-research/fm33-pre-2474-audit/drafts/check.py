from pathlib import Path
from collections import Counter
import re, ast, subprocess
A=Path(__file__).resolve().parents[1]
T=A.parent/'fm33-pre-2474-table'
P=A/'NEW4'
G='/Users/silencehan/Projects/NewChanlun'
ref='d30836a667445adfa75ea4193db4a38af032f03f'
def git(*cmd):
    return subprocess.check_output(['git','-C',G,*cmd])
refroot='formal_math/Chan/Defs/'
files=git('ls-tree','-r','--name-only',ref,'--',refroot).decode().splitlines()
names={f[len(refroot):] for f in files}
local={x.relative_to(P/'Chan/Defs').as_posix() for x in (P/'Chan/Defs').rglob('*') if x.is_file()}
assert names==local
for f in files:
    assert git('show',ref+':'+f)==(P/'Chan/Defs'/f[len(refroot):]).read_bytes()
print('正本逐字节相同',len(files),'份，路径集合相同。')
alllean=[x for x in P.rglob('*.lean') if '.lake' not in x.parts]
bad=re.compile(r'\b(sorry|native_decide|axiom|unsafe|implemented_by|extern)\b')
hits=[(x,line) for x in alllean for line in x.read_text().splitlines() if bad.search(line)]
print('全项目 Lean 源文件',len(alllean),'项，六个完整词命中',len(hits)); assert not hits
axioms=(A/'logs/axioms.log').read_text().splitlines()
ax=Counter(re.fullmatch(r"'(.+)' depends on axioms: \[([^\]]+)\]",r)[2] for r in axioms)
print('公理分布',dict(ax))
pr=re.findall(r"^#print axioms (\S+)$",(A/'drafts/CheckAxioms.lean').read_text(),re.M)
assert set(pr)=={s.split("'")[1] for s in axioms} and len(set(pr))==277
mods=['ChanExplore/OldDoctrine','ChanTest/Table2474InputsProof','ChanTest/Table2474Lesson79','ChanTest/Table2474Lesson81Fig1','ChanTest/Table2474Lesson81Fig2','ChanTest/Table2474Core','ChanTest/OldDoctrineClauseChecks','ChanTest/Div2474Witnesses']
pub=set()
for m in mods:
    body=(P/(m+'.lean')).read_text(); ns=re.search(r'^namespace (\S+)',body,re.M)[1]; pub.update(ns+'.'+t for t in re.findall(r'^theorem (\w+)',body,re.M))
assert pub==set(pr)
print('八个含送审定理的模块：公开 theorem 集合与 277 条日志逐名相同。')
fileset={p.relative_to(P) for p in alllean}
for p in fileset:
    assert (P/p).read_bytes()==(T/'NEW4'/p).read_bytes()
assert fileset=={x.relative_to(T/'NEW4') for x in (T/'NEW4').rglob('*.lean') if '.lake' not in x.parts}
print('副本 .lean 清单与内容同受审目录。')
report=(T/'REPORT.md').read_text()
table=[s for s in report.splitlines() if re.match(r'^\| (79-|81-|078:52 \||067:28-)',s)]
assert len(table)==26
defs=(P/'ChanTest/Table2474Input.lean').read_text()
vs={n:ast.literal_eval(v) for n,v in re.findall(r'def v(\w+)\s*: List Int := (\[[^\]]+\])',defs)}
metadata=dict(re.findall(r'\("([^"]+)",\s*\.\w+,\s*v(\w+),',defs))
def norm(s): return re.sub(r'\s+','',s).replace('some.noGap','N').replace('some.secondFractal','F').replace('none','O')
D={}
for name in ('Table2474Lesson79','Table2474Lesson81Fig1','Table2474Lesson81Fig2','Table2474Core'):
    for i,s in enumerate((P/'ChanTest'/(name+'.lean')).read_text().splitlines(),1):
        if 'theorem cell_' not in s: continue
        m=re.fullmatch(r'theorem cell_(\w+)_c(\d+b?)\s*:\s*runC(\d+b?)\s+q(\w+) 0 = (\[.*?\]) := by decide \+kernel',s)
        assert m and m[1]==m[4] and m[2]==m[3] and (m[1],m[2]) not in D
        D[m[1],m[2]]=norm(m[5]),name,i
assert len(D)==234
voc={'2段(3,10)':'[(0,3,N),(3,10,O)]','3段(3,8)':'[(0,3,N),(3,8,N),(8,11,O)]','3段F':'[(0,3,F),(3,6,N),(6,9,O)]','3段N':'[(0,3,N),(3,6,N),(6,9,O)]','2段(3,6)':'[(0,3,N),(3,6,O)]'}
scores=Counter(); no=Counter(); fp=(A/'logs/cells.txt').open('w')
for s in table:
    row=[p.strip() for p in s.strip('|').split('|')]; label=row[0]; key=metadata[label]
    assert ast.literal_eval(row[2].strip('`'))==vs[key]
    target=re.search(r'`(0→[^\x60]+)`',row[1])[1]
    ts='['+','.join('('+a+','+b+','+k+')' for a,b,k in re.findall(r'(\d+)→(\d+)([NFO])',target))+']'
    voc['1段']=f'[(0,{len(vs[key])-1},O)]'
    for c,v in zip(['1','2','3','4','5','6','7','8','8b'],row[3:],strict=True):
        m=re.fullmatch(r'(.+?)（(是|否)\**）',v)
        pred,source,num=D[key,c]
        assert pred==voc[m[1]] and (pred==ts)==(m[2]=='是')
        scores[c]+=pred==ts; no[c]+=pred!=ts
        print(label,c,source+':'+str(num),pred,'作者期望',ts,m[2],file=fp)
fp.close()
print('表内核对 234 格，精确分',dict(scores),'否',dict(no),'合计',sum(no.values()))
