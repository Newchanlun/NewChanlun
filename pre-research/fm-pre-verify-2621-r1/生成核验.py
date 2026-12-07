from pathlib import Path
import re,subprocess
import collections
D=Path(__file__).resolve().parent
repo=Path.home()/'OrbStack/ubuntu/var/tmp/verify-2621-r1'
head='e602606c9c71f515f38a207bf1e2af0117421e03'
base='a6d35343b5f2b951467e40bd0edb765ee8e93712'
N='Chan.Proofs.RhythmTimelineBasics'
W='ChanTest.RhythmTimelineWitnesses'
pr='formal_math/Chan/Proofs/RhythmTimelineBasics.lean'
wi='formal_math/ChanTest/RhythmTimelineWitnesses.lean'
def git(*s):
    return subprocess.check_output(['git','-C',repo,*s])
p=git('show',head+':'+pr).decode()
ww=git('show',head+':'+wi)
assert ww==(D/'Fm2596TimelineWitnesses.lean').read_bytes()
f=(D/'Fm2596TimelineFrozen.lean').read_text()
def norm(s):
    return ' '.join(s.split())
def headdecl(s):
    return {m[1]:m[2].strip() for m in re.finditer(r'^theorem (\S+)\s+(.+?)\s*:= by',s,re.M|re.S)}
def ddef(s):
    return {m[1]:m[2] for m in re.finditer(r'^def (\S+)\s+(.*?)(?=\n\s*\n|$END)',s,re.M|re.S)}
decs=headdecl(f)
defs=ddef(f)
assert len(decs)==43 and len(defs)==4
assert {k:norm(v) for k,v in decs.items()}=={k:norm(v) for k,v in headdecl(p).items()}
assert {k:norm(v) for k,v in defs.items()}=={k:norm(v) for k,v in ddef(p).items()}
docs=[]
for m in re.finditer(r'^/-(?:!|-).*?-/',p,re.S|re.M):
    st=m.end()
    suffix=p[st:].lstrip()
    if suffix.startswith(('def ','theorem ')):
        z=re.match(r'(?:def|theorem) (\S+).*? :=',suffix,re.S)
        if not z:
            z=re.match(r'def (\S+).*?:=',suffix,re.S)
        docs.append((p[:m.start()].count('\n')+1,m[0],z[0]))
    elif m[0].startswith('/-!'):
        docs.append((p[:m.start()].count('\n')+1,m[0],''))
(D/'逐句对照.txt').write_text('\n\n'.join(f'{i}\n{s}\n{t}' for i,s,t in docs)+'\n\n'+ww.decode())
stubs=f[:f.index('end\n\npublic section')].replace('namespace '+N,'namespace Frozen2621').replace('public import Chan.Defs.Signal.RhythmTimeline\npublic import Chan.Proofs.RhythmBasics','public import '+N+'\npublic import '+W)
s=stubs+'\nend\n\npublic section\n'
for name in defs:
    s+=f'example : @{name}.{{u}} = @{N}.{name}.{{u}} := rfl\n'
for name,sig in decs.items():
    # 摘取最外层的类型分隔符，绑定类型内的括号或花括号不作分隔。
    depth=0
    for i,c in enumerate(sig):
        if c in '({[':depth+=1
        if c in ')}]':depth-=1
        if c==':' and not depth:break
    else:raise ValueError(name)
    s+=f'\nexample : ∀ {{P : Type u}} [LinearOrder P] {sig[:i].strip()},\n  {sig[i+1:].strip()} := @{N}.{name}\n'
s+='\nend\nend Frozen2621\n\n'
witness=[];ns=[]
for line in ww.decode().splitlines():
    if m:=re.fullmatch(r'namespace (\S+)',line):ns.append(m[1])
    if m:=re.fullmatch(r'end (\S+)',line):assert ns.pop()==m[1]
    if m:=re.match(r'theorem (\S+)',line):witness.append('.'.join(ns+[m[1]]))
allnames=[N+'.'+k for k in decs]+witness
assert len(allnames)==53
s+='\n'.join('#print axioms '+n for n in allnames)+'\n'
(D/'类型与公理.lean').write_text(s)
(D/'核验名录.txt').write_text('\n'.join(allnames)+'\n')
for src,ss in [(pr,p),(wi,ww.decode())]:
    print(src,collections.Counter(re.findall(r'^(?:private )?(?:theorem|def|abbrev)\b',ss,re.M)))
    print('命中',[(i,x) for i,x in enumerate(ss.splitlines(),1) if re.search(r'\b(?:sorry|admit|native_decide|axiom|unsafe|extern|implemented_by|partial|set_option)\b|#eval\b',x)])
print('冻结定理名与签名匹配',len(decs),'冻结辅助定义名与文本匹配',len(defs),'见证字节相同')
print('新增声明以外的列首命令',sorted(set(re.findall(r'^([^\s/-]\S*)',p,re.M))-{'theorem','def','private'}))

