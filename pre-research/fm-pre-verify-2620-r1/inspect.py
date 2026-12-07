import hashlib, json, re, subprocess
from pathlib import Path
b='dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7'
h='4e848488cffcc345963be9565e85a2dec3378778'
def git(*xs): return subprocess.check_output(['git','-C','/var/tmp/verify-2620-r1',*xs])
def blob(rev,path): return git('show',rev+':'+path)
def sha(v): return hashlib.sha256(v).hexdigest()
rh='formal_math/Chan/Defs/Signal/RhythmTimeline.lean'
sl='formal_math/statement-lock.json'
ds='.github/devskim-reviewed-1488.json'
hi='formal_math/HISTORY.md'
ya='formal_math/formalization.yaml'
assert git('rev-parse',h+'^').decode().strip()==b
stat=git('diff','--name-status',b,h).decode()
assert {tuple(row.split('\t')) for row in stat.splitlines()}=={('A',rh),('M',sl),('M',hi),('M',ya),('M',ds)}
print(stat,git('diff','--numstat',b,h).decode(),sep='')
rhblob=blob(h,rh)
assert rhblob==blob('39632e5bae5ee962d951d7dff5b8f42ff52f5b77','pack/w3-stmts/RhythmTimelineFrozen.lean')
assert sha(rhblob)=='90782c8fba040786d199a1fd5535a2885d735deadd301d1a008d7acedbbd2cf9'
print('定义',len(rhblob),rhblob.count(b'\n'),sha(rhblob))
locks=[blob(v,sl) for v in (b,h)]
old,new=map(json.loads,locks)
for raw,obj in zip(locks,[old,new]):
    assert raw==(json.dumps(obj,indent=2,ensure_ascii=False,sort_keys=True)+'\n').encode()
assert all(new.get(k)==v for k,v in old.items())
roots=['Chan.Defs.Signal.'+x for x in ('RhythmPolicy','Decomposition.reorigin?','firstPointAt','rhythmAnchor?','rhythmTimeline?')]
extra=set(new)-set(old)
assert all(any(x==root or x.startswith(root+'.') for root in roots) for x in extra)
assert (len(old),len(new),len(extra))==(3628,3664,36)
print('声明锁 基线 头 新增 删除 改值',len(old),len(new),len(extra),0,0)
for k in sorted(extra): print(k)
raw=[blob(v,ds) for v in (b,h)]
a,c=map(json.loads,raw)
for s,o in zip(raw,[a,c]):
    assert s.count(b'\n')==1 and s==(json.dumps(o,separators=(',',':'),ensure_ascii=False)+'\n').encode()
assert a.keys()==c.keys()
af,cf=a.pop('files'),c.pop('files')
assert a==c and len(af)==len(cf)==50
ids=[i for i in range(len(af)) if af[i]!=cf[i]]
assert len(ids)==1
for s,d in zip(locks,[af[ids[0]],cf[ids[0]]]):
    assert d['path']==sl and bytes(d['sha256_bytes']).hex()==sha(s) and len(d['results'])==len(json.loads(s))
    print('扫描清单',ids[0],d['path'],len(d['results']),sha(s))
hist0,hist1=(blob(t,hi).decode() for t in (b,h))
b27=re.search(r'整段走势上的阶段读取落为.*?。',hist1)[0]
b7=re.search(r'依 #2596 与 PR #2617，[^\n]+',hist1)[0]
def remove_once(s,t):
    assert s.count(t)==1
    return s.replace(t,'')
assert b7.endswith('）。')
assert remove_once(remove_once(hist1,b27),b7).replace('#2557、#2596 修订','#2557 修订')==hist0
y0,y1=(blob(t,ya).decode() for t in (b,h))
assert remove_once(remove_once(remove_once(y1,b7),b27),'    - "Chan.Defs.Signal.RhythmTimeline"\n')==y0
for code,para in [('B-7',b7),('B-27',b27)]:
    for hist,y in [(hist0,y0),(hist1,y1)]:
        hline=next(k for k in hist.splitlines() if k.startswith(f'- **{code}**'))
        yl=y.split(f'- id: "{code}"\n',1)[1].split('\n- id: ',1)[0]
        revision=json.loads(re.search(r'^  history_revision: (.*)$',yl,re.M)[1])
        assert revision==hline.split('）：',1)[1].replace('`','')
    names=set(re.findall(r'Chan(?:Test)?(?:\.[A-Za-z_][A-Za-z0-9_?]*)+',para))
    checks=set(re.findall(r'#check @(\S+)',Path(__file__).with_name('Check.lean').read_text()))
    assert names<=checks and len(names)=={'B-7':18,'B-27':7}[code]
    print(code,'引用声明数',len(names),'新旧台账对应')
    if code=='B-27':
        assert '    - "Chan.Defs.Signal.Rhythm"\n    - "Chan.Defs.Signal.RhythmTimeline"' in yl
rname=b+'：'+'formal_math/verification/runner/run.py'
print('受信执行器',git('rev-parse',b+':formal_math/verification/runner/run.py').decode().strip())
