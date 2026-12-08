from pathlib import Path
import re, subprocess as sp, hashlib, json
D=Path(__file__).resolve().parent
G=Path.home()/'OrbStack/ubuntu/var/tmp/verify-2621-r1'
M=D.parent/'pre-research-mirror-git'
S='9f05a5ee753526a806f4c9e9bd802e8736697a03'
H='1bcce746b8c4c419299472561f1a925aa3f0fb88'; P='e602606c9c71f515f38a207bf1e2af0117421e03'
B='a6d35343b5f2b951467e40bd0edb765ee8e93712'; A='64cfbd838e656b3df01886c9613bad6c35794cb5'
paths=['formal_math/Chan/Proofs/RhythmTimelineBasics.lean','formal_math/ChanTest/RhythmTimelineWitnesses.lean']
def git(*a,repo=G):return sp.check_output(['git','-C',repo,*a])
def show(c,p):return git('show',c+':'+p)
def prior(f):return git('show',S+':pre-research/fm-pre-verify-2621-r1/'+f,repo=M)
def sha(x):return hashlib.sha256(x).hexdigest()
def comments(x):
    spans=[];i=0
    while i<len(x):
        if x[i:i+1]==b'"':
            i+=1
            while x[i:i+1]!=b'"':
                assert i<len(x)
                i+=2 if x[i:i+1]==b'\\' else 1
            i+=1
        elif x[i:i+2]==b'--':
            j=x.find(b'\n',i);j=len(x) if j<0 else j
            spans.append((i,j));i=j
        elif x[i:i+2]==b'/-':
            s=i;depth=1;i+=2
            while depth:
                assert i<len(x)
                if x[i:i+2]==b'/-':depth+=1;i+=2
                elif x[i:i+2]==b'-/':depth-=1;i+=2
                else:i+=1
            spans.append((s,i))
        else:i+=1
    return spans
def code(x):
    parts=[];pos=0
    for a,b in comments(x):
        parts.append(x[pos:a]);pos=b
    return b''.join(parts+[x[pos:]])
def decls(x):
    out={}
    for a,b in comments(x):
        if x[a:a+3]!=b'/--':continue
        m=re.match(rb'\s*(theorem|def)\s+(\S+)',x[b:])
        if not m:continue
        body=x[b:].lstrip()
        if m[1]==b'theorem':
            v=body[:body.index(b':= by')]
        else:
            v=body[:body.index(b'\n\n')]
        key=(m[1],m[2])
        assert key not in out
        out[key]=(x[a:b],v)
    return out
expected=[(6829,'335990b1ddba74c36071e2943161efd8baf6e6a4b9f2a04c6b5fbc1e19b1fe0a'),(9840,'68279809ebff1dcb034f9897738a134959c7dc5d36bba1f7ac84e09956dab8d4')]
for x,want in zip([prior('body.md'),(D/'正文.md').read_bytes()],expected):
    assert (len(x),sha(x))==want
    print('正文',*want)
diff=git('diff',B,H)
patch=sp.check_output(['git','patch-id','--stable'],input=diff).split()[0].decode()
assert patch=='4345f9ce33496f14c1168742976a696ede5f3b34'
print('稳定 patch-id',patch)
for c,parents in ((H,P),(P,A+' '+B)):
    got=git('show','-s','--format=%P',c).decode().strip()
    assert got==parents
    print('提交与父提交',c,got)
assert git('rev-parse',P+'^{tree}').strip().decode()=='e9c8ddda138b68d639cc638dffcbfb0691b2f31c'
for c,tag,wanted in [(B,'整项',[f'A\t{p}' for p in paths]),(P,'返修',[f'M\t{p}' for p in paths])]:
    status=git('diff','--name-status',c,H).decode().splitlines()
    assert status==wanted
    nums=git('diff','--numstat',c,H).decode().splitlines()
    assert nums==[f'{u}\t{v}\t{p}' for (u,v),p in zip(([(1121,0),(186,0)] if c==B else [(2,2),(8,8)]),paths)]
    print(tag,'\n'+'\n'.join(status+nums))
def freeze(kind):return 'Fm2596Timeline'+kind
r1=prior('替换清单.md').decode()
pairs=re.findall(r'原句：「([^」]+)」替换：「([^」]+)」',r1)
assert len(pairs)==9
mapping=[[(507,0,'reorigin?_reorigin?'),(1098,1,'rhythmAnchor?_policy_eq_of_noOverlap')],
         [(24,2,'rr'),(80,5,'Four.block'),(117,6,'W17.block'),(124,3,'W17.rule'),(138,6,'W29.block'),(145,4,'W29.rule'),(155,7,'unionChoose'),(169,8,'custom')]]
rows=[]
for n,(p,kind,hu) in enumerate(zip(paths,['Frozen','Witnesses'],['9f3e0b448f9927c2709b7288b3656429e3029c70476472d851791e83c528e57a','1066e7ff8c1166a3f709a7e5da853753c76824128543229203de34ccbe96a17c'])):
    before=show(P,p);after=show(H,p)
    assert show(A,p)==before
    original=prior(freeze(kind)+'.lean')
    corrected=(D/(freeze(kind)+'R1.lean.raw')).read_bytes()
    assert sha(corrected)==hu
    assert code(before)==code(after)
    print(p,'非注释字节逐一相同',len(code(after)),'勘误件 SHA-256',hu)
    lines=before.decode().splitlines(keepends=True)
    fs=original.decode().splitlines(keepends=True)
    for i,ix,name in mapping[n]:
        o,t=pairs[ix]
        assert lines[i-1].count(o)==1
        lines[i-1]=lines[i-1].replace(o,t)
        # 冻结件的定理文件行号不同，按声明名定位；判例位置与入库相同。
        if not n:
            idx=next(k for k,z in enumerate(fs) if z.startswith('theorem '+name+' ' ) or z.rstrip()=='theorem '+name)-1
        else:idx=i-1
        assert fs[idx].count(o)==1
        fs[idx]=fs[idx].replace(o,t)
        rows.append([p,i,name,t])
    assert ''.join(lines).encode()==after and ''.join(fs).encode()==corrected
    if n:assert original==before and corrected==after
    else:
        actual,fr=decls(after),decls(corrected)
        assert actual.keys()==fr.keys()
        assert {k:sum(a==k for a,b in actual) for k in (b'theorem',b'def')}=={b'theorem':43,b'def':4}
        for k,(d,v) in actual.items():
            assert d==fr[k][0],k
            assert b' '.join(v.split())==b' '.join(fr[k][1].split()),k
            if k[0]==b'def':assert v==fr[k][1]
        print('同名公开声明文档串逐字节相同 47；定理签名匹配 43；辅助定义全文匹配 4')
(D/'十处.json').write_text(json.dumps(rows,ensure_ascii=False,indent=2)+'\n')
assert len(rows)==10
print('按首轮清单重建的两个入库文件、两个勘误件全部逐字节相同；无清单以外改动')
runblob=git('rev-parse',B+':formal_math/verification/runner/run.py').decode().strip()
lines=[]
for line in (D/'托管.raw').read_text().splitlines():
    if m:=re.match(r'formal-math-pr\t[^\t]+\t\d{4}-\d\d-\d\dT\S+Z (FM(?:_CI)? .*)$',line):lines.append(m[1])
expected=[f'FM_CI PREFLIGHT_OK mode=pr base={B} head={H}',f'FM MODE baseline trusted={B} base={B} head={H} 受信代码取自基线',f'FM RUNNER blob={runblob} from={B}:formal_math/verification/runner/run.py']
lines=[line for line in lines if not line.startswith('FM_CI PACKAGES_OK ')]
assert lines[:3]==expected and len(lines)==12
for i,name in enumerate('precheck fetch auditor headers shape build env'.split(),1):
    assert lines[i+2].startswith(f'FM STEP {i} {name} GREEN ')
assert lines[3].endswith(' role=proof') and lines[9].endswith('3664 条锁行')
assert lines[-2:]==['FM RESULT GREEN 七步全绿',f'FM_CI GREEN mode=pr base={B} head={H}']
(D/'托管摘录.txt').write_text('\n'.join(lines)+'\n')
print('托管日志 12 行逐项匹配。受信运行器',runblob)
assert (D/'预检.log').read_text().strip()==f'PRECHECK GREEN OK {H} role=proof'
