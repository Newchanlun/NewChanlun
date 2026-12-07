from pathlib import Path
import subprocess,re,collections,hashlib,json
D=Path(__file__).resolve().parent
r=Path.home()/'OrbStack/ubuntu/var/tmp/verify-2621-r1'
G=lambda *a:subprocess.check_output(['git','-C',r,*a])
H='e602606c9c71f515f38a207bf1e2af0117421e03'
B='a6d35343b5f2b951467e40bd0edb765ee8e93712'
P='64cfbd838e656b3df01886c9613bad6c35794cb5'
K='dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7'
T='formal_math/Chan/Defs/Signal/RhythmTimeline.lean'
paths=['formal_math/Chan/Proofs/RhythmTimelineBasics.lean','formal_math/ChanTest/RhythmTimelineWitnesses.lean']
assert G('rev-parse','HEAD').decode().strip()==H
print('父提交',G('show','-s','--format=%P',H).decode().strip())
assert G('show','-s','--format=%P',H).split()==[P.encode(),B.encode()]
assert G('show','-s','--format=%P',P).decode().strip()==K
assert G('merge-base',P,B).decode().strip()==K
t=G('merge-tree','--write-tree',P,B)
assert t==G('rev-parse',H+'^{tree}')
print('自动合并树与头树',t.decode().strip())
changes=G('diff','--name-status',B,H).decode().splitlines()
assert changes==['A\t'+p for p in paths]
assert not G('diff',P,H,'--',*paths) and not G('ls-tree',P,'--',T)
assert G('ls-tree',B,'--',T)
assert json.loads((D/'2620.json').read_text())['mergeCommit']['oid']==B
patch=G('diff',B,H)
pid=subprocess.check_output(['git','patch-id','--stable'],input=patch).split()[0].decode()
assert pid=='a8494917bc4d42211fbc05b716d3a73165d90434'
print('稳定 patch-id',pid)
print(G('diff','--numstat',B,H).decode().strip())
assert G('diff','--numstat',B,H).decode().splitlines()==['1121\t0\t'+paths[0],'186\t0\t'+paths[1]]
assert len((D/'body.md').read_bytes())==6829
expect={'body.md':'335990b1ddba74c36071e2943161efd8baf6e6a4b9f2a04c6b5fbc1e19b1fe0a','Fm2596TimelineFrozen.lean':'08b96f97d22933daa3cf2f06301ac48c606c6b0cc015b9f71547e7f8ad803929','Fm2596TimelineWitnesses.lean':'f1b2d0b36f69fb6181a0be2c4510299a763d99e4d1f828a45460534ed6ec5b4c'}
for f,h in expect.items():assert hashlib.sha256((D/f).read_bytes()).hexdigest()==h
assert hashlib.sha256(G('show',H+':'+paths[1])).hexdigest()==expect['Fm2596TimelineWitnesses.lean']
names=(D/'核验名录.txt').read_text().splitlines()
matches=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$",(D/'类型与公理.log').read_text(),re.M)
assert [n for n,_ in matches]==names and len(names)==53
c=collections.Counter(' '.join(ax.split()) for _,ax in matches)
for a,count in c.items():
    assert set(a.split(', '))<={'propext','Quot.sound','Classical.choice'}
    print('公理',count,a)
tokens=r'rhythmAnchor\?|rhythmTimeline\?|firstPointAt|reorigin\?|RhythmPolicy|FaithfulAt|NoOverlap|constructionActive|originActive'
ss=G('grep','-lE',tokens,B,'--','formal_math/*.lean').decode().splitlines()
assert ss==[B+':'+T]
assert not re.search(r'^(?:public |private )?(?:theorem|lemma)\b',G('show',ss[0]).decode(),re.M)
print('基线唯一命中的 Lean 源文件',T,'无定理')
wdef='extended|outcome|Four\\.path|W17\\.path|W29\\.path|path|unionChoose'
for i,p in enumerate(paths):
    src=G('show',H+':'+p).decode()
    for m in re.finditer(r'^theorem (\S+)\s+(.*?) := by',src,re.M|re.S):
        marker=re.search(tokens+('|' + wdef if i else ''),m[2])
        assert marker,m[1]
        print('签名符号',m[1],marker[0])
print('基线运行器',G('rev-parse',B+':formal_math/verification/runner/run.py').decode().strip())

