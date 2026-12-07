from pathlib import Path
from collections import Counter
import subprocess as s, json, hashlib, re, difflib
from copy import deepcopy
T=Path(__file__).resolve().parent
W='/Volumes/AgentStorage/fm/work/verify-2607-r3'
b,h,o,q='a12c0e897f0361073503f9b34d051be8c5631173','42fba2571d54e66ead584f25156190d3bea9fcdc','755fbafe43e82031caa164f4163eb4f317a0e4e2','dacdab9ead1f96e4abd55bf39a8cc9207fd17d37'
review='.github/devskim-reviewed-1488.json'
lock='formal_math/statement-lock.json'
tier='formal_math/sources/admit-tier2/check_tier2.py'
rhythm='formal_math/Chan/Defs/Signal/Rhythm.lean'
ledger=['formal_math/HISTORY.md','formal_math/formalization.yaml']
def git(*a): return s.check_output(['git','-C',W,*a])
def read(c,p): return git('show',c+':'+p)
def dump(x): return (json.dumps(x,ensure_ascii=False,separators=(',',':'))+'\n').encode()
def lines(x): return x.decode().splitlines()
parents=git('rev-list','--parents','-n','1',h).decode().strip()
print('父提交:',parents)
assert parents.split()==[h,o,b]
p=s.run(['git','-C',W,'merge-tree','--write-tree',o,b],stdout=s.PIPE)
mt=lines(p.stdout)
print('自动合并退出码:',p.returncode,'树:',mt[0])
print('\n'.join(mt[1:]))
assert p.returncode==1
assert {x.split('\t',1)[1] for x in mt[1:] if '\t' in x}=={review}
def tree(c):
    return {path:mode_type_blob for mode_type_blob,path in (v.split(b'\t',1) for v in git('ls-tree','-rz',c).split(b'\0') if v)}
u,v=map(tree,(mt[0],h))
d=[k.decode() for k in sorted(u.keys()|v.keys()) if u.get(k)!=v.get(k)]
print('自动树、实树叶路径数:',len(u),len(v),'差异:',d)
assert d==[review]
base,head,prev=[json.loads(read(c,review)) for c in (b,h,o)]
fr=lambda x:[i['path'] for i in x['files']]
loc=lambda x,f:next(i for i in x['files'] if i['path']==f)
changes=[f for f in fr(base) if loc(base,f)!=loc(head,f)]
other=lambda x:[(k,v) for k,v in x.items() if k!='files']
assert fr(base)==fr(head) and len(fr(base))==len(set(fr(base)))
assert other(base)==other(head) and changes==[lock] and loc(head,lock)==loc(prev,lock)
assert tier in fr(base) and tier not in fr(prev) and loc(base,tier)==loc(head,tier)
old_base=json.loads(read(q,review))
assert tier not in fr(old_base)
assert all(dump(x)==read(c,review) and dump(x).count(b'\n')==1 for x,c in ((head,h),(base,b)))
rebuilt=deepcopy(base);rebuilt['files'][fr(base).index(lock)]=loc(prev,lock)
assert dump(rebuilt)==read(h,review)
print('清单路径、顺序相同:',len(fr(base)),'顶层其他字段相同; 唯一变项:',changes)
print('第二轮项替入主干后按原格式编码与 head 逐字节相同; base、head 均紧凑单行加一个换行; 主干新增脚本项原样保留')
hb=read(h,lock)
locksha=hashlib.sha256(hb).hexdigest(); registered=bytes(loc(head,lock)['sha256_bytes']).hex()
n=len(loc(head,lock)['results'])
print('锁摘要(实算/登记):',locksha,registered,'登记结果:',n)
assert locksha==registered and n==3628
print('主干差分:')
print(git('diff','--name-status',q,b).decode(),end='')
up=lines(git('diff','--name-only',q,b))
denied=['formal_math/verification/','formal_math/Chan/','formal_math/lakefile.toml','formal_math/lake-manifest.json','formal_math/lean-toolchain','formal_math/ChanTest/Probe.lean','scripts/fm_env.sh',lock,*ledger]
hit=[x for x in up if any(x.startswith(a) if a.endswith('/') else x==a for a in denied) or re.fullmatch(r'\.github/workflows/formal-math.*\.yml',x)]
print('指定受信路径、Chan 下 Lean、锁、台账命中:',hit)
assert not hit
print('PR 差分:')
print(git('diff','--numstat',b,h).decode(),end='')
print(git('diff','--name-status',b,h).decode(),end='')
assert set(lines(git('diff','--name-only',b,h)))==set([review,lock,rhythm,*ledger])
patch=s.check_output(['git','patch-id','--stable'],input=git('diff',b,h)).decode().split()[0]
print('patch-id:',patch)
assert patch=='bc53f3bb41605149674d9f6c954654bf0177e38d'
print('第二轮与本轮相同的 blob:')
for f in [rhythm,lock,*ledger]:
    oid=git('rev-parse',h+':'+f)
    assert oid==git('rev-parse',o+':'+f)
    print(oid.decode().strip(),f)
snap=json.loads((T.parent/'fm-pre-verify-2607-r2'/'before-post.json').read_text())['body']
new=json.loads((T/'pr.json').read_text())['body']
diff=list(difflib.unified_diff(snap.splitlines(keepends=True),new.splitlines(keepends=True),fromfile='第二轮正文',tofile='本轮正文',n=0))
(T/'body-diff.txt').write_text(''.join(diff))
print('正文差分区段:',*[x.strip() for x in diff if x.startswith('@@')])
print('基线提交:',git('show','-s','--format=%h %s',b).decode().strip())
