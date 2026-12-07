from collections import Counter
from pathlib import Path
import hashlib, json, re, subprocess

BASE = '4f151271be6c716cac7cea797d02f02b5a54b4cd'
HEAD = 'dacdab9ead1f96e4abd55bf39a8cc9207fd17d37'
PREV = Path('../fm-pre-2296-seal-review')
P = 'formal_math/statement-lock.json'
ROOTS = ('formal_math/Chan/Defs', 'formal_math/Chan/Hypotheses', 'formal_math/Chan/Audit/Literal')
def git(*args):
    return subprocess.check_output(['git','-C','checkout',*args])
def blob(c,p):
    return git('show',f'{c}:{p}')
def lock_pairs(p):
    result = dict(p)
    assert len(result) == len(p), '重键'
    return result

b, h = [blob(c,P) for c in (BASE,HEAD)]
a,z = [json.loads(t,object_pairs_hook=lock_pairs) for t in (b,h)]
added,removed,changed = z.keys()-a.keys(),a.keys()-z.keys(),{k for k in a.keys() & z.keys() if a[k]!=z[k]}
print('甲：旧条数',len(a),'新条数',len(z),'新增',len(added),'删除',len(removed),'同键变值',len(changed),'原始字节相等',b==h)
print('冻结锁 SHA-256', hashlib.sha256(h).hexdigest())
print('冻结锁 Git 对象',git('rev-parse',HEAD+':'+P).decode().strip())
delta = json.loads((PREV/'logs/差集.json').read_text())
ratings = json.loads((PREV/'logs/逐键判定.json').read_text())
assert len({r['key'] for r in delta}) == len(delta)
assert all(z.get(r['key'])==r['new'] and ((r['new'] is None)==(r['key'] not in z)) for r in delta)
assert {r['key'] for r in ratings} == {r['key'] for r in delta if r['new'] is not None}
note = [r for r in ratings if r['result']=='带备注可以']
old_block = [r['key'] for r in ratings if r['result'] not in ('适合','带备注可以')]
print('旧差集',len(delta),'冻结头仍现存',len(ratings),'旧裁定',dict(Counter(r['result'] for r in ratings)))
print('旧阻塞键',old_block)
print('带备注声明锁值与旧表相同',sum(a[r['key']]==z[r['key']]==r['new'] for r in note),'/',len(note))
assert not (added or removed or changed)
assert len(a)==len(z)==3564 and hashlib.sha256(h).hexdigest()=='20b6a9b35e37a6682d9355c8f33116b5f5c092883f99bd533ebb784541ecff9b'
assert len(note)==16 and all(a[r['key']]==z[r['key']]==r['new'] for r in note)

def stripped(raw):
    # 只删除注释跨度；保留包括空行在内的一切其他字节。行注释不吃换行。
    i=0; out=bytearray()
    while i<len(raw):
        if raw.startswith(b'/-',i):
            d=1;i+=2
            while d and i<len(raw):
                if raw.startswith(b'/-',i): d+=1;i+=2
                elif raw.startswith(b'-/',i): d-=1;i+=2
                else: i+=1
            assert not d, '块注释未闭合'
        elif raw.startswith(b'--',i):
            j=raw.find(b'\n',i);i=len(raw) if j<0 else j
        elif raw[i]==34 or raw.startswith('«'.encode(),i):
            start=i
            if raw[i]==34:
                i+=1
                while i<len(raw) and raw[i]!=34:
                    i+=2 if raw[i]==92 else 1
                assert i<len(raw);i+=1
            else:
                i=raw.index('»'.encode(),i)+len('»'.encode())
            out+=raw[start:i]
        else:
            out.append(raw[i]);i+=1
    return bytes(out)
def names(c):
    return {p.decode() for p in git('ls-tree','-r','--name-only','-z',c,'--',*ROOTS).split(b'\0') if p}
na,nh=names(BASE),names(HEAD); assert na==nh
counts=Counter(); mismatch=[]; rawdiff=[]
for p in sorted(na):
    v,w=blob(BASE,p),blob(HEAD,p); assert p.endswith('.lean')
    s,t=stripped(v),stripped(w)
    print(f'{p}　原字节 {len(v)}/{len(w)}　剥后 {len(s)}/{len(t)}　相同 {s==t}')
    which=next(k for k in ROOTS if p.startswith(k+'/'))
    counts[which]+=1
    if v!=w: rawdiff.append(p)
    if s!=t: mismatch.append(p)
print('乙：逐文件',dict(counts),'集合',len(na),len(nh),'原始差异',rawdiff,'剥后差异',mismatch)
assert not mismatch
source=blob(HEAD,'docs/chanlun/text/blog/078-第78课.md').decode().splitlines()
decl=blob(HEAD,'formal_math/Chan/Defs/Base/Segment.lean').decode().splitlines()
tag='[二级旁证 078:206] '
quote=decl[493].removeprefix(tag).removesuffix(' -/')
assert decl[493]==tag+quote+' -/' and source[205].count('==')==1
question,answer=source[205].split('==')
print('丙：078:64',source[63],'; 078:198',source[197],'; 078:202',source[201].split('2007')[0])
print('078:206 问句：',question,'答句：',answer,sep='')
print('Segment.lean:494',decl[493])
print('引文等于答句',quote.encode()==answer.encode(),'字符',len(quote),'UTF-8 字节',len(quote.encode()),'含问句',question in quote)
assert quote==answer and question not in quote and '==' not in quote
assert '↑正文' in source[63] and '缠中说禅' in source[197] and '天眼' in source[201] and '注：' not in quote
