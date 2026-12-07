from pathlib import Path
import subprocess as sp, re
from collections import Counter
root=Path(__file__).resolve().parents[1]
def git(*args):
    return sp.check_output(['git','-C',str(root/'checkout'),*args])
b='92813154b5a82427a9604cb2ee24a1e4dbe33925'
o='e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2'
r='67f766b0ade570bd85369203908e75318a83a669'
h='027f207bdb0f78ee78cba0904287a7d8a34bcb46'
def paths(a,b):
    return set(git('diff','--name-only',a,b).decode().splitlines())
pr=paths(b,h)
assert len(pr)==12 and pr==paths(o,r) and not pr&paths('acd29594bf85431ada5fe198b5e261c01bff5556',b)
def strip(raw):
    out=bytearray(); i=0
    while i<len(raw):
        if raw.startswith(b'/-',i):
            i+=2; depth=1
            while depth:
                assert i<len(raw)
                if raw.startswith(b'/-',i): depth+=1; i+=2
                elif raw.startswith(b'-/',i): depth-=1; i+=2
                else: i+=1
        elif raw.startswith(b'--',i):
            k=raw.find(b'\n',i); i=len(raw) if k<0 else k
        elif raw[i]==34:
            j=i+1
            while raw[j]!=34: j+=2 if raw[j]==92 else 1
            j+=1; out.extend(raw[i:j]); i=j
        else: out.append(raw[i]); i+=1
    return bytes(out)
out=root/'logs'; src=root/'源码'; src.mkdir(exist_ok=True)
docs=[]
for p in sorted(pr):
    old,rev,head=(git('show',s+':'+p) for s in (o,r,h))
    assert rev==head and strip(old)==strip(head),p
    print(p,len(head.splitlines()),len(strip(head)), '去注释字节相等，返修至合并原字节相等')
    name=Path(p).name
    (src/name).write_bytes(head)
    s=head.decode()
    for m in re.finditer(r'/-[!-].*?-/',s,re.S):
        n=s.count('\n',0,m.start())+1
        rest=s[m.end():].strip()
        sig=rest.split(':=',1)[0] if rest.startswith(('theorem ','private theorem ')) else ''
        docs.append(f'{name}:{n} {m[0]}\n{sig}\n')
(out/'文档及陈述.txt').write_text('\n'.join(docs))
q=(root/'PR.md').read_text().splitlines()
for n,l in enumerate(q,1):
    if n in range(53,193):
        m=re.search(r'`(Chan(?:Test)?/[^:]+):(\d+)` \| `([^\x60]+)`',l)
        if m:
            p,k,s=m.groups(); line=(root/'checkout/formal_math'/p).read_text().splitlines()[int(k)-1]
            assert s.rsplit('.',1)[-1] in line,(n,m.groups(),line)
for p in sorted(paths('acd29594bf85431ada5fe198b5e261c01bff5556',b)):
    if p.endswith('.lean'):
        code_lines=lambda rev: [l for l in strip(git('show',rev+':'+p)).splitlines() if l.strip()]
        assert code_lines('acd29594bf85431ada5fe198b5e261c01bff5556')==code_lines(b)
        print('主干对声明与证明无改动',p)
assert not git('diff',b,h,'--','formal_math/statement-lock.json')
print('声明锁文件无差分')
