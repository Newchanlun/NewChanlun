from facts import D,W,H,O,F,B,R,git
from pathlib import Path
import re
from collections import defaultdict

# 第一轮评论中的精确句子，允许旧句在源码的换行处折行，不碰句外字节。
items = re.findall(r'^\*\*([^\n]+)\*\*\n\n原句：([^\n]+)\n\n替换：([^\n]+)$',
                   (D/'first-comment.md').read_text(),re.M)
assert len(items)==16
units=defaultdict(list)
for hdr,src,dst in items:
    name=(re.match(r'\[([^.]+)\.lean',hdr)[1] if hdr.startswith('[') else 'body')
    units[name].append((src,dst))
def without_comments(data):
    out=bytearray()
    i=0
    while i<len(data):
        if data[i:i+2]==b'/-':
            i+=2
            n=1
            while n:
                assert i<len(data)
                if data[i:i+2]==b'/-': n+=1; i+=2
                elif data[i:i+2]==b'-/': n-=1; i+=2
                else: i+=1
        elif data[i:i+2]==b'--':
            j=data.find(b'\n',i)
            i=len(data) if j<0 else j
        elif data[i] == 34:
            a=i
            i+=1
            while data[i]!=34:
                i+=2 if data[i]==92 else 1
            i+=1
            out.extend(data[a:i])
        else:
            out.append(data[i]); i+=1
    return bytes(out)
paths=[x.split('\t')[1] for x in (R/'paths.txt').read_text().splitlines()]
for p in paths:
    name=Path(p).stem
    a=git('show',O+':'+p)
    b=git('show',F+':'+p)
    assert b == git('show',H+':'+p)
    assert without_comments(a) == without_comments(b)
    exp=a.decode()
    for src,dst in units[name]:
        if src not in exp:
            pat=r'\n?'.join(re.escape(c) for c in src)
            ms=list(re.finditer(pat,exp))
            assert len(ms)==1,(name,src)
            src=ms[0][0]
        assert exp.count(src)==1 and b.decode().count(dst)==1
        exp=exp.replace(src,dst)
        line=b.decode()[:b.decode().index(dst)].count('\n')+1
        print(f'{name}.lean:{line}　{dst}')
    assert exp.encode()==b,name
    print(f'{name}.lean：去注释后逐字节相同，{len(units[name])} 处替换重建整份文件。')
body=(D/'body.md').read_text().splitlines()
oldbody=(R/'body.md').read_text().splitlines()
for src,dst in units['body']:
    n=oldbody.index('- '+src)
    assert body[n]=='- '+dst
    print(f'正文:{n+1}　{dst}')

