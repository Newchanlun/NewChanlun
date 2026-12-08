from pathlib import Path
import sys,re,collections
out=Path(sys.argv[1])
def clean(s):
    lam=re.compile(r'/-|-/|--|"|\n')
    pos=0
    buf=''
    level=0
    while pos<len(s):
        m=lam.search(s,pos)
        if not m:
            if not level: buf+=s[pos:]
            break
        if not level: buf+=s[pos:m.start()]
        pos=m.end()
        t=m.group()
        if t=='/-': level+=1;buf+=' '
        elif t=='-/' and level: level-=1
        elif t=='\n': buf+='\n'
        elif level: pass
        elif t=='--':
            i=s.find('\n',pos)
            pos=len(s) if i<0 else i
        elif t=='"':
            end=re.compile(r'(?:[^"\\]|\\.)*"').match(s,pos)
            assert end
            pos=end.end()
            buf+='STRING'
        else:buf+=t
    assert level==0
    return buf
def paths(group):
    return list(map(Path,(out/(group+'.txt')).read_text().splitlines()))
if __name__=='__main__':
    for group in ['pr','up']:
        counts=collections.Counter()
        for p in paths(group):
            for line in clean(p.read_text()).splitlines():
                if line and not line[0].isspace():
                    counts[line.split()[0]]+=1
        print(group,counts)
