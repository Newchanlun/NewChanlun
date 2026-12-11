"""Independent arithmetic and identity checks on exported, not reconstructed, books."""
import csv, sys
from fractions import Fraction as F
from pathlib import Path
d=Path(sys.argv[1])
def tape(world):
    with (d/(world+'.tsv')).open() as f: rs=list(csv.DictReader(f,delimiter='\t'))
    assert [int(r['tick']) for r in rs]==list(range(111))
    vals={zh:[F(r[k]) for r in rs] for k,zh in zip('ABCD','甲乙丙丁')}
    for p,l,r in [('左','甲','乙'),('右','丙','丁'),('根','左','右')]:
        vals[p]=[(a+b)/2 for a,b in zip(vals[l],vals[r])]
    return vals
markets={w:tape(w) for w in ('mixed','swap','uniform','edge')}
assert all(markets['mixed'][node]==markets['swap'][node] for node in ('根','左','右'))
assert markets['mixed']['根']==markets['uniform']['根']
assert all(markets['mixed'][a]!=markets['swap'][a] for a in '甲乙丙丁')
seen={w:{} for w in markets}; first={}
with (d/'ledgers.tsv').open() as f:
    header=f.readline()
    for line in f:
        cs=line.rstrip('\n').split('\t')
        if cs[0]=='路径':
            _,w,idx,n=cs;first[w]=(idx,n);continue
        w,n,x,y,dd,pens,segs,segments,book,br,end,ebr=cs
        xs=markets[w][n]
        assert (F(x),F(y),F(dd))==(xs[81],xs[89],xs[89]-xs[81])
        assert len(xs)==111 and all(s>0 for s in xs) and pens=='27'
        many=xs[89]<xs[81]
        assert segs==('7' if many else '5')
        assert br==ebr==('向上扩展' if many else '无两枢分支')
        assert book.startswith('[0,3)@1:61;Z=[1, 25]') and end.startswith('[0,3)@1:61;Z=[1, 25]')
        assert (len(book.split('|')),len(end.split('|')))==((2,2) if many else (1,1))
        if many: assert '[3,7)@61:109;Z=[61, 85]' in book and '[3,6)@61:97;Z=[61, 85]' in end
        seen[w][n]=br
assert all(len(ns)==7 for ns in seen.values())
for w,reachable in [('mixed','丙'),('swap','丁'),('uniform','甲乙丙丁'),('edge','乙丁')]:
    b=seen[w]['根']
    got=''.join(a for a,p in zip('甲乙丙丁','左左右右') if seen[w][a]==b==seen[w][p])
    assert got==reachable and first[w][1]==reachable[0]
    print(w,'可达同原生分支叶：'+got,'首条：'+str(first[w]),sep='\t')
# One time-aligned positive leaf leaves the certified family. Keep the other 110 ticks.
rows=(d/'mixed.tsv').read_text().splitlines()
r=rows[90].split('\t'); assert r[:2]==['89','531']; r[1]='530'
rows[90]='\t'.join(r)
(d/'rejected.tsv').write_text('\n'.join(rows)+'\n')

# Swap only the complete B and D tapes in M: the root AND nominated A stay fixed.
rows=(d/'mixed.tsv').read_text().splitlines()
new=[rows[0]]
for row in rows[1:]:
    i,a,b,c,dval=row.split('\t')
    new.append('\t'.join([i,a,dval,c,b]))
(d/'named-swap.tsv').write_text('\n'.join(new)+'\n')
