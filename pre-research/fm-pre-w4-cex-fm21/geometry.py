from itertools import product,combinations
from collections import Counter
from functools import lru_cache
from dataclasses import dataclass

@dataclass(frozen=True)
class Seg:
    d:int; lo:int; hi:int; s:int; e:int; a:int; b:int
def join(xs):
    return Seg(xs[0].d,min(x.lo for x in xs),max(x.hi for x in xs),
               min(x.s for x in xs),max(x.e for x in xs),xs[0].a,xs[-1].b)
@lru_cache(None)
def rows(marks):
    return tuple((0,)+c for k in range(1,len(marks)) for c in combinations(marks[1:],k))
def blocks(row):
    return tuple(zip(row,row[1:]))
fields=[(0,0,4,4,0,0),(0,2,1,5,2,0),(2,2,0,1,2,2)]
ct=Counter()
def visit(base,raw,st,history,valid):
    d=len(history); ct['塔',d]+=1
    for i,(l,h) in enumerate(blocks(raw)):
        assert st[i]==join(base[l:h]); ct['全字段',d]+=1
    if d:
        parity=all((h-l)%2 for l,h in blocks(raw)[:-1])
        assert parity==all(a.d!=b.d for a,b in zip(st,st[1:]))
        ct['奇偶',d,parity]+=1
        for i,(_,h) in enumerate(blocks(raw)[:-1]):
            assert base[h-1].d!=st[i+1].d; ct['衔接',d]+=1
    if valid:
        ct['三段合法',d]+=1
        if d:
            assert all(l+3<=h for l,h in blocks(history[0]))
            for low,up in zip(history,history[1:]):
                for l,h in blocks(up):
                    assert sum(l<=a and b<=h for a,b in blocks(low))>=3
            assert 3**d*len(st)<=len(base)
    if d==2:
        low,upper=history
        for l,h in blocks(upper):
            assert sum(l<=a and b==h for a,b in blocks(low))==1
            ct['右子块']+=1
    if d==2:return
    for row in rows(raw):
        pieces=tuple(st[raw.index(l):raw.index(h)] for l,h in blocks(row))
        visit(base,row,tuple(map(join,pieces)),history+(row,),valid and all(len(s)>=3 for s in pieces))
def test(vs):
    visit(vs,tuple(range(len(vs)+1)),vs,(),True)
test(())
for n in range(1,6):
    for word in product(range(3),repeat=n):
        for flip in range(2):
            test(tuple(Seg((i+flip)%2,*fields[a]) for i,a in enumerate(word)))
for n in (8,9,10):
    test(tuple(Seg(i%2,*fields[i%3]) for i in range(n)))
for k,v in ct.items(): print(k,v)
