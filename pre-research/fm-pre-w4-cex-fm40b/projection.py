"""47 至 49 原签名速度投影补查：不假定原式没写的固定组合型。"""
from fractions import Fraction as Q
from itertools import pairwise, product

E=(-Q(1),Q(0),Q('1/2'))
A=(-Q(1),Q(0),Q('1/2'),Q(1))
S=[r for n in range(1,4) for r in product(E,repeat=n)]
def pos(v,r): return sum(max(y-x,0) for x,y in pairwise((v,*r)))
n47=n48=n49=0
for r1,r2,a,b in product(S,S,A,A):
    s=a*r1[0]+b*r2[0]
    t=a*r1[-1]+b*r2[-1]
    for r in S:
        if r[-1]!=t: continue
        for v1,v2 in product(E,repeat=2):
            v=a*v1+b*v2
            assert r[-1]-v==a*(r1[-1]-v1)+b*(r2[-1]-v2)
            n47+=1
        if r[0]==s:
            assert r[-1]-r[0]==a*(r1[-1]-r1[0])+b*(r2[-1]-r2[0])
            n48+=1
for r,v,a in product(S,E,A[1:]):
    scaled=tuple(a*x for x in r)
    assert pos(a*v,scaled)==a*pos(v,r)
    n49+=1
print('原 47、48、49 速度投影（含段数不等、任填首尾和非负分数系数）',n47,n48,n49)
