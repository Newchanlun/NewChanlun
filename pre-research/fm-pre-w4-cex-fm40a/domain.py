from itertools import product, combinations
from fractions import Fraction as Q
from random import Random
from ledger import *
from functools import lru_cache
rng=Random(262440)
T=range(8)
N=range(1,6)
W=list(product(T,repeat=2))
F=('F',0); A=('A',11); P=('P',-13); seeds=(F,A,P)
paths=[]
for table in list(product((-1,1),repeat=6))+[tuple(rng.randint(-21,21) for _ in range(rng.randint(6,9))) for j in range(16)]:
    for tail in (0,table[-1]):paths.append(tuple((table+(tail,)*10)[:9]))
def init(a,seed,x):
    k,z=seed
    return x if k=='F' else z if k=='A' else (1-a)*z+a*x
def ema(a,seed,x):
    e=[init(a,seed,x[0])]
    for y in x[1:]:e.append((1-a)*e[-1]+a*y)
    return e
def alpha(n):return Q(2,n+1)
def lag(n):return Q(n-1,2)
alphas=[alpha(n) for n in N]+[Q(3,7),Q(5,8)]
scalars=(-2,0,3)

