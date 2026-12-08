"""固定两组结构折点，仅改变窗间平台格数。用精确有理数核对红柱和的方向。"""
from fractions import Fraction as Q
from contrast import diag
for case in ('B','C'):
    good=[]
    for k in range(5):
        prefix=[(0,Q(1,2)),(1,0)]
        if case=='B':
            prefix += [(2,3),(3,2),(7,6)]
            rest=[(9,5),(11,6),(12,Q(11,2)),(14,Q(71,10))]
        else:
            prefix += [(7,30)]
            rest=[(8,29),(10,30),(11,Q(59,2)),(13,Q(307,10))]
        coords=prefix+([(7+k,prefix[-1][1])] if k else [])+[(i+k,p) for i,p in rest]
        print(case,'间隔',k,end='：')
        good.append(diag(coords,1,7,rest[0][0]+k,rest[-1][0]+k))
    assert not good[0] and good[4]
