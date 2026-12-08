from fractions import Fraction as Q
from itertools import pairwise
def diag(coords,lb,rb,lc,rc):
    prices=[]
    for (t,a),(s,b) in pairwise(coords):
        prices.extend(Q(a)+Q(b-a,s-t)*i for i in range(s-t))
    prices.append(Q(coords[-1][1]))
    f=s=prices[0];sig=0;h=[0]
    for z in prices[1:]:
        f+=(z-f)*Q(2,13);s+=(z-s)*Q(2,27);sig+=(f-s-sig)*Q(2,10);h.append(2*(f-s-sig))
    red=lambda l,r:sum(max(v,0) for v in h[l:r+1])
    print('闭窗红柱和',float(red(lb,rb)),float(red(lc,rc)),red(lb,rb)>red(lc,rc))
    return red(lb,rb)>red(lc,rc)
if __name__=='__main__':
    diag([(0,Q(1,2)),(1,0),(2,3),(3,2),(7,6),(9,5),(11,6),(12,Q(11,2)),(14,Q(71,10))],1,7,9,14)
    diag([(0,Q(1,2)),(1,0),(7,30),(8,29),(10,30),(11,Q(59,2)),(13,Q(307,10))],1,7,8,13)
