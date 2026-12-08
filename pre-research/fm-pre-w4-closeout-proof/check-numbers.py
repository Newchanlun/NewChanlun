from fractions import Fraction as F

def ema(period, values):
    q = F(period - 1, period + 1)
    out = [F(values[0])]
    for x in values[1:]:
        out.append(q * out[-1] + (1-q)*x)
    return out

def macd(periods, xs):
    f,s,g = periods
    dif = [a-b for a,b in zip(ema(f,xs),ema(s,xs))]
    dea = ema(g,dif)
    return dif,dea,[2*(a-b) for a,b in zip(dif,dea)]

def pos(xs):
    return sum(max(x,0) for x in xs)

def ds(xs):
    return [b-a for a,b in zip(xs,xs[1:])]

def show(label, actual, expected):
    assert actual == expected, (label,actual,expected)
    print(label, str(actual))

p=(1,3,3)
a=macd(p,[0,2,0,-2])[2][1:]
b=macd(p,[0,0,0,1])[2][1:]
show('ProxyKernelMacdWitnesses price sums', [pos(a),pos(b),sum(a),sum(b)], [1,F(1,2),F(-5,4),F(1,2)])
fine_a, fine_b = [0]*4,[0,0,1,0]
show('ProxyKernelMacdWitnesses fine/coarse', [macd(p,fine_a)[2][3],macd(p,fine_b)[2][3],macd(p,fine_a[1::2])[2][1],macd(p,fine_b[1::2])[2][1]], [0,F(-1,2),0,0])
x,y=[3,-5,3],[2,0,2]
show('ProxyKernelWitnesses bar sums',[pos(x),pos(y),sum(x),sum(y)],[6,4,1,4])
d=ds([0,3,1,4,4,2])
show('ProxyKernelWitnesses path variation',[pos(d),pos([-v for v in d]),sum(map(abs,d)),sum(d)],[6,4,10,2])
_,dea,hist=macd(p,[10,14,12,18])
show('ProxyKernelWitnesses histogram/DEA',[2*j for j in ds(dea)],hist[1:])
qf,qs,qg=[F(n-1,n+1) for n in (12,26,9)]
show('ProxyKernelMacd standard kernel: three geometric sums times prefactor',2*qg*(qs-qf)/((1-qf)*(1-qs)*(1-qg)),56)

def rest(xs):
    return (xs[-1],pos(ds([0,*xs])))

def dip(e):
    return rest([5,-e,1+e])

show('StructImpulseWitnesses dip windows',[dip(F(1,10)),dip(F(1,1000)),rest([2]),dip(F(1,100)),dip(2)],[(F(11,10),F(31,5)),(F(1001,1000),F(3001,500)),(2,2),(F(101,100),F(301,50)),(3,10)])
show('StructImpulseWitnesses dip/merged gap',[2-dip(F(1,10))[0],dip(F(1,10))[1]-2>=4],[F(9,10),True])
xs=[-1,2]
show('StructImpulseWitnesses six readings',[sum(ds(xs)),pos(ds(xs)),sum(ds([5,*xs])),pos(ds([5,*xs])),*rest(xs)],[3,3,-3,3,2,3])
show('StructImpulseWitnesses changed predecessor',xs[-1]-9,-7)
show('StructImpulseWitnesses negative/raw peak',[rest([-1]),rest(xs)],[(-1,0),(2,3)])
show('StructImpulseWitnesses cross-branch',[pos([1-2]),pos([3-2]),pos([4-4])],[0,1,0])
show('StructImpulseWitnesses common branch',[rest([2,-1])[1],rest([3,-2])[1],rest([5,-3])[1]],[2,3,5])
g=[F(i) for i in [100,'199/2',101,'201/2',102,'203/2','209/2','215/2',107,'1073/10']]
h=macd((12,26,9),g)[2]
m1,m2=g[4]-g[1],g[9]-g[5]
v1=(g[4]-g[3])-(g[2]-g[1])
v2=(g[9]-g[8])-(g[7]-g[5])/2
show('StructImpulseWitnesses G',[v1,v2,m1<m2,m1/3<m2/4,pos(h[1:5])<pos(h[5:10])],[0,F(-27,10),True,True,True])
