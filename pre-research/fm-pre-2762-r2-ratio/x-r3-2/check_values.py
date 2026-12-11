"""稿内有理数见证。无行情/网络依赖；内核结构见 Checks.lean。"""
from fractions import Fraction as Q
from itertools import product

def avg(xs):
    return sum(xs, Q(0)) / len(xs)

def sma(v, t, k):
    assert 0 <= t < len(v) and k > 0
    return avg(v[max(0, t+1-k):t+1])

def first_missing(mask):
    return next((k for k,x in enumerate(mask,1) if not x),len(mask)+1)

def grade(v, start, now, lens, rule='ge', hi=None, short='exclude'):
    back=2 if rule in ('up','hold2') else 1
    if short=='exclude' and max(lens)+back > start+2:
        return None
    def at(t,k):
        if t+1<back: return False
        if short!='partial' and t+2-back<k: return False
        if rule=='up':
            return v[t-1] <= sma(v,t-1,k) and v[t] > sma(v,t,k)
        if rule=='hold2':
            return t>=1 and all(v[i]>=sma(v,i,k) for i in (t-1,t))
        p=(v if hi is None else hi)[t]
        return p>sma(v,t,k) if rule=='gt' else p>=sma(v,t,k)
    bits=[any(at(i,k) for i in range(start,now+1)) for k in lens]
    return first_missing(bits)

# 均线、严格与非严格、定锚、Short、负控
ks=(5,13,21,34,55,89,144,233)
def ema(v, k):
    a=Q(2,k+1); u=v[0]
    for d in v[1:]: u=(1-a)*u+a*d
    return u
c=[10]*4+[1,Q(15,2)]
assert (sma(c,5,5),ema(c,5))==(Q(77,10),Q(43,6))
c[-1]=2
assert grade(c,4,5,[5])==1 and grade(c,4,5,[5],hi=c[:-1]+[9])==2
tie=c[:-1]+[Q(33,5)]
assert (grade(c,4,5,[5],hi=tie), grade(c,4,5,[5],'gt',hi=tie))==(2,1)
c=[10]*4+[1,9,2,3]
assert [grade(c,a,7,[5]) for a in [4,6]]==[2,1]
d=[10]*12+[30]*3+[12,16]
assert [grade(d,15,16,[k]) for k in (13,10)]==[2,1]
assert [grade(list(range(1,18)),0,16,ks,short=s) for s in ('partial','undef','exclude')]==[9,3,None]
assert [grade([1]*5,4,4,[5],'hold2',short=s) for s in ('partial','undef','exclude')]==[2,1,None]
assert grade([1,1],0,0,[1])==grade([1,1],0,1,[1])==2
assert [grade(c,i,i,[5]) for i in [6,5]]==[1,2]
c=[10]*13+[1,9,5,30]
assert [grade(c,13,t,[5,13]) for t in range(13,17)]==[1,2,2,3]
assert sma(c,15,5)==7>c[15]
assert [grade([10]*13+[1,30],13,t,[5,13]) for t in (13,14)]==[1,3]
c=[8,8,7,6,1,6]
assert [grade(l,4,5,[5]) for l in (c,[v*v for v in c])]==[2,1]
a=[10]*4+[1,8,5]; b=[10]*4+[1,2,7]
plus=lambda x,y: [a+b for a,b in zip(x,y,strict=True)]
assert [grade(q,4,6,[5]) for q in (a,b,plus(a,b),plus(a,a))]==[2,2,1,2]
# 全部 45 对都从同一段实际收盘预热重新截窗计算
warm=list(range(1232,999,-1))
prices=[Q(2001,2),1003,1007,1012,1020,1032,1050,1080,1118]
for u,v in product(range(1,10),repeat=2):
    if u>v: continue
    q=warm+[prices[u-1],prices[v-1]+Q(1,8)]
    assert q[-3]<q[-2]<q[-1] and [grade(q,233,t,ks,'up') for t in (233,234)]==[u,v]
    def crossings(t): return [k for k in ks if q[t-1]<=sma(q,t-1,k) and q[t]>sma(q,t,k)]
    assert crossings(233)==list(ks[:u-1]) and crossings(234)==list(ks[u-1:v-1])
for c in (99,100,101):
    assert grade([100]*233+[c],233,233,ks,'up')==(1 if c<=100 else 9)
q=[100]*233+[Q(403,4)]*2;q[229]=104
assert [grade(q,233,t,ks,'up') for t in (233,234)]==[1,9]
assert sma(q,233,5)==Q(2019,20) and sma(q,233,4)==Q(1603,16)
q=[100]*232+[110,111,112]
assert grade(q,233,233,ks,'up')==1 and grade(q,232,233,ks,'up') is None
assert grade(q,232,233,ks,'up',short='undef')==8
# X1.6 几何证据与均线直接对齐（最高价、收盘、EMA 三种读数）
g=[101,9,11,13,19,14]; inc=[15,11,12,14,12,99,16,18,20,17]
assert sma(g,4,5)==Q(153,5)>20 and sma(inc,8,5)==33>21
cs=[Q(s) for s in ('18.5','16.5','14.5','12.5','10.5','8.5','9.9','9.7','9.5','9.3','9.1','9.0')]
assert cs[10]<sma(cs,10,5)==Q(19,2)<21
assert ema(([300,298,296,294]+cs[4:])[:11],5)>21
# X3.2 同极值而中间异序，X4.4 四格
for x,y,e in [([1,2,3,4],[1,3,2,4],(True,True)),([1,2],[2,1],(False,False))]:
    z=plus(x,y)
    assert (max(z)==max(x)+max(y),min(z)==min(x)+min(y))==e
def ret(pre,post): return avg([Q(a,b)-1 for a,b in zip(post,pre,strict=True)])
for flip,turn in product((False,True),repeat=2):
    x=(6,Q(22,5)) if flip else (3,6); y=(3,6) if turn else (1,2)
    assert (x[0]>=x[1])==flip and (ret((1,2),y)>ret((2,4),x))==turn
# X4.6 同口径端点及删行
assert (Q(48,80)+Q(85,95))/8==Q(71,380)<Q(85,95)/3==Q(17,57)
assert (Q(1,25)+Q(2,9))/4==Q(59,900)<Q(2,9)/3==Q(2,27)
assert (-Q(3,125)+Q(2,9))/5==Q(223,5625)<Q(2,27)
assert Q(100+200,2) == 150 > 100 and Q(1+1,2)==1
assert max(10,0-(-13))==13 and Q(1+1-13,2+1+2)==-Q(11,5)
assert Q(1,2)>-Q(11,5) and Q(1-13,2+2)==-3
print('同窗类号及旧负控、45 对逐价双期、三种笔顶读数、共同极值、热点四格、删单与三组端点均符。')
