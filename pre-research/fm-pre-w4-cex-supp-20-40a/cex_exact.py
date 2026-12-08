#!/usr/bin/env python3
"""独立穷举，运算全部用有理数。显示用十进制不参与判定。"""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import combinations, product
from functools import cache

def ordered(seg, rev):
    d, (lo,hi), (i,j), ent, ext = seg
    le = (lambda x,y:x>=y) if rev else (lambda x,y:x<=y)
    return i<=j and le(lo,ent) and le(ent,hi) and le(lo,ext) and le(ext,hi)

def center_ok(z, rev=False):
    _, a,b,c,more = z
    le = (lambda x,y:x>=y) if rev else (lambda x,y:x<=y)
    init = (a,b,c)
    low, high = (min,max) if rev else (max,min)
    lo = low(s[1][0] for s in init)
    hi = high(s[1][1] for s in init)
    return le(lo,hi) and all(le(lo,s[1][1]) and le(s[1][0],hi) for s in more)

def change(seg, f):
    d, (lo,hi), span, ent, ext = seg
    return (d,(f[lo],f[hi]),span,f[ent],f[ext])

def reverse(seg):
    d, (lo,hi), span, ent, ext = seg
    return (1-d,(hi,lo),span,ent,ext)

def walk(z, action):
    start,a,b,c,tail = z
    return start,action(a),action(b),action(c),tuple(map(action,tail))

def check_centers():
    for n,m,spans,extensions in [(2,4,[(0,0),(1,3)],1),(3,5,[(2,4)],0)]:
        segments = [(d,(lo,hi),span,ent,ext) for lo in range(n) for hi in range(lo,n)
                    for ent,ext in product(range(lo,hi+1), repeat=2)
                    for d,span in product(range(2),spans)]
        assert all(ordered(s,False) for s in segments)
        embeds = list(combinations(range(m),n))
        table = {}
        for f in embeds:
            for s in segments:
                # 同时反转两端序时，换价的载体函数仍是 f。
                x = reverse(change(s,f))
                y = change(reverse(s),f)
                assert ordered(x,True) and ordered(y,True)
                table[f,s] = x,y
        identity = tuple(range(n))
        count = Counter()
        for a,b,c in product(segments,repeat=3):
            if not center_ok((0,a,b,c,())):
                continue
            for tail in ([()] + [(s,) for s in segments]) if extensions else [()]:
                if not center_ok((0,a,b,c,tail)):
                    continue
                for start in (0,3):
                    z = start,a,b,c,tail
                    zz = walk(walk(z,reverse),reverse)
                    assert walk(zz,lambda s:change(s,identity)) == z, z
                    count['双反序'] += 1
                    count['单点核'] += max(s[1][0] for s in (a,b,c)) == min(s[1][1] for s in (a,b,c))
                    count['方向不交替'] += a[0]==b[0] or b[0]==c[0]
                    count['方向逆于净端价'] += any((s[3]>s[4] if s[0] == 0 else s[3]<s[4]) for s in (a,b,c)+tail)
                    count['有延伸'] += bool(tail)
                    for f in embeds:
                        x = walk(z,lambda s:table[f,s][0])
                        y = walk(z,lambda s:table[f,s][1])
                        assert x == y and center_ok(x,True), (z,f)
                        count['换价对偶'] += 1
        print('中枢', n,m,len(segments),len(embeds),dict(count),flush=True)

F,Z,P = 0,1,2
seeds = [(F,Q(0)),(Z,Q(-2,3)),(P,Q(5,4))]
triples = list(product(seeds,repeat=3))
first = (seeds[0],)*3
periods = [(1,3,3),(2,5,4),(12,26,9),(1,2,1),(2,5,1),(2,5,2),(2,5,5),(1,2,2)]

def alpha(n):
    return Q(2,n+1)

def init(a, seed, x):
    kind, v = seed
    return x if kind==F else v if kind==Z else v+a*(x-v)

def macd(per, seed, xs):
    af,as_,ag = map(alpha,per)
    f = init(af,seed[0],xs[0])
    s = init(as_,seed[1],xs[0])
    g = init(ag,seed[2],f-s)
    points = [(f-s,g,2*(f-s-g))]
    for x in xs[1:]:
        f += af*(x-f)
        s += as_*(x-s)
        d = f-s
        g += ag*(d-g)
        points.append((d,g,2*(d-g)))
    return points

def run(h,s,e,join,sign):
    good = lambda h: sign*h >= 0 if join else sign*h > 0
    return (s<e and all(map(good,h[s+1:e+1])) and any(sign*x>0 for x in h[s+1:e+1])
            and (s==0 or not good(h[s])) and not good(h[e+1]))

def leg(d,s,e,join,sign):
    good = lambda x,y: sign*y>=sign*x if join else sign*y>sign*x
    return (s<e and all(good(d[i],d[j]) for i,j in combinations(range(s,e+1),2))
            and sign*d[e]>sign*d[s] and (s==0 or not good(d[s-1],d[s]))
            and not good(d[e],d[e+1]))

@cache
def decay(p):
    return tuple(Q(n-1,n+1) for n in p)

@cache
def response(q,r,t):
    return (1-q)*sum(q**j*r**max(0,t-j) for j in range(t))

def lag(n):
    return Q(n-1,2)

@cache
def kernel(p,n):
    f,s,g = decay(p)
    return 2*g*(s-f)*sum(f**i*s**j*g**max(0,n-i-j)
                        for i in range(n+1) for j in range(max(0,n+1-i)))

@cache
def boundary(p,seed,x0,x1,t):
    f,s,g = decay(p)
    v = (x1 if t else x0)-x0
    f0,s0 = (init(alpha(p[i]),seed[i],x0) for i in (0,1))
    g0 = init(alpha(p[2]),seed[2],f0-s0)
    A,B = f0-x0+lag(p[0])*v,s0-x0+lag(p[1])*v
    C = g0-(lag(p[1])-lag(p[0]))*v
    return 2*(A*(f**t-response(g,f,t))-B*(s**t-response(g,s,t))-C*g**t)

def check_paths():
    for per in periods:
        count=Counter()
        for x in product(map(Q,[-1,0,Q(3,2)]),repeat=4):
            for tail in (Q(0),Q(3,2)):
                price=x+(tail,)*5
                conv=[sum(kernel(per,j)*(price[t-j]-2*price[t-j-1]+price[t-j-2])
                          for j in range(max(0,t-1))) for t in range(len(price))]
                for seed in triples:
                    pt=macd(per,seed,price)
                    d=tuple(z[1] for z in pt)
                    h=tuple(z[2] for z in pt)
                    count['路径'] += 1
                    for t,ht in enumerate(h):
                        assert ht==conv[t]+boundary(per,seed,x[0],x[1],t), (per,seed,price,t)
                        count['卷积'] += 1
                    for s,e,sign,join in product(range(4),range(4),(-1,1),(False,True)):
                        a,b = run(h,s,e,join,sign),leg(d,s,e,join,sign)
                        count['切组窗口' if not join else '接平窗口'] += 1
                        if a!=b:
                            assert per[2]==1 and not a and b, (per,seed,price,s,e,sign,join)
                            count['周期一差异切组' if not join else '周期一差异接平'] += 1
                        if a and b:
                            count['同真切组' if not join else '同真接平'] += 1
                            count['同真左贴零'] += s==0
                            count['同真右贴末'] += e==3
        print('路径',per,dict(count),flush=True)

def prices_for_steps(ds):
    # (1,3,3) 首值播种。给定 DEA 增量，分别反解信号线和快慢线。
    g,s,x = Q(0),Q(0),[Q(0)]
    for step in ds:
        dif = g+2*step
        x.append(s+2*dif)
        s=(s+x[-1])/2
        g+=step
    return x

def specimens():
    for case, steps in [('首平',[0,1,-1,-1]),('中平',[1,0,1,-1]),
                        ('尾平',[1,0,-1,-1]),('全平',[0,0,0,0]),
                        ('末端续涨',[1,0,1,1]),('末端转跌',[1,0,1,-1])]:
        for sign in (-1,1):
            x=prices_for_steps([sign*Q(k) for k in steps])
            pts=macd((1,3,3),first,x)
            d,h=[p[1] for p in pts],[p[2] for p in pts]
            assert h[1:] == [sign*2*k for k in steps]
            sruns=[[(s,e) for s,e in product(range(4),repeat=2) if run(h,s,e,join,sign)]
                   for join in (False,True)]
            assert all(run(h,s,e,join,sign)==leg(d,s,e,join,sign)
                       for s,e,join in product(range(4),range(4),(False,True)))
            print(case,sign,'价',list(map(str,x)),'倍柱',list(map(str,h)),
                  'DEA',list(map(str,d)),'切组及接平',sruns)
    x=list(map(Q,[0,2,2]))
    pts=macd((1,3,1),first,x)
    for join in (True,False):
        assert not run([k[2] for k in pts],0,1,join,1)
        assert leg([k[1] for k in pts],0,1,join,1)
    print('周期一反例',x,pts)
    z=list(map(Q,[0,0,1]))
    a=macd((1,3,3),first,z)[2][2]
    b=macd((1,3,3),first,[Q(0)]*3)[2][2]
    assert a==Q(1,2) and b==0 and boundary((1,3,3),first,Q(0),Q(0),2)==0
    print('同首两价不同倍柱',a,b)
    pts=macd((1,3,3),((Z,Q(1)),(Z,Q(0)),(Z,Q(0))),list(map(Q,[4,4,4,4])))
    d,h=[p[1] for p in pts],[p[2] for p in pts]
    assert h[0]>0 and run(h,0,1,False,1) and leg(d,0,1,False,1)
    print('零时刻非零柱仍不进入窗口',pts)

def check_mass():
    p=(12,26,9)
    f,s,g=decay(p)
    c=2*g*(s-f)
    assert c/((1-f)*(1-s)*(1-g))==56
    u=Q(0); v=Q(0); sN=Q(0)
    for n in range(257):
        u=f*u+s**n
        v=g*v+u
        if n<=8:
            assert c*v==kernel(p,n)
        sN += c*v
        L=(n+3)//3
        bound=min(Q(56),56*(f**L+s**L+g**L))
        assert 0 < 56-sN <= bound
        if n in (0,1,2,8,16,32,64,128,256):
            def dec(x):
                with localcontext() as ctx:
                    ctx.prec=12
                    return Decimal(x.numerator)/Decimal(x.denominator)
            print('核部分和',n,str(sN) if n<=2 else '',dec(sN),
                  '实际差',dec(56-sN),'尾上界',dec(bound),'阈值',L)

def check_linear():
    counts=Counter()
    for p,a,v in product(periods,list(map(Q,[-2,Q(-2,3),0,Q(5,4),3])),
                         list(map(Q,[-3,Q(-1,2),0,Q(2,3),2]))):
        pts=macd(p,first,[a+v*t for t in range(13)])
        f,s,g=decay(p)
        lf,ls=map(lag,p[:2])
        for t,pt in enumerate(pts):
            d=v*(ls*(1-s**t)-lf*(1-f**t))
            e=v*((ls-lf)*(1-g**t)-ls*response(g,s,t)+lf*response(g,f,t))
            assert pt==(d,e,2*(d-e)),(p,a,v,t)
            counts[p]+=1
    print('首值匀速暂态',dict(counts))

def check_witnesses():
    p=(1,3,3)
    a=[0]*10
    b=[0,0,1]+[0]*7
    vals=[macd(p,first,list(map(Q,x)))[t][2] for x,t in [(a,3),(b,3),(a[1::2],1),(b[1::2],1)]]
    assert vals==[0,Q(-1,2),0,0]
    xs=[macd(p,first,list(map(Q,x))) for x in ([0,2,0,-2],[0,0,0,1])]
    bars=[[pt[2] for pt in x[1:]] for x in xs]
    vals=[sum(max(y,0) for y in g) for g in bars]+list(map(sum,bars))
    assert vals==[1,Q(1,2),Q(-5,4),Q(1,2)] and vals[1]<vals[0] and vals[2]<vals[3]
    print('判例二柱高',bars,'四种读数',vals)

if __name__=='__main__':
    specimens()
    check_witnesses()
    check_mass()
    check_linear()
    check_centers()
    check_paths()
