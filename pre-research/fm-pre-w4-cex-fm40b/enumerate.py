"""精确有理数小模型。每次有资格的量词实例计一次；内核夹具在独立文件重放。"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product, pairwise

E = tuple(map(Q, (-1, 0, '1/2')))
A = tuple(map(Q, (-1, 0, 1)))
D = (1,-1)
K = (0,1)
count, fails = Counter(), Counter()
firstbad, sample = {}, {}

def chk(i, ok, *x):
    count[i] += 1
    if i not in sample and ok:
        sample[i] = x
    if not ok:
        fails[i] += 1
        firstbad.setdefault(i, x)

def read(k, f, r):
    if not k:
        return (r[-1] if r else f)-f
    return sum(max(y-x, 0) for x,y in pairwise((f,*r)))

def chain(x, side=1):
    return all(side*a <= side*b for a,b in pairwise(x))

R = [tuple(product(E, repeat=n)) for n in range(4)]
for f in E:
    for k in K: chk(1,read(k,f,())==0,k,f)
    for rr in R:
        for r in rr:
            ep,pv = read(0,f,r),read(1,f,r)
            chk(2,ep==(r[-1] if r else f)-f,f,r)
            chk(5,pv>=0,f,r)
            chk(6,ep<=pv,f,r)
            for x in r: chk(14,x-f<=pv,f,r,x)
            if chain((f,*r)): chk(15,pv==ep,f,r)
            if chain((f,*r),-1): chk(16,pv==0,f,r)
            for k in K:
                for c in E:
                    chk(10,read(k,f+c,tuple(t+c for t in r))==read(k,f,r),k,f,r,c)
                for a in (*A[1:],Q('1/2')):
                    chk(11,read(k,a*f,tuple(a*t for t in r))==a*read(k,f,r),k,f,r,a)
            for x in E:
                chk(3,read(1,f,(x,*r))==max(x-f,0)+read(1,x,r),f,x,r)
                chk(4,read(0,f,(x,*r))==x-f+read(0,x,r),f,x,r)
                last=r[-1] if r else f
                chk(8,read(0,f,(*r,x))==ep+x-last,f,r,x)
                chk(9,read(1,f,(*r,x))==pv+max(x-last,0),f,r,x)
            for j in range(len(r)+1):
                up,down=r[:j],r[j:]
                peak=up[-1] if up else f
                if chain((f,*up)) and chain((peak,*down),-1):
                    chk(17,pv==peak-f,f,up,down)
                if down:
                    y,*ys = down
                    for k in K:
                        chk(7,read(k,f,r)==read(k,f,(*up,y))+read(k,y,ys),k,f,y,up,tuple(ys))
for rr in R:
    for f1,f2,r1,r2 in product(E,E,rr,rr):
        for a,b in product(A,repeat=2):
            chk(12,read(0,a*f1+b*f2,tuple(a*x+b*y for x,y in zip(r1,r2)))==a*read(0,f1,r1)+b*read(0,f2,r2),a,b,f1,f2,r1,r2)
        chk(13,read(1,f1+f2,tuple(x+y for x,y in zip(r1,r2)))<=read(1,f1,r1)+read(1,f2,r2),f1,f2,r1,r2)

@dataclass(frozen=True)
class Leg:
    dir: int
    start: int
    dt: int
    en: Q
    ex: Q
    widen: int = 0
    def raw(self): return (self.ex-self.en)/self.dt
    def speed(self, side): return self.raw() if side==1 else -self.raw()
    def end(self): return self.start+self.dt
    def followed(self,b): return self.dir!=b.dir and b.start-self.end() in (0,1)

for a,d,t,e,x,b in product(range(2),D,(1,2),E,E,(0,1)):
    l=Leg(d,a,t,e,x,b)
    chk(18,l.raw()*t==x-e,l)
    chk(19,(l.raw()>0)==(e<x),l)
    chk(20,l.raw()==(l.ex-l.en)/t,l)
    chk(21,l.speed(-1)==-l.speed(1),l)
    for side in D: chk(22,l.speed(-side)==-l.speed(side),l,side)
for side,t,d,e1,x1,e2,x2,a,b in product(D,(1,2),D,E,E,E,E,A,A):
    l1,l2=Leg(d,0,t,e1,x1),Leg(-d,0,t,e2,x2,1)
    l=Leg(d,0,t,a*e1+b*e2,a*x1+b*x2)
    chk(23,l.speed(side)==a*l1.speed(side)+b*l2.speed(side),side,l,l1,l2,a,b)

nwin,bad_direction,unmatched=Counter(),Counter(),Counter()
prevG = Counter()
for n in (1,2,3):
    for d,dts,gaps,ends in product(D,product((1,2),repeat=n),product((0,1),repeat=n-1),product(product(E,repeat=2),repeat=n)):
        start = 2
        legs=[]
        for i,(t,(e,x)) in enumerate(zip(dts,ends)):
            l=Leg(d*(-1)**i,start,t,e,x)
            legs.append(l)
            start=l.end()+(gaps[i] if i+1<n else 0)
        w=tuple(legs)
        assert all(x.followed(y) for x,y in pairwise(w))
        nwin[n]+=1
        bad_direction[n]+=any(l.dir*(l.ex-l.en)<0 for l in w)
        unmatched[n]+=any(x.ex!=y.en for x,y in pairwise(w))
        for side in D:
            r=tuple(l.speed(side) for l in w)
            first,last=r[0],r[-1]
            rest=r[1:]
            terminal,positive=read(0,0,r),read(1,0,r)
            chk(27,read(0,first,rest)==last-first,w,side)
            chk(34,terminal==last,w,side)
            chk(35,positive==read(1,0,r),w,side)
            chk(43,positive>=0,w,side)
            chk(44,terminal<=positive,w,side)
            for l,x in zip(w,r): chk(45,x<=positive,w,side,l)
            for i in range(n+1):
                up,down=r[:i],r[i:]
                peak=up[-1] if up else Q(0)
                if chain((0,*up)) and chain((peak,*down),-1):
                    chk(46,positive==peak,w,side,up,down)
                    if max(r)>=0: chk(54,positive==max(r),w,side,up,down)
                    chk(55,positive==max(r),w,side,up,down)
            for k in K:
                inside=read(k,first,rest)
                chk(24,inside==read(k,first,tuple(l.speed(side) for l in w)[1:]),w,k,side)
                if n==1: chk(32,inside==0,w,k,side)
                for v in E:
                    zero=read(k,v,r)
                    chk(25,zero==read(k,v,tuple(l.speed(side) for l in w)),w,k,side,v)
                    if not k:
                        chk(28+1,zero==last-v,w,side,v)
                        chk(30,zero==first-v+inside,w,side,v)
                        if n==1: chk(33,zero==first-v,w,side,v)
                    else:
                        chk(31,zero==max(first-v,0)+inside,w,side,v)
                for i in range(1,n):
                    left,right=r[:i],r[i:]
                    jump=read(k,left[-1],right)
                    if (k,side)==(0,1):
                        chk(36,w[i-1].followed(w[i]),w,i)
                        chk(42,sum(r)==sum(left)+sum(right),w,side,i)
                    elif k==0:
                        chk(42,sum(r)==sum(left)+sum(right),w,side,i)
                    chk(37,inside==read(k,first,left[1:])+jump,w,k,side,i)
                    for v in E: chk(38,read(k,v,r)==read(k,v,left)+jump,w,k,side,v,i)
                for e,x,dt,gap in product(E,E,(1,2),(0,1)):
                    p=Leg(-d,2-gap-dt,dt,e,x)
                    if p.start<0: continue
                    assert p.followed(w[0])
                    v=p.speed(side)
                    chk(26,read(k,v,r)==read(k,v,tuple(l.speed(side) for l in w)),w,p,k,side)
                    if not k: chk(28,read(0,v,r)==last-v,w,p,side)
                    for i in range(1,n):
                        chk(39,read(k,v,r)==read(k,v,r[:i])+read(k,r[i-1],r[i:]),w,p,k,side,i)

# 函数的可计算投影：同一实在三段链的所有连续子窗和所有合法切分。
ws=[(lo,hi) for lo in range(3) for hi in range(lo+1,4)]
splits=[(ws.index((lo,hi)),ws.index((lo,m)),ws.index((m,hi))) for lo,hi in ws for m in range(lo+1,hi)]
singles=[i for i,(lo,hi) in enumerate(ws) if hi-lo==1]
fs=list(product((0,1),repeat=len(ws)))
add=[f for f in fs if all(f[i]==f[j]+f[k] for i,j,k in splits)]
for f in add:
    if all(f[i]==0 for i in singles):
        for i in range(len(ws)): chk(40,f[i]==0,f,ws[i])
    for g in add:
        if all(f[i]==g[i] for i in singles):
            for i in range(len(ws)): chk(41,f[i]==g[i],f,g,ws[i])

# 第七组：独立端价的二值域，所有一至三段价格字段；包含增量换号。
P=(Q(-1),Q('1/2'))
for n in (1,2,3):
    xy=list(product(P,repeat=2*n))
    for side,p1,p2,a,b in product(D,xy,xy,A,A):
        p=tuple(a*x+b*y for x,y in zip(p1,p2))
        def win(p):
            return tuple(Leg((-1)**j,j,1,p[2*j],p[2*j+1]) for j in range(n))
        r,r1,r2=(tuple(l.speed(side) for l in win(z)) for z in (p,p1,p2))
        for v1,v2 in product(P,repeat=2):
            v=a*v1+b*v2
            chk(47,read(0,v,r)==a*read(0,v1,r1)+b*read(0,v2,r2),side,p1,p2,a,b,v1,v2)
            if a>=0 and b>=0:
                ds=[(y-x,z-w) for (x,y),(w,z) in zip(pairwise((v1,*r1)),pairwise((v2,*r2)))]
                eq=read(1,v,r)==a*read(1,v1,r1)+b*read(1,v2,r2)
                chk(53,eq,side,p1,p2,a,b,v1,v2)
                if all((x>=0 and y>=0) or (x<=0 and y<=0) for x,y in ds):
                    chk(52,eq,side,p1,p2,a,b,v1,v2)
        chk(48,read(0,r[0],r[1:])==a*read(0,r1[0],r1[1:])+b*read(0,r2[0],r2[1:]),side,p1,p2,a,b)
        if a>=0 and b==0:
            for v in P: chk(49,read(1,a*v,r)==a*read(1,v,r1),side,p1,a,v)
        # 记录有前驱的端点差；前驱历时固定二格，相反起笔方向。
        for e1,x1,e2,x2 in ((P[0],P[1],P[1],P[0]), (P[0],P[0],P[0],P[1])):
            s1,s2=side*(x1-e1)/2,side*(x2-e2)/2
            s=side*((a*x1+b*x2)-(a*e1+b*e2))/2
            chk(51,read(0,s,r)==a*read(0,s1,r1)+b*read(0,s2,r2),side,p1,p2,a,b,e1,x1,e2,x2)

for i in sorted(count):
    print(i,count[i],fails[i],sep='\t')
    if i in firstbad: print('首反例',i,firstbad[i])
print('窗数',dict(nwin),'净方向逆于起笔方向',dict(bad_direction),'端价不共端',dict(unmatched))
print('函数表',len(fs),'可加表',len(add),'子窗',len(ws),'切分',len(splits))
print('抽样成功参数', sample)
