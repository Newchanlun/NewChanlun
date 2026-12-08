"""有限搜索。价格、速度均为半单位整数，系数不缩放；生成的合成价不截断。"""
from itertools import product, pairwise
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from dataclasses import dataclass,replace
n=Counter(); fail=Counter(); meta=Counter()
def ck(name, truth):
    n[name]+=1
    if not truth: fail[name]+=1
def dif(u,x): return tuple(b-a for a,b in pairwise((u,*x)))
def read(k,u,x):
    return (x[-1]-u) if k==0 else sum(max(0,b-a) for a,b in pairwise((u,*x)))
def singlescope(mode,lookup,ws,ctx):
    return all(lookup(u,i)==0 for i,(a,b) in enumerate(ws) if a+1==b
               for u in ctx if mode is None or mode[a]==u)
# 任意函数：所有子窗均在域内；每个实际切口传前窗末速。
for vel,ctx,out in [((0,1,0),(0,1),(0,1)),((-1,1),(-1,1),(-1,0,1))]:
    N=len(vel); ws=[(i,j) for i in range(N) for j in range(i+1,N+1)]
    cuts=[(ws.index((a,b)),ws.index((a,m)),ws.index((m,b)),ctx.index(vel[m-1])) for a,b in ws for m in range(a+1,b)]
    modes=[None,*product(ctx,repeat=N)]
    hist=Counter()
    for row in product(out,repeat=len(ctx)*len(ws)):
        m=len(ws)
        get=lambda u,i:row[ctx.index(u)*m+i]
        loc=row[:m]==row[m:]
        add=all(row[c*m+i]==row[c*m+l]+row[p*m+r] for c in range(2) for i,l,r,p in cuts)
        strong=singlescope(None,get,ws,ctx)
        if add and strong: ck('cutAdditive_all_singles_zero',not any(row))
        for mode in modes:
            s=singlescope(mode,get,ws,ctx)
            if loc and add and s: ck('endpoint_trilemma',not any(row))
            if loc and mode is not None: ck('single_scopes_agree_on_local',s==strong)
            if mode is None or mode==vel: hist[(str(mode),loc,add,s)]+=1
    print('函数全集',vel,'输入数',len(out)**(len(ctx)*len(ws)),'切口',len(cuts),'分类',sorted(hist.items()))
# 三种具体读数与扣项读数。用所有长度 1 至 3 的投影速度；每种速度表可由独立起笔方向、
# 历时 1 和不共端端价的合法腿实现。负命题只要求全域内存在一个反例。
V=(-1,0,1); words=[x for size in (1,2,3) for x in product(V,repeat=size)]
for d,k in product((-1,1),(0,1)):
    deficit=Counter()
    for raw in words:
        x=tuple(d*a for a in raw)
        for u in V:
            for v in V:
                a=read(k,u,x); b=read(k,v,x)
                rhs=(u==v) if k==0 else max(x[0]-u,0)==max(x[0]-v,0)
                ck('incoming_same_value_iff',(a==b)==rhs)
                deficit['非局部']+=a!=b
            ck('incoming_at_first',read(k,x[0],x)==(0 if len(x)==1 else read(k,x[0],x[1:])))
            inside=lambda y:read(k,y[0],y[1:]) if len(y)>1 else 0
            ck('inside_profile.局部',inside(x)==read(k,x[0],x))
            if len(x)==1:
                ck('inside_profile.单',inside(x)==0)
                ck('incoming_profile.单',read(k,x[0],x)==0)
                deficit['严格单']+=read(k,u,x)!=0
                deficit['固定单']+=read(k,0,x)!=0
                deficit['和单']+=sum(x)!=0
            for i in range(1,len(x)):
                l,r=x[:i],x[i:]
                ck('sumSingles_profile.可加',sum(x)==sum(l)+sum(r))
                ck('incoming_profile.可加',read(k,u,x)==read(k,u,l)+read(k,l[-1],r))
                deficit['窗内切口']+=inside(x)!=inside(l)+inside(r)
                deficit['固定切口']+=read(k,0,x)!=read(k,0,l)+read(k,0,r)
        # s 在当前各腿独立指定，不把它当成速度的函数。
        for s in product(V,repeat=len(x)):
            F=lambda u,z,ss: z[-1]-u-sum(y-t for y,t in zip(z,ss))
            for u in V:
                if len(x)==1: ck('compensated_profile.单',F(s[0],x,s)==0)
                ck('compensated_profile.非局部',F(u,x,s)!=F(u+1,x,s))
                for i in range(1,len(x)):
                    ck('compensated_profile.可加',F(u,x,s)==F(u,x[:i],s[:i])+F(x[i-1],x[i:],s[i:]))
    for key in ('非局部','严格单','固定单','和单','窗内切口','固定切口'):
        ck('非全称反侧.'+key,deficit[key]>0)
    print('方向与读法',d,k,'反侧数',dict(deficit))
@dataclass(frozen=True)
class Leg:
    d:int; t:int; dt:int; a:int; b:int; wide:int
    def vel(self,side): return side*(self.b-self.a)//self.dt
def ok(x,y):
    return x.d!=y.d and y.t-x.t-x.dt in (0,1)
def mix(a,b,x,y,z):
    return (x.d==y.d==z.d and (x.t,x.dt)==(y.t,y.dt)==(z.t,z.dt)
            and x.a==a*y.a+b*z.a and x.b==a*y.b+b*z.b)
def wm(a,b,x,y,z):
    return len(x)==len(y)==len(z) and all(mix(a,b,p,q,r) for p,(q,r) in zip(x,zip(y,z)))
def refwm(a,b,x,y,z):
    mark=lambda w:[(l.d,l.t,l.t+l.dt) for l in w]
    if mark(x)!=mark(y) or mark(y)!=mark(z): return False
    return all((p.a,p.b)==(a*q.a+b*r.a,a*q.b+b*r.b) for p,q,r in zip(x,y,z))
for u in (-1,0,1):
    ck("speedIncrements",dif(u,())==())
P=(-2,2)
for sz in (1,2):
    for d,dts,gaps in product((-1,1),product((1,2),repeat=sz),product((0,1),repeat=sz-1)):
        def mk(pr,wide):
            arr=[]; t=3
            for i,dt in enumerate(dts):
                arr.append(Leg(d*(-1)**i,t,dt,*pr[2*i:2*i+2],wide))
                if i+1<sz:t+=dt+gaps[i]
            return tuple(arr)
        prices=list(product(P,repeat=2*sz))
        for pr in prices:
            y=mk(pr,1)
            meta['合法原窗']+=1
            meta['方向反填']+=any(p.d*(p.b-p.a)<0 for p in y)
            meta['不共端']+=any(p.b!=q.a for p,q in pairwise(y))
            assert all(ok(p,q) for p,q in pairwise(y))
            for side in (-1,1):
                Y=tuple(l.vel(side) for l in y)
                for u in (-1,0,1):
                    ck('speedIncrements',dif(u,Y)==tuple(Y[i]-(u if i==0 else Y[i-1]) for i in range(sz)))
                for i in range(sz+1):
                    up=Y[:i]; dn=Y[i:]; top=up[-1] if up else 0
                    if (all(a<=b for a,b in pairwise((0,*up))) and all(a>=b for a,b in pairwise((top,*dn)))):
                        for p in y:
                            if p.vel(side)>=0 and all(q.vel(side)<=p.vel(side) for q in y):
                                ck('峰取等',read(1,0,Y)==p.vel(side))
            for qr,a,b in product(prices,(-1,0,1,2),(-1,0,1,2)):
                z=mk(qr,0); x=mk(tuple(a*t+b*s for t,s in zip(pr,qr)),2)
                assert wm(a,b,x,y,z)
                l=x[-1]; variants=[x,x[:-1]+(replace(l,d=-l.d),) if sz==1 else tuple(replace(o,d=-o.d) for o in x),
                    tuple(replace(o,t=o.t+1) for o in x),x[:-1]+(replace(l,b=l.b+2),),x[:-1]+(replace(l,a=l.a+2),)]
                if sz>1: variants.extend([x[1:],x[:1]])
                for xx in variants:
                    ck('WindowPriceMix',wm(a,b,xx,y,z)==refwm(a,b,xx,y,z))
                    ll=xx[-1]; yy=y[-1]; zz=z[-1]
                    expected=(ll.d,ll.t,ll.dt,ll.a,ll.b)==(yy.d,yy.t,yy.dt,a*yy.a+b*zz.a,a*yy.b+b*zz.b) and (yy.d,yy.t,yy.dt)==(zz.d,zz.t,zz.dt)
                    ck('LegPriceMix',mix(a,b,ll,yy,zz)==expected)
                for side in (-1,1):
                    X,Y,Z=[tuple(l.vel(side) for l in win) for win in (x,y,z)]
                    ck('窗内端点差',X[-1]-X[0]==a*(Y[-1]-Y[0])+b*(Z[-1]-Z[0]))
                    for v1,v2 in product((-1,1),repeat=2):
                        v=a*v1+b*v2
                        ck('起速端点差',read(0,v,X)==a*read(0,v1,Y)+b*read(0,v2,Z))
                        if a>=0 and b>=0:
                            br=all(i*j>=0 for i,j in zip(dif(v1,Y),dif(v2,Z)))
                            val=read(1,v,X)==a*read(1,v1,Y)+b*read(1,v2,Z)
                            if br:
                                ck('同分片正变差',val)
                                if a*b and any(i>0 and j>0 for i,j in zip(dif(v1,Y),dif(v2,Z))) and any(i<0 and j<0 for i,j in zip(dif(v1,Y),dif(v2,Z))): meta['非零系数且同升同降']+=1
                            elif not val: meta['删同分片后的反例']+=1
                    for gap in (0,1):
                        p1=Leg(-d,1-gap,2,-2,2,1);p2=Leg(-d,1-gap,2,2,-2,0)
                        p=Leg(-d,1-gap,2,a*p1.a+b*p2.a,a*p1.b+b*p2.b,2)
                        assert mix(a,b,p,p1,p2) and all(ok(left,win[0]) for left,win in zip((p,p1,p2),(x,y,z)))
                        ck('前驱端点差',read(0,p.vel(side),X)==a*read(0,p1.vel(side),Y)+b*read(0,p2.vel(side),Z))
# 八条原判例另外独立算。闭断言每件一个输入；参数判例各自枚举合格有理数。
for e in sorted({Q(a,b) for b in range(1,31) for a in range(1,31)}):
    p=(5,-e,1+e); result=(read(0,0,p),read(1,0,p))
    ck('判例.回吐通式',result==(1+e,6+2*e))
    if e<=Q(1,10): ck('判例.统一间隔',2-result[0]>=Q(9,10) and result[1]-2>=4)
def rates(coords):
    return tuple((Q(y)-Q(x))/(b-a) for (a,x),(b,y) in pairwise(coords))
A=rates([(2,100),(10,108),(16,105),(24,121)]),rates([(45,110),(57,116),(63,114),(78,123)])
B=rates([(0,0),(1,3),(2,2),(6,6)]),rates([(7,5),(9,6),(10,Q(11,2)),(12,Q(71,10))])
C=(Q(5),),rates([(8,29),(10,30),(11,Q(59,2)),(13,Q(307,10))])
G=rates([(1,Q(199,2)),(2,101),(3,Q(201,2)),(4,102)]),rates([(5,Q(203,2)),(7,Q(215,2)),(8,107),(9,Q(1073,10))])
delta=lambda w:w[-1]-w[0]
x,y=A
ck('判例.A',delta(x)>delta(y) and read(0,Q(-1,2),x)<read(0,-2,y))
for label,(x,y) in [('B',B),('C',C)]:
    ck('判例.'+label,delta(x)<delta(y) and x[-1]>y[-1] and (label!='B' or x[0]>y[0]))
prices=list(map(Q,['100','99.5','101','100.5','102','101.5','104.5','107.5','107','107.3']))
f=s=prices[0]; sig=0; bars=[0]
for p in prices[1:]:
    f+=(p-f)*Q(2,13);s+=(p-s)*Q(2,27);sig+=(f-s-sig)*Q(2,10);bars.append(2*(f-s-sig))
red=lambda a,b:sum(max(0,h) for h in bars[a:b+1])
x,y=G
ck('判例.G',delta(x)>delta(y) and x[-1]>y[-1] and red(1,4)<red(5,9) and Q(5,2)<Q(29,5) and Q(5,6)<Q(29,20))
print('G首值播种红柱和',float(red(1,4)),float(red(5,9)))
ck('判例.跨分片',[read(1,u,(v,)) for u,v in [(2,1),(2,3),(4,4)]]==[0,1,0])
ck('判例.负峰',read(1,0,(-1,))==0>-1)
print('字段和删前提',dict(meta))
for key,num in n.items(): print(key,num,'反例',fail[key])
assert not fail
