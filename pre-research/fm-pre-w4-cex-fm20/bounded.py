"""把基线闭区间、段和窗口逐式展开。用有界符号枚举避免重复遍历无关字段。"""
from z3 import *
from functools import lru_cache
from pathlib import Path
from itertools import product
import re, json, sys
D=Path(__file__).resolve().parent
CAP=7
R=range(CAP)
I=IntSort()
S=Datatype('段')
S.declare('段值',('向上',BoolSort()), *[(x,I) for x in ('低','高','入','出','起','终')])
S=S.create()
mk=S.constructor(0)
up,lo,hi,en,ex,begin,end=[S.accessor(0,i) for i in range(7)]
def legal(s):
 return And(0<=lo(s),lo(s)<=en(s),en(s)<=hi(s),lo(s)<=ex(s),ex(s)<=hi(s),hi(s)<=3,0<=begin(s),begin(s)<=end(s),end(s)<=2)
def within(x,a,b): return And(a<=x,x<=b)
def ALL(xs): return And(list(xs))
def ANY(xs): return Or(list(xs))
def mn(a,b): return If(a<=b,a,b)
def mx(a,b): return If(a>=b,a,b)
def bar(s):return lo(s),hi(s)
def eqr(a,b):return And(a[0]==b[0],a[1]==b[1])
def contains(a,b):return And(a[0]<=b[0],b[1]<=a[1])
def overlaps(a,b):return And(a[0]<=b[1],b[0]<=a[1])
def makecore(a,b,c):
 return mx(mx(lo(a),lo(b)),lo(c)),mn(mn(hi(a),hi(b)),hi(c))
def agg(b,ls):
 for flag,s in ls:
  b=(If(flag,mn(b[0],lo(s)),b[0]),If(flag,mx(b[1],hi(s)),b[1]))
 return b
def listseq(ls):
 ty=SeqSort(S); return Concat(*[If(f,Unit(s),Empty(ty)) for f,s in ls])
def chain(f,n):return ALL(Implies(t+1<n,up(f(t))!=up(f(t+1))) for t in range(CAP-1))
def member(s,ls):return ANY(And(f,s==v) for f,v in ls)
def lookup(a):return lambda t:a[t]
N=Int('覆盖长');M=Int('序列长');T=Int('起点'); N2=Int('第二覆盖长');T2=Int('第二起点')
Z,X,Z2=[lookup(Array(a,I,S)) for a in ('覆盖','序列','第二覆盖')]
s,v,u=Consts('额外段 回试段 另一离开段',S)
i,j,k,k2=Ints('窗口起 窗口终 定位 另位')
d=Bool('买')
bl,bh=Ints('外低 外高');B=(bl,bh)
def validCenter(z,n,t):
 c=makecore(z(0),z(1),z(2))
 return And(within(n,3,CAP),within(t,0,8),c[0]<=c[1],ALL(Implies(h<n,legal(z(h))) for h in R),ALL(Implies(h<n,overlaps(c,bar(z(h)))) for h in range(3,CAP)))
class Reader:
 def __init__(self,z,x):
  self.z,self.x=z,x
  self.c=makecore(z(0),z(1),z(2))
  self.cover=[(h<N,z(h)) for h in R]
  self.zs=[(And(h<N,up(z(h))==up(z(0))),z(h)) for h in R]
  self.stop=T+N
  self.same=And(self.stop<=M,ALL(Implies(h<N,z(h)==x(T+h)) for h in R))
 def away(self,b,p):return If(p,lo(b)>self.c[1],hi(b)<self.c[0])
 def evt(self,a,b,p):return And(If(p,hi(a)>self.c[1],lo(a)<self.c[0]),up(b)!=p,self.away(b,p))
 @lru_cache(None)
 def shape(self,p,t):
  a,b=self.x(t),self.x(t+1)
  return And(self.same,t+1<M,Or(t+1==self.stop,And(t==self.stop,self.away(a,p))),self.evt(a,b,p))
 @lru_cache(None)
 def first(self,p):
  t=self.stop
  return If(self.shape(p,t-1),t-1,If(self.shape(p,t),t,-1))
 @lru_cache(None)
 def third(self,p,t):return And(T+3<=t,self.first(p)==t)
 def dep(self,p):
  t=self.stop
  return If(self.third(p,t-1),t-1,If(self.third(p,t),t,-1))
 def dest(self):return Or(self.dep(True)>=0,self.dep(False)>=0)
g=Reader(Z,X);C=g.c;stop=g.stop;cover=g.cover;zs=g.zs
hall=agg(C,cover);hz=agg(C,zs)
def seed(x,i):
 c=makecore(x(i),x(i+1),x(i+2))
 return And(i+2<M,c[0]<=c[1])
def win(i,j):
 c=makecore(X(i),X(i+1),X(i+2))
 return And(j<=M,i+3<=j,c[0]<=c[1],ALL(Implies(i+3<=h,Implies(h<j,overlaps(c,bar(X(h))))) for h in R))
def matches(z,n,t,i,j):
 return And(win(i,j),t==i,n==j-i,ALL(Implies(h<n,z(h)==X(i+h)) for h in R))
w=matches(Z,N,T,i,j); w2=matches(Z2,N2,T2,i,j+1)
def transform(a,f,rev):
 b,t=bar(a)
 return mk(Not(up(a)) if rev else up(a),f(t if rev else b),f(b if rev else t),f(en(a)),f(ex(a)),begin(a),end(a))
def aslist(z,n):return [(t<n,z(t)) for t in R]
def evs(z,n):return [(t<n,z(t)) for t in range(0,CAP,2)]
def same_seq(a,b):return listseq(a)==listseq(b)
def hull_spec(base,ls):
 # 独立右折，依序取所有在列成员，不借用 zone 的投影。
 l,h=base
 for ok,s in reversed(ls):
  l=If(And(ok,lo(s)<l),lo(s),l);h=If(And(ok,h<hi(s)),hi(s),h)
 return l,h
def sublist(a,b):
 # 贪心从左往右消耗目标列，并跳过不在源子列的槽。
 remain=[BoolVal(True)]+[BoolVal(False)]*len(a)
 for ok,bv in b:
  rr=remain[:]
  for t,(af,av) in enumerate(a):
   remain[t+1]=Or(remain[t+1],And(Not(af),remain[t]))
   rr[t+1]=Or(remain[t+1],And(remain[t],ok,af,av==bv))
  remain=rr
 for t,(af,av) in enumerate(a):remain[t+1]=Or(remain[t+1],And(Not(af),remain[t]))
 return remain[-1]
# 参数标签控制生成的域和去重计数；结论中的全称量词用自由反例变量或有限支持展开。
rows={}
def add(idx,keys,h,q,drop=None,good=True):
 rows[idx]=(keys,h,q,drop or {},good)
def imp(h,q):return Implies(h,q)
def same_extract(z,n,i,j):
 # extract 在越界时截短，而 window? 则拒绝越界。
 length=mx(0,mn(j,M)-mn(i,M))
 return And(n==length,ALL(Implies(h<n,z(h)==X(i+h)) for h in R))
def take_flags(p,ls):return ALL(Implies(b,p(s)) for b,s in ls)
z0=Z(0)
def projected_core(ls):
 # 每一步构造新 CoreHull 的 core 均直接取自上一步。
 c=C
 for flag,a in ls:c=(If(flag,c[0],c[0]),If(flag,c[1],c[1]))
 return c
add(1,'Z',True,eqr(projected_core(cover),C));add(2,'Z',True,eqr(projected_core(zs),C))
add(3,'Z',True,ALL(contains(bar(Z(h)),C) for h in range(3)))
add(4,'Z',True,take_flags(lambda a:overlaps(C,bar(a)),cover))
add(5,'Z',True,eqr(hall,hull_spec(C,cover)));add(6,'Z',True,eqr(hz,hull_spec(C,zs)))
add(7,'Z',True,eqr(hall,hull_spec(bar(z0),cover[1:])))
add(8,'Z',True,take_flags(lambda a:contains(hall,bar(a)),cover));add(9,'Z',True,take_flags(lambda a:contains(hz,bar(a)),zs))
add(10,'Z',True,contains(hz,C));add(11,'Z',True,contains(hall,hz))
add(12,'ZB',take_flags(lambda a:contains(B,bar(a)),cover),contains(B,hall))
add(13,'ZB',take_flags(lambda a:contains(B,bar(a)),zs),contains(B,hz))
add(14,'Z',True,member(z0,zs));add(15,'Z',True,sublist(zs,cover))
add(16,'ZS',True,member(s,zs)==And(member(s,cover),up(s)==up(z0)))
alt=chain(Z,N);ax=chain(X,M)
add(17,'Z',alt,same_seq(zs,evs(Z,N)),{'交替':True})
add(18,'ZXij',w,And(T==i,same_extract(Z,N,i,j)),{'窗口':True})
add(19,'ZXij',And(ax,w),alt,{'交替':w,'窗口':ax})
extrlen=mx(0,mn(j,M)-mn(i,M))
add(20,'ZXij',And(ax,w),same_seq(zs,evs(lambda h:X(i+h),extrlen)),{'交替':w,'窗口':ax})
for n,p in [(21,True),(22,False)]:
 # 存在的离开和回试段由两次 some 等式唯一确定。
 a,b=X(k),X(k+1)
 ev=(And(hi(a)>C[1],Not(up(b)),lo(b)>C[1]) if p else And(lo(a)<C[0],up(b),hi(b)<C[0]))
 rhs=And(same_extract(Z,N,T,stop),k<M,k+1<M,Or(k+1==stop,And(k==stop,lo(a)>C[1] if p else hi(a)<C[0])),ev)
 add(n,'ZXk',True,g.shape(p,k)==rhs,good=g.shape(p,k))
pos=Or(k+1==stop,k==stop)
sh=g.shape(d,k);th=g.third(d,k)
add(23,'ZXdk',sh,pos);add(24,'ZXdk',th,sh);add(25,'ZXdk',th,T+3<=k)
add(26,'ZXdk',th,ALL(Implies(h<k,Not(g.shape(d,h))) for h in range(8)))
add(27,'ZXdkK',And(th,g.third(d,k2)),k==k2)
add(28,'ZXdk',True,th==And(T+3<=k,sh,Or(k+1==stop,And(k==stop,Not(g.shape(d,stop-1))))),good=th)
add(29,'ZXdkK',And(ax,sh,g.shape(d,k2)),k==k2,{'交替':And(sh,g.shape(d,k2))})
add(30,'ZXdk',ax,th==And(T+3<=k,sh),{'交替':True},good=th)
add(31,'ZXd',g.third(d,stop-1),N!=3)
add(32,'ZXd',And(N==3,g.shape(d,stop)),g.third(d,stop)==Not(g.shape(d,stop-1)))
add(33,'ZXdk',True,(g.dep(d)==k)==th,good=th)
add(34,'ZXk',True,g.third(True,k)==(g.dep(True)==k),good=g.third(True,k))
add(35,'ZXk',True,g.third(False,k)==(g.dep(False)==k),good=g.third(False,k))
add(36,'ZX',True,g.dest()==ANY(g.third(p,h) for p in [True,False] for h in R),good=g.dest())
A=lambda a:g.away(a,True)
L=lambda a:g.away(a,False)
E=lambda a:overlaps(C,bar(a))
buy=lambda a,b:g.evt(a,b,True)
sell=lambda a,b:g.evt(a,b,False)
add(37,'ZS',True,Not(And(A(s),L(s))),good=A(s))
add(38,'ZSV',True,Not(And(buy(s,v),sell(s,v))),good=buy(s,v))
add(39,'ZSUV',True,Not(And(buy(s,v),sell(u,v))),good=buy(s,v))
add(40,'ZXk',True,Not(And(g.shape(True,k),g.shape(False,k))),good=g.shape(True,k))
for idx in [41,42]:add(idx,'ZXkK',True,Not(And(g.third(True,k),g.third(False,k2))),good=g.third(True,k))
add(43,'ZX',True,Not(And(g.dep(True)>=0,g.dep(False)>=0)),good=g.dep(True)>=0)
add(44,'ZS',True,Not(E(s))==Or(A(s),L(s)))
add(45,'ZS',True,Or(And(E(s),Not(A(s)),Not(L(s))),And(Not(E(s)),A(s),Not(L(s))),And(Not(E(s)),Not(A(s)),L(s))))
add(46,'ZS',hi(s)==C[0],E(s));add(47,'ZS',lo(s)==C[1],E(s))
add(48,'ZSV',buy(s,v),Not(E(v)));add(49,'ZSV',sell(s,v),Not(E(v)))
add(50,'ZSV',hi(v)==C[0],Not(sell(s,v)));add(51,'ZSV',lo(v)==C[1],Not(buy(s,v)))
at=And(j<M,X(j)==s)
add(52,'ZXijS',And(w,at),win(i,j+1)==E(s),{'窗口':at})
add(53,'ZXijY',And(w,w2),eqr(makecore(Z2(0),Z2(1),Z2(2)),C),{'原窗':w2,'后窗':w})
add(54,'ZXijYS',And(w,w2,at),And(N2==N+1,ALL(Implies(h<N,Z2(h)==Z(h)) for h in R),Z2(N)==s),{'原窗':And(w2,at),'后窗':And(w,at)})
add(55,'ZXijS',And(w,at),Not(win(i,j+1))==Or(A(s),L(s)),{'窗口':at})
add(56,'ZX',g.dest(),ANY(And(Or(h+1==stop,h==stop),h+1<M,Or(A(X(h+1)),L(X(h+1)))) for h in R))
add(57,'Xi',True,seed(X,i)==win(i,i+3),good=seed(X,i))
def makeeq(n,mode):
 rev=mode==0
 f=(lambda p:3-p) if rev else ((lambda p:p+1) if mode==1 else (lambda p:p*2))
 tr=lambda a:transform(a,f,rev)
 b=Reader(lambda h:tr(Z(h)),lambda h:tr(X(h)))
 p=n in (61,63,67,69,71)
 if n in (58,59):
  def mp(a):return (f(a[1]),f(a[0])) if rev else (f(a[0]),f(a[1]))
  return And(eqr(b.c,mp(C)),eqr(agg(b.c,b.cover),mp(hall)))
 if n in (60,66):return overlaps(b.c,bar(tr(s)))==E(s)
 if n in (61,62,67,68):return b.away(tr(s),p)==g.away(s,not p if rev else p)
 if n in (63,64,69,70):return b.evt(tr(s),tr(v),p)==g.evt(s,v,not p if rev else p)
 if n in (65,73):return b.dest()==g.dest()
 return b.third(p,k)==g.third(not p,k)
for n in range(58,74):
 emb=n in (58,60,61,62,63,64,65)
 keys='Z'+('' if n in (58,59) else ('X' if n in (65,73) else ('Xk' if n in (71,72) else ('SV' if n in (63,64,69,70) else 'S'))))
 add(n,keys+('F' if emb else ''),True,ALL(makeeq(n,m) for m in ([1,2] if emb else [0])),good=(g.dest() if 'X' in keys else True))

