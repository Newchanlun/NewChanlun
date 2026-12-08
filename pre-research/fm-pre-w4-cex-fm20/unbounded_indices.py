from run_bounded import *
import bounded as b
def segment(a):
 return And(0<=lo(a),lo(a)<=en(a),en(a)<=hi(a),lo(a)<=ex(a),ex(a)<=hi(a),hi(a)<=3,0<=begin(a),begin(a)<=end(a))
def ctr(z,n,t):
 c=makecore(z(0),z(1),z(2))
 return And(within(n,3,CAP),0<=t,c[0]<=c[1],ALL(Implies(h<n,segment(z(h))) for h in R),ALL(Implies(h<n,overlaps(c,bar(z(h)))) for h in range(3,CAP)))
VARS.update({'Z':ctr(Z,N,T),'Y':ctr(Z2,N2,T2),'X':And(within(M,0,7),ALL(Implies(t<M,segment(X(t))) for t in R)), 'S':segment(s),'U':segment(u),'V':segment(v),**{a:q>=0 for a,q in zip('ijkK',[i,j,k,k2])}})
for n,(keys,h,q,_,__) in rows.items():
 r,_=solve(keys,h,Not(q))
 print(n,names[n-1],r,flush=True)
 assert r=='无解'
q=ANY(And(g.third(p,h),Or(h+1==stop,h==stop),h+1<M,g.away(X(h+1),p)) for p in [True,False] for h in R)
print('替换签名',solve('ZX',g.dest(),Not(q))[0],flush=True)
print('三段前提可去',solve('ZXd',g.shape(d,stop),Not(g.third(d,stop)==Not(g.shape(d,stop-1))))[0],flush=True)
