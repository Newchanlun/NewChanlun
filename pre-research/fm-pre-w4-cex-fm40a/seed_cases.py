from domain import *
checks=[(i,k) for i in (5,9,10,11,12,35) for k in (A,P)]
fail=Counter();total=Counter()
def check_alt(i,k,l,r):
    total[i,k]+=1
    if l!=r:fail[i,k]+=1
for k,a in product((A,P),alphas):
    for x in paths:
        y=ema(a,k,x)
        check_alt(5,k,x[0],y[0])
        for c in scalars:
            ya=ema(a,k,[z+c for z in x]);ym=ema(a,k,[c*z for z in x])
            for t in T:
                check_alt(10,k,ya[t],y[t]+c);check_alt(11,k,ym[t],c*y[t])
    for c in scalars:
        y=ema(a,k,[c]*8)
        for t in T:check_alt(9,k,y[t],c)
    for b,v in product(scalars,scalars):
        x=[b+v*t for t in T];y=ema(a,k,x)
        for t in T:check_alt(12,k,a*y[t],a*x[t]-v*(1-a)*(1-(1-a)**t))
for x,(f,l),g,sf,sl,sg in product(paths,combinations(N,2),N,seeds,seeds,(A,P)):
    d=init(alpha(f),sf,x[0])-init(alpha(l),sl,x[0])
    check_alt(35,sg,2*(d-init(alpha(g),sg,d)),0)
for i,k in checks:print(names[i-1],k,'失败数',fail[i,k],'检验数',total[i,k])

