from domain import *
for n,seed in product(N,seeds):
    a=alpha(n);check(1,a==Q(2,n+1));check(2,1-a==Q(n-1,n+1))
row(1,'周期1至5×三播','项1：参数构造器的定义读回。')
row(2,'周期1至5×三播','项1：补系数等于衰减率。')
for x,a,seed in product(paths,alphas,seeds):
    y=ema(a,seed,x)
    if seed==F:check(5,x[0]-y[0]==0)
    if seed==P:check(6,a*(x[0]-y[0])==(1-a)*(y[0]-seed[1]))
    for t in T:
        dy=y[t+1]-y[t]
        check(3,a*(x[t+1]-y[t+1])==(1-a)*dy)
        if a in alphas[:5]:check(4,x[t+1]-y[t+1]==lag(2/a-1)*dy)
        check(7,y[t]==(1-a)**t*y[0]+a*sum((1-a)**i*x[t-i] for i in range(t)))
        for lo,hi in product((-24,-1,0,1),(-1,0,1,24)):
            if all(lo<=p<=hi for p in [y[0],*x[1:t+1]]):check(8,lo<=y[t]<=hi)
    if seed==F:
        for c in scalars:
            ya=ema(a,seed,[v+c for v in x]);ym=ema(a,seed,[v*c for v in x])
            for t in T:
                check(10,ya[t]==y[t]+c);check(11,ym[t]==c*y[t])
for a,c in product(alphas,scalars):
    y=ema(a,F,[c]*8)
    for t in T:check(9,y[t]==c)
for a,b,v in product(alphas,scalars,scalars):
    x=[b+v*t for t in T];y=ema(a,F,x);ys=ema(a,('P',b-v/a),x)
    for t in T:
        check(12,a*y[t]==a*x[t]-v*(1-a)*(1-(1-a)**t))
        check(13,a*ys[t]==a*x[t]-v*(1-a))
notes=['项1：后继步与播种无关。','项1：周期1时残差和滞后系数同为零。','项1：首价播种消除初始残差。','项1：前态播种须用入窗前状态。','项5：卷积从时刻1计价，初值另列。','项1辅助：只约束初始均线与后继价格。','项1辅助：常价在首值播种下保持。','项1辅助：固定首值播种与平移可交换。','项1辅助：固定首值播种与缩放可交换。','项5：首值播种的单条 EMA 暂态。','项5：把前态选在仿射特解上，无暂态。']
domains=['X×七系数×三播×T','X×五周期×三播×T','X×七系数×首播','X×七系数×前态播','X×七系数×三播×T','同前×16组带端点，筛前提','七系数×三常数×T','X×七系数×三常数×T','X×七系数×三常数×T','七系数×三截距×三斜率×T','同前，前态按签名计算']
for i in range(3,14):row(i,domains[i-3],notes[i-3])

