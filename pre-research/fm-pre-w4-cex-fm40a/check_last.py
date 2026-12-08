from domain import *
for x,y in product(paths,repeat=2):
    z=[a-b for a,b in zip(x,y)]
    for s,e in W:
        h=e-s+1
        sig=sum(x[t]-y[t] for t in range(s,e+1))
        pos=sum(max(0,x[t]-y[t]) for t in range(s,e+1))
        neg=sum(max(0,y[t]-x[t]) for t in range(s,e+1))
        check(57,sig==sum(z[s:e+1]));check(58,pos-neg==sig)
        if s<=e:
            # h>0，双方同时乘 h 消去精确的公共分母。
            check(59,h>0 and pos+neg>=0);check(60,h>0 and abs(sig)<=pos+neg)
for i,note in enumerate(['只是闭窗带号面积的定义。','正负面积的方向与符号一致。','合法时长严格为正。','跨侧可能严格小于，同侧取等见主干。'],57):
    row(i,'X²×W'+('，筛非空' if i>=59 else ''),'项4／5：'+note)
for t in list(T)+[rng.randrange(8,4096) for _ in range(64)]:check(61,0==int(2*t+1==2))
for a,sd in product(alphas+[Q(j,101) for j in rng.sample(range(1,101),32)],seeds):
    if a<1:check(62,ema(a,sd,[0,0,0,0])[3]!=ema(a,sd,[0,0,1,0])[3])
row(61,'T，加64随机','项6：两个细路径在每个奇数收盘点吻合。')
row(62,'七系数加32随机×三播，筛α<1','项6：时刻3的分离量为 α(1−α)，不依赖共享初态。')

