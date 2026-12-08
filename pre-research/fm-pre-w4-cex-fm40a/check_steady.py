from domain import *
triples=[(*pair,k) for pair,k in product(combinations(N,2),N)]
def test(f,l,k,c,times,sig,doquad):
    fl,sl,gl=lag(f),lag(l),lag(k)
    x=[c*t for t in range(max(times)+1)]
    ff=ema(alpha(f),('P',-c-c*fl),x);ss=ema(alpha(l),('P',-c-c*sl),x)
    ds=[u-v for u,v in zip(ff,ss)]
    dea=ema(alpha(k),sig,ds)
    for t in times:check(43,ds[t]==c*(sl-fl))
    if not doquad:return
    st=lambda h:c+2*c*h+c*h*(1+2*h)
    x=[c*t*t for t in range(max(times)+1)]
    ff=ema(alpha(f),('P',st(fl)),x);ss=ema(alpha(l),('P',st(sl)),x)
    dif=[u-v for u,v in zip(ff,ss)]
    sg=st(fl)-st(sl)-gl*2*c*(sl-fl)
    dea=ema(alpha(k),('P',sg),dif)
    for t in times:check(44,2*(dif[t]-dea[t])==(k-1)*(l-f)*c)
    if (f,l,k) in [(1,2,1),(1,3,3),(2,5,4)] and c==1:
        print((f,l,k),'匀速前态',-1-fl,-1-sl,'DIF',ds[0],'二次前三态',st(fl),st(sl),sg,'柱',2*(dif[0]-dea[0]))
for (f,l,k),z,sg in product(triples,scalars+(1,),seeds):test(f,l,k,z,T,sg,sg==F)
for _ in range(64):
    f,l=sorted(rng.sample(range(1,31),2))
    test(f,l,rng.randint(1,30),Q(rng.randint(-13,13),rng.randint(1,7)),[rng.randint(0,18)],rng.choice(seeds),True)
row(43,'50周期×四斜率×三信号播种×T，加64随机','项5：线性路径的价格前态取负一时刻，信号播种不影响 DIF。')
row(44,'50周期×四二次系数×T，加64随机','项5：二次路径的三个前态都是负一时刻的定态值。')
check(45,(2*lag(9)*(lag(26)-lag(12)),lag(9)*(lag(26)-lag(12)),lag(26)-lag(12))==(56,28,7))
row(45,'固定常数','项5：56、28、7 各有对应的倍数约定。')
a,b=Q(11,13),Q(25,27)
K=lambda j:(1-a)*a**j-(1-b)*b**j
for j in range(9):check(46,K(j)>=0)
for j in list(range(9,257))+[rng.randint(257,2000) for _ in range(32)]:check(47,K(j)<=0)
check(48,b**9-a**9==sum(K(j) for j in range(9)))
check(49,b**9>a**9)
notes=['项3：滞后8仍为正。','项3：滞后9已转负。','项3：前九项望远镜和。','项3：标准正核质量严格为正。']
for i,dom in enumerate(['j=0至8','j=9至256，加32随机','固定九项','固定常数'],46):row(i,dom,notes[i-46])

