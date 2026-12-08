from domain import *
# 两个状态始终各用其本身的整系数分母；不使用待验 DIF 上界计算左端。
q,r=Q(11,13),Q(25,27)
coef=r**9-q**9
sds=(F,('A',-31),('A',37),('P',-31),('P',37))
def run(old,recent,lo,R,extra=()):
    n=len(recent);x=old+recent;o=len(old);hi=lo+R
    assert all(lo<=y<=hi for y in recent)
    def dist(v):return max(0,lo-v,v-hi)
    delta=max([0]+[dist(v) for v in old])
    ds=sorted(set((-1,0,1,17,40,delta,delta+1,*extra)))
    factor=r**n-q**n
    bounds={z:coef*R+factor*z for z in ds}
    check(50,delta>=0)
    def within(seed,z):
        kind,v=seed
        return z>=0 and all(lo-z<=w<=hi+z for w in old) and (kind=='F' or (lo-z<=v<=hi+z and (kind=='P' or o>0)))
    check(51,within(F,delta))
    for j,z in enumerate(ds):
        if within(F,z):check(52,delta<=z)
        for u in ds[j:]:check(53,bounds[z]<=bounds[u])
    for seed in sds:
        key,v=seed
        def line(p,b):
            den=b
            num=(x[0] if key=='F' else v)*b if key!='P' else p*v+(b-p)*x[0]
            for w in x[1:]:
                num=p*num+(b-p)*w*den
                den*=b
            return Q(num,den)
        absdif=abs(line(11,13)-line(25,27))
        if seed==F:check(56,absdif<=bounds[delta])
        for z in ds:
            w=within(seed,z);bound=absdif<=bounds[z]
            if w:check(54,bound)
            check(55,(w and bound)==w)
for n,lo,R in product((9,10),(-2,1),(0,3)):
    for o in (0,1,2):
        for old in product((-23,lo,lo+R,29) if R else (-23,lo,29),repeat=o):
            for recent in product((lo,lo+R) if R else (lo,),repeat=n):
                run(old,recent,lo,R)
for i in range(256):
    n=rng.randint(9,32);o=rng.randint(0,8);lo=rng.randint(-11,13);R=rng.randint(0,15)
    run(tuple(rng.randint(-90,90) for _ in range(o)),tuple(rng.randint(lo,lo+R) for _ in range(n)),lo,R,(rng.randint(-5,80),))
dom='Z：旧长0至2，近期长9或10，双价带下沿、宽0或3，加256随机'
notes=['从0取旧价带距的最大值。','自动带距对首播可用，旧长零亦可。','所有旧价的最大越界量最紧。','δ 可为负，单调性不要求种子满足条件。','三播分开计算 DIF，只计满足前提者。','充要式含前提假例，包括旧长零的 atZero。','自动带距，不额外扣除首个样本。']
for i in range(50,57):
    ext={52:'，筛δ',53:'，遍历有序δ对',54:'×五播×δ，筛前提',55:'×五播×δ'}.get(i,'')
    row(i,dom+ext,'项3：'+notes[i-50])

