from domain import *
# 价格乘公共分母。每一步除法都验余数为零；每个数字代表同一单位。
B=60**19
def up(n,old,new):
    v,r=divmod((n-1)*old+2*new,n+1)
    assert r==0
    return v
def z0(n,sd,x):
    k,z=sd
    return x if k=='F' else z*B if k=='A' else up(n,z*B,x)
def solo(n,sd,x):
    y=[z0(n,sd,x[0])]
    for v in x[1:]:y.append(up(n,y[-1],v))
    return y
def pref(xs,fn):
    a=[0]
    for x in xs:a.append(a[-1]+fn(x))
    return a
def win(a,s,e):return a[e+1]-a[s] if s<=e else 0
for orig in paths:
    x=[z*B for z in orig]
    lines={(n,sd):solo(n,sd,x) for n,sd in product(N,seeds)}
    for (f,l),k,sf,sl,sk in product(combinations(N,2),N,seeds,seeds,seeds):
        ff=lines[f,sf];ll=lines[l,sl];dif=[a-b for a,b in zip(ff,ll)]
        dea=solo(k,sk,dif)
        # 独立照 macdSeq 的三分量状态递推。
        F0,S0=z0(f,sf,x[0]),z0(l,sl,x[0])
        E=z0(k,sk,F0-S0);actual=[]
        for t in range(9):
            if t:
                F0=up(f,F0,x[t]);S0=up(l,S0,x[t]);E=up(k,E,F0-S0)
            actual.append((F0-S0,E,2*(F0-S0-E)))
        h=[p[2] for p in actual];dd=[0]+[dea[t]-dea[t-1] for t in range(1,9)]
        if sk==F:check(35,h[0]==0)
        for t in T:
            a,b,c=actual[t]
            check(30,a==dif[t]);check(31,b==dea[t]);check(32,c==2*(a-b))
            j=t+1
            check(33,2*actual[j][0]==(l-1)*(ll[j]-ll[t])-(f-1)*(ff[j]-ff[t]))
            check(34,h[j]==(k-1)*dd[j])
            if k>1:
                check(36,(h[j]>0)==(dd[j]>0));check(37,(h[j]<0)==(dd[j]<0))
            else:check(38,h[j]==0)
        ph=pref(h,lambda z:max(0,z));nh=pref(h,lambda z:max(0,-z))
        ah=pref(h,abs);sh=pref(h,lambda z:z)
        pd=pref(dd,lambda z:max(0,z));nd=pref(dd,lambda z:max(0,-z))
        for s,e in W:
            u=win(pd,s+1,e);v=win(nd,s+1,e)
            check(39,win(ph,s+1,e)==(k-1)*u);check(40,win(nh,s+1,e)==(k-1)*v)
            check(41,win(ah,s+1,e)==(k-1)*(u+v))
            check(42,win(sh,s+1,e)==(k-1)*(dea[e]-dea[s] if s<=e else 0))
notes=['状态机的 DIF 与两条独立 EMA 对拍。','DEA 与 DIF 的独立 EMA 对拍。','柱高约定包含倍数2。','慢线滞后增量减快线滞后增量。','后继柱与 DEA 增量同系数。','只约束信号播种，不约束快慢线播种。','严格正柱对应严格上行。','严格负柱对应严格下行。','信号周期1令后继柱为零。','红柱和对应上行变差。','绿柱深度和对应下行变差。','绝对柱和对应全变差。','带号柱和对应端点差。']
for i in range(30,43):
    row(i,'X×50组合法周期×27组播种×'+('W' if i>=39 else '零时刻，筛首播' if i==35 else 'T，筛周期' if i in [36,37,38] else 'T'),'项2／5：'+notes[i-30])

