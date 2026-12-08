from domain import *
def pos(l):return sum(max(0,y) for y in l)
def neg(l):return sum(max(0,-y) for y in l)
for x in paths:
    diff=[0]+[x[t]-x[t-1] for t in range(1,9)]
    for s,e in W:
        v=x[s:e+1]; pv=pos(v);nv=neg(v)
        check(14,pv>=0);check(15,nv>=0);check(16,pv-nv==sum(v));check(17,pv+nv==sum(map(abs,v)))
        dx=[x[t+1]-x[t] for t in range(s,e)]
        u,d=pos(dx),neg(dx);h=x[e]-x[s] if s<=e else 0
        check(19,u>=0);check(20,d>=0);check(22,u-d==h);check(23,abs(h)<=u+d);check(24,h<=u)
        if all(z>=0 for z in dx):check(25,u==h and d==0)
        inc=diff[s+1:e+1]
        check(26,u==pos(inc));check(27,d==neg(inc));check(28,u+d==sum(map(abs,inc)));check(29,h==sum(inc))
        for m in T:
            if s<=m+1 and m<=e:check(18,sum(x[s:m+1])+sum(x[m+1:e+1])==sum(v))
            if s<=m<=e:check(21,pos(diff[s+1:m+1])+pos(diff[m+1:e+1])==u)
notes=['红柱非负。','绿柱按深度记为非负。','正部减负部等于带号和。','正部加负部等于绝对值和。','拼接点归左窗，允许左窗空。','上行增量非负。','下行增量按绝对值记。','切点两边不重复计算同一增量。','望远镜求和，倒窗两侧为零。','三角不等式含单点窗。','端点净涨幅不超过正变差。','单调前提可实现，允许持平。','柱窗左端比点窗晚一根。','负向增量保持同一索引。','绝对柱和是全变差。','带号增量和是端点差。']
for i in range(14,30):
    row(i,'X×W'+('×M，筛前提' if i in (18,21) else '，筛单调' if i==25 else ''),'项2：'+notes[i-14])

