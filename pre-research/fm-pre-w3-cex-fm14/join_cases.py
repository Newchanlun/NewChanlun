"""按实际为真的前件作等值连接；不把假前件算作有效见证。"""
import ast, itertools
from collections import defaultdict
from record import names,row
data=[]; small=defaultdict(set); sizes=defaultdict(int); direct={}
def key(e): return tuple(a<=b for a in e for b in e)
for line in open('enum.log'):
    if line.startswith('ROW'):
        _,n,c,b=line.split();assert b=='0';direct[n]=int(c)
    if line.startswith('DATA'):
        k,e,m,o=line[5:].split('|');e=ast.literal_eval(e)
        matrix=ast.literal_eval(m.replace('true','True').replace('false','False'))
        data.append((int(k),e,tuple(matrix),o.strip()=='true'))
    if line.startswith('SMALL'):
        n,e=line[6:].split('|');n=int(n);e=ast.literal_eval(e)
        assert len(e)==2*n
        small[n].add(key(e));sizes[n]+=1
N=len(data)
groups=defaultdict(list)
for i,(k,e,m,ov) in enumerate(data):
    assert key(e)==m
    groups[m].append(i)
row(names[21],N)
# 枚举全部有序对、建立真前件邻接表，反向查另一条边；索引包含价格域标签。
neighbors=[set() for _ in data]
for i,(_,x,xm,_) in enumerate(data):
    for j,(_,y,ym,_) in enumerate(data):
        if len(x)==len(y) and xm==ym:
            neighbors[i].add(j)
nc=sum(map(len,neighbors))
for i,ns in enumerate(neighbors):
    for j in ns: assert i in neighbors[j]
row(names[22],N*N,f' 对，真前件 {nc}')
# 真前件以中项 j 连接两条边。其余三元组至少一假前件。
tri=0
for i,ns in enumerate(neighbors):
    for j in ns:
        for k in neighbors[j]:
            tri+=1;assert k in ns
row(names[23],N**3,f' 个三元组，实查双真前件 {tri}')
for n in names[24:26]: row(n,direct[n])
pairs=[i for i,(_,x,_,_) in enumerate(data) if len(x)==4]
positive=0
for i in pairs:
    for j in neighbors[i]:
        assert data[i][-1]==data[j][-1]
        positive+=1
row(names[26],len(pairs)**2,f' 对，固定长 2，真前件 {positive}')
for i,ns in enumerate(neighbors):
    for j in ns: assert data[i][-1]==data[j][-1]
row(names[27],N*N,f' 对，真前件 {nc}')
for n in range(4):
    G={m for _,e,m,_ in data if len(e)==2*n}
    assert G <= small[n]
    print(n,'原域表',sum(len(e)==2*n for _,e,_,_ in data),'原域序型',len(G),'小格表',sizes[n],'小格序型',len(small[n]))
row(names[28],N,f' 个原输入，另查 {sum(sizes.values())} 个小格表；高阶谓词按序型覆盖精确消去')

