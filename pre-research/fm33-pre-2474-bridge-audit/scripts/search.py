"""独立取笔模型。分型由同一根表内的中心下标标识，保留真实极值原始位置。"""
from itertools import product
from collections import namedtuple, Counter
from functools import lru_cache
from random import Random
from pathlib import Path
B=namedtuple('B','lo hi il ih')
F=namedtuple('F','c top ext at win')
def strict(a,b): return a[0]<b[0] and a[1]<b[1]
def merged(raw,mode):
    out=[]
    up=mode=='上'
    for i,(lo,hi) in enumerate(raw):
        b=B(lo,hi,i,i)
        if out and mode!='直':
            a=out[-1]
            if not strict(a,b) and not strict(b,a):
                f=max if up else min
                l,h=f(a.lo,lo),f(a.hi,hi)
                out[-1]=B(l,h,a.il if l==a.lo else i,a.ih if h==a.hi else i)
                continue
            up=strict(a,b)
        out.append(b)
    return out
def pivots(bs):
    fs=[]
    for c in range(1,len(bs)-1):
        a,b,d=bs[c-1:c+2]
        top=strict(a,b) and strict(d,b)
        if top or (strict(b,a) and strict(b,d)):
            fs.append(F(c,top,b.hi if top else b.lo,b.ih if top else b.il,(min(a.lo,b.lo,d.lo),max(a.hi,b.hi,d.hi))))
    return fs
def rules(): return [(4,0,0),(3,3,0),(3,4,0),(3,3,1),(4,0,1)]
def edgefun(bs,rule):
    span,rs,dis=rule
    @lru_cache(None)
    def edge(x,y):
        if x.top==y.top or x.c+max(3,span)>y.c or x.at+1+rs>y.at: return False
        low,high=(y,x) if x.top else (x,y)
        return (strict(bs[low.c],bs[high.c]) and (not dis or strict(low.win,high.win))
                and all(low.ext<=z.lo and z.hi<=high.ext for z in bs[x.c:y.c+1]))
    return edge
def better(x,a): return x.top==a.top and (x.ext>a.ext if a.top else x.ext<a.ext)
def equal(x,a): return (x.top,x.ext)==(a.top,a.ext)
def seed(fs,edge):
    # 栈从老到新；簇由首成员以及从晚到早的其它成员组成，每个成员保存正序完整前缀。
    stack=[]
    def link(cl,x):
        if not cl: return (x,)
        return next((chain+(x,) for chain in cl if edge(chain[-1],x)),None)
    for x in fs:
        if not stack: stack=[[(x,)]]; continue
        a=stack[-1][0][-1]; k=len(stack)-1
        if equal(x,a):
            seq=link(stack[k-1] if k else [],x)
            if seq: stack[k].insert(1,seq)
            continue
        if x.top!=a.top:
            seq=link(stack[k],x)
            if seq: stack.append([seq]); continue
            k-=1
        while k>=0 and better(x,stack[k][0][-1]):
            seq=link(stack[k-1] if k else [],x)
            if seq: stack[k:]=[[seq]]; break
            k-=2
    return list(stack[-1][0]) if stack else []
def repair(chain,fs,edge,late):
    # 从左向右找第一处可改的位置；在这里用数组切片直接实现前邻和后邻。
    for i,a in enumerate(chain):
        prev=chain[i-1] if i else None
        nxt=chain[i+1] if i+1<len(chain) else None
        left=lambda x: prev is None or edge(prev,x)
        right=lambda x: nxt is None or edge(x,nxt)
        if prev is None:
            for x in [a]+fs:
                if equal(x,a) and right(x):
                    t=next((z for z in fs if edge(z,x)),None)
                    if t: return [t,x]+chain[1:]
        if nxt is None:
            for x in [a]+fs:
                if equal(x,a) and left(x):
                    t=next((z for z in fs if edge(x,z)),None)
                    if t: return chain[:i]+[x,t]
        for x in fs:
            prefer=better(x,a) or (equal(x,a) and (x.c>a.c if late else x.c<a.c))
            if prefer and left(x) and right(x): return chain[:i]+[x]+chain[i+1:]
        if nxt:
            inside=[z for z in fs if a.c<z.c<nxt.c]
            for x in inside:
                if edge(a,x):
                    y=next((z for z in inside if edge(x,z) and edge(z,nxt)),None)
                    if y: return chain[:i+1]+[x,y]+chain[i+1:]
    return None
def parse(fs,edge,late,init):
    chain=init
    for _ in range(2*len(fs)**2+1):
        n=repair(chain,fs,edge,late)
        if n is None: break
        chain=n
    ps=[]
    for x,y in zip(chain,chain[1:]):
        if x.top==y.top or x.c+3>y.c: break
        ps.append((x,y))
    return ps
def failures(ps):
    linked=all(p[1]==q[0] for p,q in zip(ps,ps[1:]))
    geo=True
    for x,y in ps:
        up=not x.top
        lo=min(x.ext,y.ext); hi=max(x.ext,y.ext)
        for d in (True,False):
            if up!=d and ((hi,lo) if d else (lo,hi))!=(x.ext,y.ext): geo=False
    return not linked,not geo
def sig(ps):
    return [(x.c-1,y.c-1,x.ext,y.ext,x.at,y.at) for x,y in ps]
def point(v): return [(x,x) for x in v]
def cases():
    # 短域穷举；嵌入段间五步的折线让严格间距和多笔相邻都能非空触发。
    for s in product(range(3),repeat=8): yield '点列穷举',point(s)
    for s in product([(0,2),(1,1),(2,3)],repeat=6): yield '区间穷举',list(s)
    for xs in product((0,1,2),repeat=5):
        prices=[5*xs[0]+1]+[5*x+(y-x)*i for x,y in zip(xs,xs[1:]) for i in range(5)]+[5*xs[-1],5*xs[-1]-1]
        yield '折线穷举',point(prices)
    rng=Random(247413)
    for _ in range(500):
        intervals=[]
        for _ in range(rng.randint(12,36)):
            lo=rng.randint(-4,7); intervals.append((lo,lo+rng.randint(0,4)))
        yield '区间抽样',intervals
    for v in [[1,0,1,2,3,4,3],[1,0,1,2,3,4,3,5,4],[1,0,1,2,3,4,3,4,3],[5,4,3,2,1,0,1,2,3,4,5,4,3,2,1,0,1]]:
        yield '定向边界',point(v)
    yield '定向边界',[(2,4),(3,3)]+point([1,2,3,4,5,4])
def sweep():
    stats={}; picked={}; rows=[]
    for family,raw in cases():
        for mode in ('上','下','直'):
            bs=merged(raw,mode); fs=pivots(bs)
            for rid,rule in enumerate(rules()):
                e=edgefun(bs,rule); init=seed(fs,e)
                for late in (False,True):
                    ps=parse(fs,e,late,init)
                    a,b=failures(ps)
                    k=(family,mode)
                    v=stats.setdefault(k,[0]*6)
                    for j,n in enumerate([1,bool(ps),len(ps)>=2,len(ps),a,b]): v[j]+=n
                    if a or b: raise AssertionError((family,mode,raw,rid,late,sig(ps)))
                    # 每个模式/规则/策略留一个真正多笔例，另留含包含、等价及改写边界。
                    if family in ('折线穷举','区间抽样') and len(ps)>=2:
                        key=(family,mode,rid,late)
                        if key not in picked: picked[key]=(raw,mode,rid,late,sig(ps))
                    if family=='定向边界' and rid in (0,4) and mode!='直':
                        rows.append((raw,mode,rid,late,sig(ps)))
        if family=='定向边界': print('边界输入',raw,flush=True)
    print('分组 初向 运行 非空 至少两笔 总笔数 共端失败 几何失败')
    for k,v in stats.items(): print(*k,*v)
    print('合计',*[sum(v[j] for v in stats.values()) for j in range(6)])
    import json
    records=list(picked.values())+rows
    Path('build/samples.json').write_text(json.dumps(records,ensure_ascii=False))
    print('内核对拍用例',len(records))
if __name__=='__main__': sweep()
