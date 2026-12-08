from fractions import Fraction as Q
from itertools import product, combinations

POTS = ("price", "unitSpeed", "clip")
KINDS = ("endpointDiff", "posVar")
ENDS = ("interiorOnly", "withPredecessor", "fromRest")
RECIPES = tuple(product(POTS, KINDS, ENDS))
W = tuple((i, j) for i in range(4) for j in range(i, 4))

def calc(recipe, h, s, w):
    p, k, e = recipe
    i, j = w
    if j >= len(h) or e == "withPredecessor" and i == 0:
        return None
    vals = {"price": lambda t: h[t],
            "unitSpeed": lambda t: h[t] - h[t-1] if t else 0,
            "clip": lambda t: max(h[t], 0)}
    xs = [s * vals[p](t) for t in range(i, j + 1)]
    if e == "withPredecessor":
        xs.insert(0, s * vals[p](i-1))
    elif e == "fromRest":
        xs.insert(0, 0)
    return xs[-1] - xs[0] if k == "endpointDiff" else pos(xs)

def pos(xs):
    return sum(max(0, y-x) for x,y in zip(xs, xs[1:]))

HX = tuple(h for n in range(5) for h in product(range(-2, 3), repeat=n))
SAMPLES = tuple(product(HX, (1,-1), W))
def shift(h, b): return tuple(x+b for x in h)
def aff(h, a, b): return tuple(a*x+b for x in h)
def mirror(h): return tuple(-x for x in h)
def mul(a, x): return None if x is None else a*x

FAIL = {}
print("样本组数", len(SAMPLES), "平移常量", (-1,1), "正仿射参数", ((1,-1),(1,1),(2,-1),(2,0),(2,1)))
for r in RECIPES:
    bad = [None, None, None]
    for h,s,w in SAMPLES:
        v = calc(r,h,s,w)
        for b in (-1,1):
            vb = calc(r,shift(h,b),s,w)
            if bad[0] is None and v != vb:
                bad[0] = (h,s,w,b,v,vb)
        for a,b in ((1,-1),(1,1),(2,-1),(2,0),(2,1)):
            vb = calc(r,aff(h,a,b),s,w)
            if bad[1] is None and mul(a,v) != vb:
                bad[1] = (h,s,w,a,b,v,vb)
        vb = calc(r,mirror(h),-s,w)
        if bad[2] is None and v != vb:
            bad[2] = (h,s,w,v,vb)
    FAIL[r] = bad
    print(r, bad)

# 允许区别 none，另单独搜索双方均有读数的区分样本。
for defined in (False, True):
    todo = set(combinations(range(len(RECIPES)), 2))
    rows = set()
    vlist = [(sample, [calc(r,*sample) for r in RECIPES]) for sample in SAMPLES]
    while todo:
        def diff(vs, pair):
            i,j = pair
            return vs[i] != vs[j] and (not defined or vs[i] is not None and vs[j] is not None)
        sample, vs = max(vlist, key=lambda row: sum(diff(row[1],p) for p in todo))
        covered = {p for p in todo if diff(vs,p)}
        if not covered:
            break
        todo -= covered
        rows.add(sample)
        print("分离输入", defined, sample, vs, "本行新增对数", len(covered))
    print("未分离配方对", defined, [(RECIPES[i],RECIPES[j]) for i,j in sorted(todo)])

print("票面单点", [calc(("price","endpointDiff","fromRest"),(x,),1,(0,0)) for x in (1,2)])
print("三种结构参考及两读法", [calc(r,(0,5,4,6),1,(2,3)) for r in RECIPES if r[0]=="unitSpeed"])
for e in (Q(1,1000),Q(1,100),Q(1,10),Q(1,2),Q(1),Q(2),Q(5)):
    v = (5,-e,1+e)
    print("回吐", e, "末速/正变差", v[-1], pos((0,*v)), "与合并差", v[-1]-2, pos((0,*v))-2)
for speeds in ((-1,2),(-2,3),(-3,5)):
    p0,p1 = speeds
    print("同号分片", speeds, "前驱", -2*p0, "窗内增量", p1-p0,
          "带前驱增量", (3*p0,p1-p0), "正变差", pos(speeds),pos((-2*p0,*speeds)))
for h in ((0,2,4,Q(11,2)),(0,2,4,6)):
    f = lambda x: x + max(x-3,0)
    hu = tuple(map(f,h))
    r = ("price","endpointDiff","interiorOnly")
    print("换价", h, hu, "比较",
          [(calc(r,x,1,(0,1)),calc(r,x,1,(2,3))) for x in (h,hu)])
def hinge(x):
    return x + max(x-3,0)

bins = ((0,2),(4,6))
def touch(x, interval):
    return interval[0] <= x <= interval[1]
def gap(xs):
    return xs[0][1] < xs[1][0]
as_mapped = tuple(tuple(map(hinge, z)) for z in bins)
print("触核和趋势方向", bins, as_mapped,
      [touch(2,bins[0]),touch(3,bins[0]),gap(bins)],
      [touch(hinge(2),as_mapped[0]),touch(hinge(3),as_mapped[0]),gap(as_mapped)])
print("锚定匹配", bins[0] == bins[1], as_mapped[0] == as_mapped[1])
hs = (0,2,4,3,6,9)
for name, h in (("原价",hs),("平移",shift(hs,1)),("正仿射",aff(hs,2,1)),("镜像",mirror(hs))):
    xs = [Q(h[j]-h[i],j-i) for (i,j) in ((0,2),(2,3),(3,5))]
    if name == "镜像":
        xs = [-v for v in xs]
    p, x, y = xs
    print("非单位历时结构", name, xs, (y-x,y-p,y,pos((x,y)),pos((p,x,y)),pos((0,x,y))))
for v in ((1,2,1),(1,1,3),(2,3,4),(2,1,3),(0,2,5),(2,3,8)):
    print("删去同号条件", v, "增量", (v[1]-v[0],v[2]-v[1]), "带前驱", pos(v), "窗内", pos(v[1:]))
