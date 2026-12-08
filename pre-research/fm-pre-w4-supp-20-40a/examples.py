from fractions import Fraction as F
from itertools import product
from math import prod


def check(name, left, right):
    assert left == right, (name, left, right)
    print(f"{name}：{left}")


def dual(seg):
    d, lo, hi, src, op, cl = seg
    return not d, hi, lo, src, op, cl


def transform(z, fn):
    start, segs = z
    return start, [fn(seg) for seg in segs]


def price_map(seg, f):
    d, lo, hi, src, op, cl = seg
    return d, f(lo), f(hi), src, f(op), f(cl)


def core(segs, reversed_order=False):
    if reversed_order:
        return (min(seg[1] for seg in segs[:3]), max(seg[2] for seg in segs[:3]))
    return (max(seg[1] for seg in segs[:3]), min(seg[2] for seg in segs[:3]))


z = (4, [(True, F(1, 3), F(5, 2), (8, 9), F(1, 3), F(5, 2)),
         (False, F(1, 2), F(2), (10, 11), F(2), F(1, 2)),
         (True, F(-1), F(3, 2), (12, 13), F(-1), F(3, 2)),
         (False, F(1), F(3), (14, 15), F(3), F(1))])
assert core(z[1]) == (F(1, 2), F(3, 2))
assert max(z[1][3][1], F(1, 2)) <= min(z[1][3][2], F(3, 2))
mapping = lambda s: price_map(s, lambda x: 2*x + F(1, 3))
zmap = lambda center: transform(center, mapping)
zdual = lambda center: transform(center, dual)
check("中枢换价与对偶，完整字段", zdual(zmap(z)), zmap(zdual(z)))
check("换价后反序的核", core(zdual(zmap(z))[1], True), (F(10, 3), F(4, 3)))
check("二次对偶，完整字段", zdual(zdual(z)), z)


def q(N):
    return F(N-1, N+1)


def lag(N):
    return F(N-1, 2)


def init(seed, x, r):
    mode, value = seed
    if mode == "首值":
        return x
    if mode == "零时刻":
        return value
    return r*value + (1-r)*x


first = ("首值", F(0))
seeds = [first, ("零时刻", F(3, 2)), ("前态", F(-5, 3))]


def macd(periods, modes, xs):
    qf, qs, qg = map(q, periods)
    f, s = [init(seed, xs[0], r) for seed, r in zip(modes, (qf, qs))]
    g = init(modes[2], f-s, qg)
    out = [(f-s, g, 2*(f-s-g))]
    for x in xs[1:]:
        f, s = qf*f+(1-qf)*x, qs*s+(1-qs)*x
        g = qg*g+(1-qg)*(f-s)
        out.append((f-s, g, 2*(f-s-g)))
    return out


def kernel(periods, n):
    qf, qs, qg = map(q, periods)
    return 2*qg*(qs-qf)*sum(qf**i * qs**j * qg**(n-i-j)
                            for i in range(n+1) for j in range(n-i+1))


def mode(qg, r, t):
    return (1-qg)*sum(qg**j * r**(t-j) for j in range(t))


def boundary(periods, modes, xs, t):
    qf, qs, qg = map(q, periods)
    lf, ls, _ = map(lag, periods)
    f0, s0 = [init(seed, xs[0], r) for seed, r in zip(modes, (qf, qs))]
    slope = xs[min(t, 1)] - xs[0]
    af, ass = f0-xs[0]+lf*slope, s0-xs[0]+ls*slope
    ag = init(modes[2], f0-s0, qg) - slope*(ls-lf)
    return 2*(af*(qf**t-mode(qg, qf, t))-ass*(qs**t-mode(qg, qs, t))-ag*qg**t)


def convolution(periods, xs, t):
    return sum(kernel(periods,j)*(xs[t-j]-2*xs[t-j-1]+xs[t-j-2])
               for j in range(t-1))


def affine(periods, v, t):
    qf, qs, qg = map(q, periods)
    lf, ls, _ = map(lag, periods)
    dif = v*(ls*(1-qs**t)-lf*(1-qf**t))
    dea = v*((ls-lf)*(1-qg**t)-ls*mode(qg, qs, t)+lf*mode(qg, qf, t))
    return dif, dea, 2*(dif-dea)


p = (1, 3, 3)
standard = (12, 26, 9)
check("小周期核滞后零至三", [kernel(p,j) for j in range(4)],
      list(map(F, ["1/2", "1/2", "3/8", "1/4"])))
check("标准核零阶系数", kernel(standard,0), F(224,1755))
r0, r1, r2 = map(q, standard)
check("标准核的几何级数总质量", 2*r2*(r1-r0)/prod(1-r for r in (r0,r1,r2)), F(56))
assert 0 < 56-sum(kernel(standard,j) for j in range(120)) < F(1,50)
print("标准核前 120 项距 56 小于 1/50，且低于 56")
xs = list(map(F, [2, 4, 1, 5, 2, 9]))
params = [p, (2, 3, 2), (2, 5, 1), (2, 5, 4), standard]
for periods, modes in product(params, product(seeds, repeat=3)):
    for t, (_, _, hist) in enumerate(macd(periods, modes, xs)):
        assert hist == boundary(periods, modes, xs, t) + convolution(periods, xs, t)
mixed = (seeds[1], seeds[2], first)
check("混合播种 t=3：边界、卷积、倍柱",
      (boundary((2,5,4), mixed, xs, 3), convolution((2,5,4), xs, 3),
       macd((2,5,4), mixed, xs)[3][2]),
      (F(974,2025), F(-2,5), F(164,2025)))

for periods, (a,v) in product(params, [(F(3,2), F(-2,3)), (F(-5,7), F(4,9)), (F(0), F(0))]):
    line = [a+v*t for t in range(9)]
    for t, point in enumerate(macd(periods, [first]*3, line)):
        assert point == affine(periods, v, t)
check("匀速首值播种 (1,3,3)，a=3/2，v=−2/3，t=3",
      affine(p,F(-2,3),3), (F(-7,12), F(-11,24), F(-1,4)))
print("一般核 810 个逐时刻对拍，匀速暂态 135 个逐时刻对拍")


def price_for_bars(target):
    xs = [F(0)]
    for i, h in enumerate(target, 1):
        base = macd(p, [first]*3, xs+[F(0)])[-1][2]
        xs.append((h-base)/kernel(p,0))
    return xs


def run(step, lo, hi, join):
    allowed = (lambda u: 0 <= u) if join else (lambda u: 0 < u)
    return (lo < hi and all(map(allowed, step[lo:hi]))
            and any(u > 0 for u in step[lo:hi])
            and (lo == 0 or not allowed(step[lo-1]))
            and not allowed(step[hi]))


target = [1, 0, 1, -1, 0, -1, 1]
xs = price_for_bars(target)
points = macd(p, [first]*3, xs)
h = [pt[2] for pt in points[1:]]
check("柱组价格", xs, list(map(F, [0,2,2,F(9,2),3,4,F(5,2),5])))
check("柱组倍柱", h, target)
for join in [False, True]:
    for red in [True, False]:
        sign = 1 if red else -1
        hs = [sign*x for x in h]
        ds = [sign*pt[1] for pt in points]
        allowed = (lambda u: 0 <= u) if join else (lambda u: 0 < u)
        bounds = [(s,e) for s in range(len(h)) for e in range(s+1,len(h))
                  if run(hs,s,e,join)]
        pairwise = [(s,e) for s in range(len(h)) for e in range(s+1,len(h))
                    if all(allowed(ds[j]-ds[i]) for i in range(s,e) for j in range(i+1,e+1))
                    and ds[s] < ds[e] and (s==0 or not allowed(ds[s]-ds[s-1]))
                    and not allowed(ds[e+1]-ds[e])]
        check(f"柱组与 DEA 点窗，接平柱={join}，红={red}", bounds, pairwise)
        assert bounds

mixed_color = [1, 0, -1, 1]
ys = price_for_bars(mixed_color)
check("红绿之间的平柱见证", [pt[2] for pt in macd(p, [first]*3, ys)[1:]], mixed_color)
assert run(mixed_color, 0, 2, True)
assert run([-h for h in mixed_color], 1, 3, True)
print("红腿 [0,2] 与绿腿 [1,3] 共用时刻二的平柱")
check("信号周期一，DEA 上升而后继倍柱为零",
      macd((1,3,1), [first]*3, [F(0),F(2)])[1], (F(1), F(1), F(0)))

a = macd(p, [first]*3, list(map(F, [0, 0, 0, 0])))
b = macd(p, [first]*3, list(map(F, [0, 0, 1, 0])))
check("跨周期细路径时刻三的倍柱", (a[3][2], b[3][2]), (F(0), F(-1,2)))
def sums(xs):
    hs = [pt[2] for pt in macd(p,[first]*3,list(map(F,xs)))[1:]]
    return sum(max(F(0),h) for h in hs), sum(hs)
check("红柱和及带号和次序", (sums([0,2,0,-2]),sums([0,0,0,1])),
      ((F(1),F(-5,4)),(F(1,2),F(1,2))))
