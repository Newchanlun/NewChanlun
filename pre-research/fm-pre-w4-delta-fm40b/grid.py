from collections import Counter
from fractions import Fraction as Q
from itertools import product
from typing import NamedTuple

class Leg(NamedTuple):
    direction: int
    start: int
    stop: int
    entry: Q
    exit: Q
    low: Q
    high: Q

prices = tuple(map(Q, (-1, 0, "3/2")))
durations = (1, 3)
modes = ("端点差", "正变差")
incoming = tuple(map(Q, (-2, 0, "1/2")))
SCALE = 6

def windows():
    options = list(product(durations, prices, prices))
    for n in (1, 2, 3):
        for side, fields, gaps in product(
            (1, -1), product(options, repeat=n), product((0, 1), repeat=n-1)
        ):
            legs, t = [], 2
            for i, (dt, p, q) in enumerate(fields):
                # 为部分样本有意加宽包络；方向与实际价差独立。
                pad = Q((i + (dt == 3)) % 2, 2)
                legs.append(Leg(side * (-1)**i, t, t+dt, p, q, min(p,q)-pad, max(p,q)+pad))
                if i < len(gaps):
                    t += dt+gaps[i]
            yield tuple(legs)

def validate(w):
    assert 1 <= len(w) <= 3
    for l in w:
        assert l.start < l.stop and l.low <= l.entry <= l.high and l.low <= l.exit <= l.high
    for a, b in zip(w, w[1:]):
        assert a.direction != b.direction and b.start-a.stop in (0, 1)

def samples(w, side):
    exact = [SCALE * side * (l.exit-l.entry) / (l.stop-l.start) for l in w]
    assert all(x.denominator == 1 for x in exact)
    return tuple(int(x) for x in exact)

def read(k, u, v):
    if k == "端点差":
        return v[-1]-u if v else 0
    return sum(max(y-x, 0) for x,y in zip((u,)+v, v))

def cut(f, u, v, i):
    return f(u, v) == f(u, v[:i]) + f(v[i-1], v[i:])

def compensated(u, v, s):
    return read("端点差", u, v)-sum(y-x for x,y in zip(s,v))

def field_search():
    count = Counter()
    stats = Counter()
    rejected = Counter()
    us = tuple(int(x*SCALE) for x in incoming)
    for w in windows():
        validate(w)
        n = len(w)
        stats["窗段数", n] += 1
        stats["异向净价"] += any(l.direction*(l.exit-l.entry)<0 for l in w)
        stats["不共端价"] += any(a.exit != b.entry for a,b in zip(w,w[1:]))
        stats["加宽包络"] += any(l.low < min(l.entry,l.exit) for l in w)
        stats["隔一格"] += any(b.start-a.stop==1 for a,b in zip(w,w[1:]))
        for side in (1,-1):
            v = samples(w,side)
            # s 在不同腿的值独立取两值，覆盖非恒定函数。
            for s in product((-9, 4), repeat=n):
                for u in us:
                    val = compensated(u,v,s)
                    for v0 in us:
                        count["compensated_profile 非局部等差"] += 1
                        assert val - compensated(v0,v,s) == v0-u
                        rejected["compensated",side,s] += val != compensated(v0,v,s)
                    for i in range(1,n):
                        count["compensated_profile 可加"] += 1
                        assert val == compensated(u,v[:i],s[:i])+compensated(v[i-1],v[i:],s[i:])
                if n == 1:
                    count["compensated_profile 单零"] += 1
                    assert compensated(s[0],v,s) == 0
            for k in modes:
                ins = lambda u, x: read(k,x[0],x[1:])
                inc = lambda u, x: read(k,u,x)
                rest = lambda u, x: read(k,0,x)
                sums = lambda u, x: sum(x)
                representative_tests = (None,) + us if n == 1 else (None,)
                for u in us:
                    count["incoming_at_first"] += 1
                    assert inc(v[0],v) == ins(u,v)
                    for u2 in us:
                        count["incoming_same_value_iff"] += 1
                        assert (inc(u,v)==inc(u2,v)) == (
                            u==u2 if k=="端点差" else max(v[0]-u,0)==max(v[0]-u2,0)
                        )
                        for name,f in (("inside",ins),("sumSingles",sums),("fixed_rest",rest)):
                            count[name+" 局部"] += 1
                            assert f(u,v)==f(u2,v)
                        rejected["incoming 非局部",k,side] += inc(u,v)!=inc(u2,v)
                    for i in range(1,n):
                        count["incoming_profile 可加"] += 1
                        count["sumSingles_profile 可加"] += 1
                        assert cut(inc,u,v,i) and cut(sums,u,v,i)
                        rejected["inside 不可加",k,side] += not cut(ins,u,v,i)
                        rejected["fixed_rest 不可加",k,side] += not cut(rest,u,v,i)
                    if n == 1:
                        count["inside_profile 单零"] += 1
                        count["incoming_profile 首速单零"] += 1
                        assert ins(u,v)==0 and inc(v[0],v)==0
                        rejected["incoming 非全来速单零",k,side] += inc(u,v)!=0
                for test in representative_tests:
                    if n==1:
                        u = 0 if test is None else test
                        rejected["sumSingles 非单零",side,test] += sums(u,v)!=0
                        rejected["fixed_rest 非单零",k,side,test] += rest(u,v)!=0
    print("字段网格")
    for key, n in stats.items():
        print(key, n)
    for key, n in count.items():
        print(key,n)
    assert all(n > 0 for n in rejected.values())
    for key, n in sorted(rejected.items(), key=lambda kv: repr(kv[0])):
        if key[0] != "compensated" or len(key[-1]) == 1:
            print("违反分量",key,n)
    print("补偿读数 非局部签名出现",len([k for k in rejected if k[0]=="compensated"]),"组")

def table_search():
    # 第二套样本不复用字段网格；为有限论域收纳切口所用的全部来速。
    lanes = (
        (1, (Leg(1,3,4,Q(-1),Q(1),Q(-2),Q(3)), Leg(-1,5,8,Q(1),Q(-1),Q(-2),Q(3))), (Q(-2,3),Q(0),Q(2)), (-1,0,1)),
        (-1, (Leg(-1,2,3,Q(0),Q(1,2),Q(-1),Q(2)), Leg(1,3,6,Q(1),Q(-1,2),Q(-1),Q(2)),
            Leg(-1,7,8,Q(-1),Q(-1,2),Q(-2),Q(1))), (Q(-1,2),Q(1,2)), (0,1)),
    )
    for side, w, U, codomain in lanes:
        validate(w)
        v = tuple(Q(x,SCALE) for x in samples(w, side))
        n = len(w)
        assert set(v) <= set(U)
        ranges = [(i,j) for i in range(n) for j in range(i+1,n+1)]
        index = {(u,i,j): k for k,(u,(i,j)) in enumerate(product(U,ranges))}
        local_pairs = [(index[u,i,j],index[U[0],i,j]) for u in U for i,j in ranges]
        cuts = [(index[u,i,j],index[u,i,k],index[v[k-1],k,j]) for u in U
                for i,j in ranges for k in range(i+1,j)]
        singleton_cells = [index[u,i,i+1] for u in U for i in range(n)]
        profiles = [tuple(index[u,i,i+1] for i,u in enumerate(s)) for s in product(U,repeat=n)]
        counts = Counter()
        for values in product(codomain, repeat=len(index)):
            counts["函数表"] += 1
            local = all(values[a]==values[b] for a,b in local_pairs)
            additive = all(values[a]==values[b]+values[c] for a,b,c in cuts)
            strong = not any(values[i] for i in singleton_cells)
            if additive and strong:
                counts["cutAdditive_all_singles_zero 合格"] += 1
                assert not any(values)
            for single_cells in [singleton_cells]+profiles:
                single_zero = not any(values[i] for i in single_cells)
                if local and additive and single_zero:
                    counts["endpoint_trilemma 合格"] += 1
                    assert not any(values)
                if local and single_cells is not singleton_cells:
                    counts["single_scopes_agree_on_local 合格"] += 1
                    assert single_zero == strong
        print("函数表用窗", v, "来速", U, "函数值", codomain, "连续子窗",len(ranges),
              "含来速切口",len(cuts),"单零口径",1+len(profiles))
        for key,n0 in counts.items():
            print(key,n0)

if __name__ == "__main__":
    table_search()
    field_search()
    print("未发现反例")
