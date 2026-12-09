#!/usr/bin/env python3
"""
FM-41 (#2718) 陈述起草前的有界穷举与小模型实算核验脚本。
逐字镜像 formal_math/Chan/Defs/Dynamics/{Potential,ForceSpec,Divergence}.lean
与 Chan/Defs/Level/TrendType.lean 的关键定义，在有界域上检查候选命题有无反例。
"""
from fractions import Fraction
from itertools import product

# --- 基本辅助函数 ---
def ahead(side, x, y):
    return (y < x) if side == "up" else (x < y)

def edge(side, bar):
    lo, hi = bar
    return hi if side == "up" else lo

def orient_value(side, x):
    return x if side == "up" else -x

def read_samples(kind, first, rest):
    if kind == "endpointDiff":
        last = rest[-1] if rest else first
        return last - first
    else:  # posVar
        prev = first
        acc = Fraction(0)
        for x in rest:
            if x - prev > 0:
                acc += x - prev
            prev = x
        return acc

def eval_force(w_e, w_l, pot, reading, endpoint, h, side, leg):
    w = w_e if leg == "earlier" else w_l
    first, last = w
    if last >= len(h):
        return None
    sub = h[first : last + 1]
    pts = [orient_value(side, pot(h[: first + i], x)) for i, x in enumerate(sub)]
    if not pts:
        return None
    if endpoint == "interiorOnly":
        return read_samples(reading, pts[0], pts[1:])
    elif endpoint == "fromRest":
        return read_samples(reading, Fraction(0), pts)
    else:  # withPredecessor
        if first == 0:
            return None
        prev = first - 1
        if prev >= len(h):
            return None
        v_prev = orient_value(side, pot(h[:prev], h[prev]))
        return read_samples(reading, v_prev, pts)

def bounds(h, w):
    first, last = w
    if last >= len(h):
        return None
    xs = h[first : last + 1]
    if not xs:
        return None
    return (min(xs), max(xs))

def extremum(side, b):
    return b[1] if side == "up" else b[0]

def makes_new_extreme(h, side, a, c):
    ba = bounds(h, a)
    bc = bounds(h, c)
    if ba is None or bc is None:
        return False
    return ahead(side, extremum(side, bc), extremum(side, ba))

def gap_up(a, b):
    return a[1] < b[0]

def gap_down(a, b):
    return b[1] < a[0]

def trend_side(side, hulls):
    if len(hulls) < 2:
        return False
    pairs = list(zip(hulls, hulls[1:]))
    if side == "up":
        return all(gap_up(a, b) for a, b in pairs)
    else:
        return all(gap_down(a, b) for a, b in pairs)

def classify_trend(hulls):
    if len(hulls) == 0:
        return None
    if len(hulls) == 1:
        return "consolidation"
    pairs = list(zip(hulls, hulls[1:]))
    if all(gap_up(a, b) for a, b in pairs):
        return "uptrend"
    elif all(gap_down(a, b) for a, b in pairs):
        return "downtrend"
    else:
        return None

def trend_kind(side):
    return "uptrend" if side == "up" else "downtrend"

# === 实验 1：evalForce 前缀因果性穷举 ===
def test_eval_force_causal():
    pots = [
        ("price", lambda past, x: x),
        ("past_sum_plus_x", lambda past, x: sum(past, Fraction(0)) + x),
        ("past_len_weighted", lambda past, x: Fraction(len(past)) * x - (past[-1] if past else Fraction(0))),
    ]
    checked = 0
    failures = 0
    # 枚举短列表长度 0..5，值域 {0, 1, 2}
    vals = [Fraction(0), Fraction(1), Fraction(2)]
    spans = [(a, b) for a in range(4) for b in range(a, 4)]
    windows = [(w1, w2) for w1 in spans for w2 in spans if w1[1] <= w2[0]]
    # 对每个 window，枚举前缀长度 m = w2[1] + 1，取各种前缀和两种不同尾段（含长度不足 m 的情况）
    for w1, w2 in windows:
        m = w2[1] + 1
        # 情况 A：长度不足 m，h1 == h2 == prefix
        for L in range(m):
            for seq in product(vals[:2], repeat=L):
                h1 = list(seq)
                h2 = list(seq)
                assert h1[:m] == h2[:m]
                for _, pot in pots:
                    for reading in ("endpointDiff", "posVar"):
                        for ep in ("interiorOnly", "withPredecessor", "fromRest"):
                            for side in ("up", "down"):
                                for leg in ("earlier", "later"):
                                    checked += 1
                                    r1 = eval_force(w1, w2, pot, reading, ep, h1, side, leg)
                                    r2 = eval_force(w1, w2, pot, reading, ep, h2, side, leg)
                                    if r1 != r2:
                                        failures += 1
        # 情况 B：长度 >= m，同前缀、不同后缀
        sample_prefixes = [list(seq) for seq in list(product(vals[:2], repeat=m))[:6]]
        tails = [[], [Fraction(0)], [Fraction(2), Fraction(1)]]
        for pre in sample_prefixes:
            for t1 in tails:
                for t2 in tails:
                    h1 = pre + t1
                    h2 = pre + t2
                    assert h1[:m] == h2[:m]
                    for _, pot in pots:
                        for reading in ("endpointDiff", "posVar"):
                            for ep in ("interiorOnly", "withPredecessor", "fromRest"):
                                for side in ("up", "down"):
                                    for leg in ("earlier", "later"):
                                        checked += 1
                                        r1 = eval_force(w1, w2, pot, reading, ep, h1, side, leg)
                                        r2 = eval_force(w1, w2, pot, reading, ep, h2, side, leg)
                                        if r1 != r2:
                                            failures += 1
    print(f"[EXP 1] evalForce_causal: checked={checked}, failures={failures}")
    assert failures == 0

# === 实验 2：trendSide 与 classifyTrend 对齐穷举 ===
def test_trend_side_classify():
    bars = [(lo, hi) for lo in range(4) for hi in range(lo, 4)]
    checked = 0
    failures = 0
    for k in range(4):
        for hulls in product(bars, repeat=k):
            for side in ("up", "down"):
                checked += 1
                lhs = trend_side(side, list(hulls))
                rhs = (classify_trend(list(hulls)) == trend_kind(side))
                if lhs != rhs:
                    failures += 1
                    print("MISMATCH:", hulls, side, lhs, rhs)
    print(f"[EXP 2] trendSide_eq_classifyTrend: checked={checked}, failures={failures}")
    assert failures == 0

# === 实验 3：创新高与力度独立四组合（同一窗、同一配方） ===
def test_four_combos():
    w_e = (0, 1)
    w_l = (2, 3)
    pot = lambda past, x: x
    cases = {
        (True, True):   [Fraction(0), Fraction(10), Fraction(8), Fraction(12)],  # newHi: 12>10, force: 4<10
        (True, False):  [Fraction(0), Fraction(5),  Fraction(4), Fraction(12)],  # newHi: 12>5,  force: 8>=5
        (False, True):  [Fraction(0), Fraction(10), Fraction(5), Fraction(9)],   # newHi: 9<=10, force: 4<10
        (False, False): [Fraction(0), Fraction(10), Fraction(-2), Fraction(10)], # newHi: 10<=10, force: 12>=10
    }
    for expected, h in cases.items():
        mne = makes_new_extreme(h, "up", w_e, w_l)
        fe = eval_force(w_e, w_l, pot, "endpointDiff", "interiorOnly", h, "up", "earlier")
        fl = eval_force(w_e, w_l, pot, "endpointDiff", "interiorOnly", h, "up", "later")
        fw_strict = (fl < fe)
        fw_nonstrict = (fl <= fe)
        print(f"[EXP 3] combo {expected}: h={[int(x) for x in h]}, MNE={mne}, fe={fe}, fl={fl}, strict={fw_strict}, nonStrict={fw_nonstrict}")
        assert (mne, fw_strict) == expected
        assert (mne, fw_nonstrict) == expected

# === 实验 4：四种极值参照集读法 16 个向量可达性穷举 ===
def test_extreme_ref_vectors():
    def c1(ts, h, side, we, wl, cov):
        return makes_new_extreme(h, side, we, wl)
    def c2(ts, h, side, we, wl, cov):
        return makes_new_extreme(h, side, (we[0], wl[0]), wl)
    def c3(ts, h, side, we, wl, cov):
        ok = makes_new_extreme(h, side, we, wl)
        if cov is not None:
            ok = ok and makes_new_extreme(h, side, cov, wl)
        return ok
    def c4(ts, h, side, we, wl, cov):
        return makes_new_extreme(h, side, (min(ts, we[0]), wl[0]), wl)

    seen = {}
    # 枚举长度为 6 的代表样本与窗口
    we, wl = (2, 3), (4, 5)
    for ts in (0, 2):
        for cov in ((0, 3), (1, 4), (3, 4), None):
            for seq in product(range(4), repeat=6):
                h = [Fraction(x) for x in seq]
                v = (c1(ts, h, "up", we, wl, cov), c2(ts, h, "up", we, wl, cov),
                     c3(ts, h, "up", we, wl, cov), c4(ts, h, "up", we, wl, cov))
                if v not in seen:
                    seen[v] = (ts, cov, list(seq))
    print(f"[EXP 4] reachable ExtremeRef vectors ({len(seen)}):")
    for v in sorted(seen):
        bits = "".join("1" if b else "0" for b in v)
        print(f"  {bits}: ts={seen[v][0]}, cov={seen[v][1]}, h={seen[v][2]}")
    # 验证逻辑约束：C3->C1, C2->C1, C4->C2，正好应只有 7 个向量
    expected_vecs = {(0,0,0,0),(1,0,0,0),(1,0,1,0),(1,1,0,0),(1,1,0,1),(1,1,1,0),(1,1,1,1)}
    got_vecs = {tuple(int(b) for b in v) for v in seen}
    assert got_vecs == expected_vecs, f"got {got_vecs} != {expected_vecs}"

# === 实验 5：非退化多点序列的 endpointDiff vs posVar 与速度对比 ===
def test_nondegenerate_multibar():
    # 设计一段多点序列，每段含中间点且有内部折返
    # seg0(up, [0,2]): 0 -> 1 -> 4
    # seg1(down, [2,4]): 4 -> 3 -> 2
    # seg2(up, [4,6]): 2 -> 4 -> 5   -- C1 = [0,3): core [2, 4]
    # seg3(up, [6,10]): 5 -> 9 -> 7 -> 11 -> 15 (b 段：端差 10, posVar = 4 + 0 + 4 + 4 = 12, 跨度 4 格, 平均斜率 10/4=2.5)
    # seg4(down, [10,12]): 15 -> 13 -> 12
    # seg5(up, [12,14]): 12 -> 14 -> 16
    # seg6(down, [14,16]): 16 -> 15 -> 13  -- C2 = [4,7): core [13, 15], gapUp: C1.hull=[0,5] < C2.hull=[12,16]
    # opened c 段 [16,20]: 13 -> 16 -> 14 -> 17 -> 19 (端差 6, posVar = 3 + 0 + 3 + 2 = 8, 跨度 4 格, 斜率 6/4=1.5)
    # 等等！让 seg0..2 成为 C1，seg3 为连接段 b，seg4..6 成为 C2，opened 为 c！
    # 注意 C1 要严格交替：seg0(up: 0->4), seg1(down: 4->2), seg2(up: 2->5) -> core=[2,4], hull=[0,5]
    # 但 seg3 如果是 up (5->15)，seg2 也是 up，不交替也没关系（DivFrame 不要求交替），不过最好让它严格交替！
    # 严格交替法：
    # seg0(down, [0,2]): 4 -> 3 -> 1
    # seg1(up, [2,4]): 1 -> 2 -> 5
    # seg2(down, [4,6]): 5 -> 4 -> 2   -> C1 = [0,3): core=[2,4], hull=[1,5]
    # seg3(up, [6,10]): 2 -> 7 -> 5 -> 10 -> 14 (b 段：端差 12, posVar = 5 + 0 + 5 + 4 = 14, 跨度 4, 斜率 3)
    # seg4(down, [10,12]): 14 -> 13 -> 11
    # seg5(up, [12,14]): 11 -> 13 -> 16
    # seg6(down, [14,16]): 16 -> 14 -> 12 -> C2 = [4,7): core=[12,14], hull=[11,16], C1.hull.hi=5 < 11=C2.hull.lo!
    # opened c 段 [16,20]: 12 -> 15 -> 13 -> 17 -> 18 (c 段：端差 6 < 12, posVar = 3 + 0 + 4 + 1 = 8 < 14, 新高 18 > 14, 现价 18 > 14=C2.core.hi, 跨度 4, 斜率 6/4=1.5 < 3!)
    h = [Fraction(x) for x in [4, 3, 1, 2, 5, 4, 2, 7, 5, 10, 14, 13, 11, 13, 16, 14, 12, 15, 13, 17, 18]]
    wb, wc = (6, 10), (16, 20)
    pot = lambda past, x: x
    ep_b = eval_force(wb, wc, pot, "endpointDiff", "interiorOnly", h, "up", "earlier")
    ep_c = eval_force(wb, wc, pot, "endpointDiff", "interiorOnly", h, "up", "later")
    pv_b = eval_force(wb, wc, pot, "posVar", "interiorOnly", h, "up", "earlier")
    pv_c = eval_force(wb, wc, pot, "posVar", "interiorOnly", h, "up", "later")
    print(f"[EXP 5] nondegenerate multibars: len={len(h)}, ep=({ep_b},{ep_c}), posVar=({pv_b},{pv_c}), MNE={makes_new_extreme(h,'up',wb,wc)}")
    assert ep_b != pv_b and ep_c != pv_c
    assert ep_c < ep_b and pv_c < pv_b and makes_new_extreme(h, "up", wb, wc)

if __name__ == "__main__":
    test_eval_force_causal()
    test_trend_side_classify()
    test_four_combos()
    test_extreme_ref_vectors()
    test_nondegenerate_multibar()
    print("ALL PYTHON CHECKS PASSED")
