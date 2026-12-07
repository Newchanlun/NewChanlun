#!/usr/bin/env python3
"""
R-5 修补步数增长与势能各分支实测脚本。
精确对应 formal_math/Chan/Defs/Base/{Kline,Fractal,Pen}.lean。
"""
import itertools
import random
import time
from dataclasses import dataclass
from typing import List, Optional, Tuple


@dataclass(frozen=True)
class Bar:
    lo: int
    hi: int


@dataclass(frozen=True)
class MergedBar:
    lo: int
    hi: int
    src_first: int
    src_last: int
    low_at: int
    high_at: int


@dataclass(frozen=True)
class LocalFractal:
    first: int
    left: MergedBar
    middle: MergedBar
    right: MergedBar
    kind: str  # 'top' or 'bottom'

    @property
    def center(self) -> int:
        return self.first + 1

    @property
    def extreme(self) -> int:
        return self.middle.hi if self.kind == 'top' else self.middle.lo

    @property
    def extreme_at(self) -> int:
        return self.middle.high_at if self.kind == 'top' else self.middle.low_at

    @property
    def range_lo(self) -> int:
        return min(self.left.lo, self.middle.lo, self.right.lo)

    @property
    def range_hi(self) -> int:
        return max(self.left.hi, self.middle.hi, self.right.hi)


@dataclass(frozen=True)
class PenRule:
    name: str
    min_merged: int
    min_raw: int
    disjoint: bool


RULES = [
    PenRule("oldPenRule", 4, 0, False),
    PenRule("newPenRule", 3, 3, False),
    PenRule("sixBarPenRule", 3, 4, False),
    PenRule("disjointNew", 3, 3, True),
]
TIES = ["preferEarlier", "preferLater"]


def has_inclusion(a_lo, a_hi, b_lo, b_hi) -> bool:
    return (a_lo <= b_lo and b_hi <= a_hi) or (b_lo <= a_lo and a_hi <= b_hi)


def kline_normalize(init_dir: str, bars: List[Bar]) -> List[MergedBar]:
    if not bars:
        return []
    done = []
    cur = MergedBar(bars[0].lo, bars[0].hi, 0, 0, 0, 0)
    d = init_dir
    for i in range(1, len(bars)):
        b = bars[i]
        nxt = MergedBar(b.lo, b.hi, i, i, i, i)
        if has_inclusion(cur.lo, cur.hi, b.lo, b.hi):
            if d == 'up':
                lo = max(cur.lo, nxt.lo)
                hi = max(cur.hi, nxt.hi)
                low_at = nxt.low_at if cur.lo < nxt.lo else cur.low_at
                high_at = nxt.high_at if cur.hi < nxt.hi else cur.high_at
            else:
                lo = min(cur.lo, nxt.lo)
                hi = min(cur.hi, nxt.hi)
                low_at = nxt.low_at if nxt.lo < cur.lo else cur.low_at
                high_at = nxt.high_at if nxt.hi < cur.hi else cur.high_at
            cur = MergedBar(lo, hi, min(cur.src_first, nxt.src_first), max(cur.src_last, nxt.src_last), low_at, high_at)
        else:
            d = 'up' if cur.hi < b.hi else 'down'
            done.append(cur)
            cur = nxt
    done.append(cur)
    return done


def strict_up(a_lo, a_hi, b_lo, b_hi) -> bool:
    return a_lo < b_lo and a_hi < b_hi


def classify_triple(a: MergedBar, b: MergedBar, c: MergedBar) -> Optional[str]:
    if strict_up(a.lo, a.hi, b.lo, b.hi):
        if strict_up(b.lo, b.hi, c.lo, c.hi):
            return 'rising'
        elif strict_up(c.lo, c.hi, b.lo, b.hi):
            return 'top'
        return None
    elif strict_up(b.lo, b.hi, a.lo, a.hi):
        if strict_up(c.lo, c.hi, b.lo, b.hi):
            return 'falling'
        elif strict_up(b.lo, b.hi, c.lo, c.hi):
            return 'bottom'
        return None
    return None


def scan_local_fractals(bars: List[MergedBar]) -> List[LocalFractal]:
    out = []
    for i in range(len(bars) - 2):
        k = classify_triple(bars[i], bars[i + 1], bars[i + 2])
        if k in ('top', 'bottom'):
            out.append(LocalFractal(i, bars[i], bars[i + 1], bars[i + 2], k))
    return out


def valid_pen_pair(r: PenRule, bars: List[MergedBar], a: LocalFractal, b: LocalFractal) -> bool:
    if a.kind == b.kind:
        return False
    if a.first + 3 > b.first:
        return False
    if a.center + r.min_merged > b.center:
        return False
    if a.extreme_at + 1 + r.min_raw > b.extreme_at:
        return False
    if a.kind == 'bottom':
        if not strict_up(a.middle.lo, a.middle.hi, b.middle.lo, b.middle.hi):
            return False
        if r.disjoint and not strict_up(a.range_lo, a.range_hi, b.range_lo, b.range_hi):
            return False
    else:
        if not strict_up(b.middle.lo, b.middle.hi, a.middle.lo, a.middle.hi):
            return False
        if r.disjoint and not strict_up(b.range_lo, b.range_hi, a.range_lo, a.range_hi):
            return False
    lo_b = min(a.extreme, b.extreme)
    hi_b = max(a.extreme, b.extreme)
    for k in bars[a.center:b.center + 1]:
        if not (lo_b <= k.lo and k.hi <= hi_b):
            return False
    return True


def better_extreme(x: LocalFractal, a: LocalFractal) -> bool:
    if x.kind != a.kind:
        return False
    return (a.extreme < x.extreme) if a.kind == 'top' else (x.extreme < a.extreme)


def equal_extreme(x: LocalFractal, a: LocalFractal) -> bool:
    return x.kind == a.kind and x.extreme == a.extreme


def prefer_pivot(tie: str, x: LocalFractal, a: LocalFractal) -> bool:
    if better_extreme(x, a):
        return True
    if equal_extreme(x, a):
        return (x.first < a.first) if tie == "preferEarlier" else (a.first < x.first)
    return False


def run_pen_repair_trace(bars: List[MergedBar], r: PenRule, tie: str):
    fs = scan_local_fractals(bars)
    n = len(fs)
    # precompute edge table by index
    edge_mat = [[valid_pen_pair(r, bars, fs[i], fs[j]) for j in range(n)] for i in range(n)]

    def edge(i, j):
        return edge_mat[i][j]

    # stack: list of clusters; cluster = [first, ...laterRev] where member = (idx, prefixRev)
    def link_pivot(prior, x):
        if prior is None:
            return (x, [])
        for (m, pref) in prior:
            if edge(m, x):
                return (x, [m] + pref)
        return None

    def rewind(x, st):
        if not st:
            return None
        p = st[0]
        rest = st[1:]
        if better_extreme(fs[x], fs[p[0][0]]):
            m = link_pivot(rest[0] if rest else None, x)
            if m is not None:
                return [[m]] + rest
            elif len(rest) >= 1:
                return rewind(x, rest[1:])
            else:
                return None
        return None

    stack = []
    for x in range(n):
        if not stack:
            stack = [[(x, [])]]
        else:
            a = stack[0]
            rest = stack[1:]
            if equal_extreme(fs[x], fs[a[0][0]]):
                m = link_pivot(rest[0] if rest else None, x)
                if m is not None:
                    stack = [[a[0], m] + a[1:]] + rest
            elif fs[x].kind == fs[a[0][0]].kind:
                rw = rewind(x, stack)
                if rw is not None:
                    stack = rw
            else:
                m = link_pivot(a, x)
                if m is not None:
                    stack = [[m]] + stack
                else:
                    rw = rewind(x, rest)
                    if rw is not None:
                        stack = rw

    init = list(reversed([stack[0][0][0]] + stack[0][0][1])) if stack else []

    def pen_repair(xs):
        # returns (new_xs, kind_of_step) or None
        for idx in range(len(xs)):
            a = xs[idx]
            prior = xs[idx - 1] if idx > 0 else None
            nxt = xs[idx + 1] if idx + 1 < len(xs) else None
            prefix = xs[:idx]
            rest = xs[idx + 1:]

            # prepend
            if prior is None:
                for cand in [a] + list(range(n)):
                    if equal_extreme(fs[cand], fs[a]) and (nxt is None or edge(cand, nxt)):
                        for u in range(n):
                            if edge(u, cand):
                                return (prefix + [u, cand] + rest, "prepend" + ("_swap" if cand != a else ""))
            # append
            if nxt is None:
                for cand in [a] + list(range(n)):
                    if equal_extreme(fs[cand], fs[a]) and (prior is None or edge(prior, cand)):
                        for v in range(n):
                            if edge(cand, v):
                                return (prefix + [cand, v], "append" + ("_swap" if cand != a else ""))
            # prefer replace
            for x in range(n):
                if prefer_pivot(tie, fs[x], fs[a]) and (prior is None or edge(prior, x)) and (nxt is None or edge(x, nxt)):
                    return (prefix + [x] + rest, "replace")
            # subdivide
            if nxt is not None:
                interior = [x for x in range(n) if fs[a].first < fs[x].first < fs[nxt].first]
                for x in interior:
                    if edge(a, x):
                        for y in interior:
                            if edge(x, y) and edge(y, nxt):
                                return (prefix + [a, x, y] + rest, "subdivide")
        return None

    cur = init
    steps = []
    budget = 2 * n * n + 1
    while True:
        res = pen_repair(cur)
        if res is None:
            break
        cur, kind = res
        steps.append(kind)
        if len(steps) > budget + 5:
            break
    return n, len(steps), steps, init, cur


def make_singletons(pairs):
    return [MergedBar(lo, hi, i, i, i, i) for i, (lo, hi) in enumerate(pairs)]


def make_fixed_width(seq, w=3):
    return [MergedBar(s, s + w, i, i, i, i) for i, s in enumerate(seq)]


def main():
    t0 = time.time()
    print("=== 1. Verify Exhaustive n<=6, 3-level singletons (all 6 intervals) ===")
    alpha3 = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
    total_runs = 0
    max_steps = 0
    max_ex = None
    for L in range(7):
        for w in itertools.product(alpha3, repeat=L):
            bs = make_singletons(w)
            for r in RULES:
                for t in TIES:
                    n, k, kinds, _, _ = run_pen_repair_trace(bs, r, t)
                    total_runs += 1
                    if k > max_steps:
                        max_steps = k
                        max_ex = (L, n, r.name, t, w, kinds)
    print(f"L=0..6 3-level: runs={total_runs}, max_steps={max_steps}, example={max_ex}")

    print("\n=== 2. Longer fixed-width inclusion-free exhaustive (L=7..13, 2 or 3 price levels) ===")
    # 2 levels {0, 1}: every alternating step is inclusion-free, wait: 2 levels only gives 0,1,0,1,... (only 2 sequences!).
    # Use 3 levels {0,1,2} with adjacent distinct (3 * 2^(L-1) sequences!)
    for L in [7, 8, 9, 10, 11, 12, 13]:
        runs = 0
        m_steps = 0
        m_n = 0
        m_ex = None
        # generate all length-L sequences over {0,1,2} with adjacent distinct
        seqs = [[0], [1], [2]]
        for _ in range(L - 1):
            nxt = []
            for s in seqs:
                last = s[-1]
                for v in (0, 1, 2):
                    if v != last:
                        nxt.append(s + [v])
            seqs = nxt
        for s in seqs:
            bs = make_fixed_width(s, 3)
            for r in RULES:
                for t in TIES:
                    n, k, kinds, _, _ = run_pen_repair_trace(bs, r, t)
                    runs += 1
                    m_n = max(m_n, n)
                    if k > m_steps:
                        m_steps = k
                        m_ex = (L, n, r.name, t, s, kinds)
        print(f"FixedWidth 3-level adj-distinct L={L}: seqs={len(seqs)}, runs={runs}, max_n={m_n}, max_steps={m_steps}, best={m_ex}")

    print("\n=== 3. Random raw bars (with inclusion -> klineNormalize) & general singletons ===")
    rng = random.Random(20261206)
    configs = [
        ("Raw+Norm L=14, P=4", 14, 4, True, 4000),
        ("Raw+Norm L=20, P=5", 20, 5, True, 4000),
        ("Raw+Norm L=30, P=6", 30, 6, True, 3000),
        ("Raw+Norm L=40, P=8", 40, 8, True, 2000),
        ("Raw+Norm L=60, P=10", 60, 10, True, 1500),
        ("FixedWidth L=14, P=4", 14, 4, False, 5000),
        ("FixedWidth L=20, P=5", 20, 5, False, 5000),
        ("FixedWidth L=30, P=4", 30, 4, False, 4000),
        ("FixedWidth L=50, P=5", 50, 5, False, 3000),
        ("FixedWidth L=80, P=6", 80, 6, False, 1500),
    ]
    kind_counts = {}
    for label, L, P_cnt, raw_mode, trials in configs:
        runs = 0
        m_steps = 0
        m_n = 0
        m_ex = None
        for _ in range(trials):
            if raw_mode:
                raw = []
                for _i in range(L):
                    a = rng.randrange(P_cnt)
                    b = rng.randrange(P_cnt)
                    raw.append(Bar(min(a, b), max(a, b)))
                for init_d in ('up', 'down'):
                    bs = kline_normalize(init_d, raw)
                    for r in RULES:
                        for t in TIES:
                            n, k, kinds, _, _ = run_pen_repair_trace(bs, r, t)
                            runs += 1
                            m_n = max(m_n, n)
                            for kd in kinds:
                                kind_counts[kd] = kind_counts.get(kd, 0) + 1
                            if k > m_steps:
                                m_steps = k
                                m_ex = (len(bs), n, r.name, t, init_d, [(b.lo, b.hi) for b in raw], kinds)
            else:
                s = [rng.randrange(P_cnt)]
                while len(s) < L:
                    v = rng.randrange(P_cnt)
                    if v != s[-1]:
                        s.append(v)
                bs = make_fixed_width(s, 3)
                for r in RULES:
                    for t in TIES:
                        n, k, kinds, _, _ = run_pen_repair_trace(bs, r, t)
                        runs += 1
                        m_n = max(m_n, n)
                        for kd in kinds:
                            kind_counts[kd] = kind_counts.get(kd, 0) + 1
                        if k > m_steps:
                            m_steps = k
                            m_ex = (L, n, r.name, t, s, kinds)
        print(f"{label}: runs={runs}, max_n={m_n}, max_steps={m_steps}")
        if m_ex:
            print(f"   best: len_merged={m_ex[0]}, n={m_ex[1]}, rule={m_ex[2]}, tie={m_ex[3]}, steps={m_ex[-1]}")
            if not raw_mode:
                print(f"   seq={m_ex[4]}")
            else:
                print(f"   init_dir={m_ex[4]}, raw={m_ex[5][:18]}...")
    print("Step kind counts:", kind_counts)

    print("\n=== 4. Targeted hill-climbing for maximum repair steps at fixed lengths ===")
    for L in [14, 24, 36, 48, 64]:
        best_k = -1
        best_info = None
        for r in RULES:
            for t in TIES:
                for restart in range(25):
                    P_cnt = rng.choice([3, 4, 5, 6])
                    s = [rng.randrange(P_cnt)]
                    while len(s) < L:
                        v = rng.randrange(P_cnt)
                        if v != s[-1]:
                            s.append(v)
                    bs = make_fixed_width(s, 3)
                    n, k, kinds, _, _ = run_pen_repair_trace(bs, r, t)
                    for _step in range(120):
                        idx = rng.randrange(L)
                        old = s[idx]
                        cands = [v for v in range(P_cnt) if v != old and (idx == 0 or v != s[idx - 1]) and (idx == L - 1 or v != s[idx + 1])]
                        if not cands:
                            continue
                        s[idx] = rng.choice(cands)
                        bs2 = make_fixed_width(s, 3)
                        n2, k2, kinds2, _, _ = run_pen_repair_trace(bs2, r, t)
                        if k2 >= k:
                            n, k, kinds = n2, k2, kinds2
                        else:
                            s[idx] = old
                    if k > best_k:
                        best_k = k
                        best_info = (L, n, r.name, t, list(s), list(kinds))
        print(f"HillClimb L={L}: max_steps={best_k}, n={best_info[1]}, rule={best_info[2]}, tie={best_info[3]}, kinds={best_info[5]}")
        print(f"   seq={best_info[4]}")

    print(f"\nElapsed: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
