#!/usr/bin/env python3
import random
from dataclasses import dataclass
from typing import List, Optional, Tuple

@dataclass(frozen=True)
class Bar:
    lo: int
    hi: int

@dataclass(frozen=True)
class MergedBar:
    range: Bar
    lowAt: int
    highAt: int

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
        return self.middle.range.hi if self.kind == 'top' else self.middle.range.lo

    @property
    def extremeAt(self) -> int:
        return self.middle.highAt if self.kind == 'top' else self.middle.lowAt

    @property
    def range(self) -> Bar:
        lo = min(self.left.range.lo, self.middle.range.lo, self.right.range.lo)
        hi = max(self.left.range.hi, self.middle.range.hi, self.right.range.hi)
        return Bar(lo, hi)

@dataclass(frozen=True)
class PenRule:
    minMergedSpan: int
    minRawSpan: int
    requireDisjointFractal: bool

def strict_up(a: Bar, b: Bar) -> bool:
    return a.lo < b.lo and a.hi < b.hi

def strict_down(a: Bar, b: Bar) -> bool:
    return strict_up(b, a)

def contains(a: Bar, b: Bar) -> bool:
    return a.lo <= b.lo and b.hi <= a.hi

def has_inclusion(a: Bar, b: Bar) -> bool:
    return contains(a, b) or contains(b, a)

def is_inclusion_free(bars: List[MergedBar]) -> bool:
    return all(not has_inclusion(bars[i].range, bars[i+1].range) for i in range(len(bars) - 1))

def classify_triple(a: Bar, b: Bar, c: Bar) -> Optional[str]:
    if strict_up(a, b):
        if strict_up(b, c):
            return 'rising'
        elif strict_down(b, c):
            return 'top'
        else:
            return None
    elif strict_down(a, b):
        if strict_down(b, c):
            return 'falling'
        elif strict_up(b, c):
            return 'bottom'
        else:
            return None
    return None

def scan_local_fractals(bars: List[MergedBar]) -> List[LocalFractal]:
    res = []
    for i in range(len(bars) - 2):
        k = classify_triple(bars[i].range, bars[i+1].range, bars[i+2].range)
        if k in ('top', 'bottom'):
            res.append(LocalFractal(i, bars[i], bars[i+1], bars[i+2], k))
    return res

def valid_pen_pair(r: PenRule, bars: List[MergedBar], a: LocalFractal, b: LocalFractal) -> bool:
    if a.kind == b.kind:
        return False
    if not (a.first + 3 <= b.first):
        return False
    if not (a.center + r.minMergedSpan <= b.center):
        return False
    if not (a.extremeAt + 1 + r.minRawSpan <= b.extremeAt):
        return False
    if a.kind == 'bottom':
        if not strict_up(a.middle.range, b.middle.range):
            return False
    else:
        if not strict_up(b.middle.range, a.middle.range):
            return False
    if r.requireDisjointFractal:
        if a.kind == 'bottom':
            if not strict_up(a.range, b.range):
                return False
        else:
            if not strict_up(b.range, a.range):
                return False
    lo_e = min(a.extreme, b.extreme)
    hi_e = max(a.extreme, b.extreme)
    for k in bars[a.center : b.center + 1]:
        if not (lo_e <= k.range.lo and k.range.hi <= hi_e):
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
        return (x.first < a.first) if tie == 'earlier' else (a.first < x.first)
    return False

def pen_pivots(r: PenRule, bars: List[MergedBar], tie: str = 'earlier') -> List[LocalFractal]:
    all_p = scan_local_fractals(bars)
    cache = {}
    def edge(a: LocalFractal, b: LocalFractal) -> bool:
        key = (a.first, b.first)
        if key not in cache:
            cache[key] = valid_pen_pair(r, bars, a, b)
        return cache[key]

    # stack: list of (first_member, later_rev) where member is (f, prefix_rev)
    def link_pivot(prior, x):
        if prior is None:
            return (x, [])
        first_m, later_rev = prior
        for (m, pref) in [first_m] + later_rev:
            if edge(m, x):
                return (x, [m] + pref)
        return None

    def rewind_pivots(x, stack):
        if not stack:
            return None
        p = stack[0]
        rest = stack[1:]
        if better_extreme(x, p[0][0]):
            m = link_pivot(rest[0] if rest else None, x)
            if m is not None:
                return [(m, [])] + rest
            else:
                if rest:
                    return rewind_pivots(x, rest[1:])
                return None
        return None

    def step_pivots(stack, x):
        if not stack:
            return [((x, []), [])]
        a = stack[0]
        rest = stack[1:]
        if equal_extreme(x, a[0][0]):
            m = link_pivot(rest[0] if rest else None, x)
            if m is None:
                return stack
            return [(a[0], [m] + a[1])] + rest
        elif x.kind == a[0][0].kind:
            res = rewind_pivots(x, stack)
            return res if res is not None else stack
        else:
            m = link_pivot(a, x)
            if m is not None:
                return [(m, [])] + stack
            res = rewind_pivots(x, rest)
            return res if res is not None else stack

    stack = []
    for x in all_p:
        stack = step_pivots(stack, x)
    pivots = list(reversed([stack[0][0][0]] + stack[0][0][1])) if stack else []

    def pen_repair(prior, xs):
        if not xs:
            return None
        a = xs[0]
        rest = xs[1:]
        nxt = rest[0] if rest else None
        prepend = None
        if prior is None:
            for x in [a] + all_p:
                if equal_extreme(x, a) and (nxt is None or edge(x, nxt)):
                    for u in all_p:
                        if edge(u, x):
                            prepend = (u, x)
                            break
                    if prepend is not None:
                        break
        append = None
        if nxt is None:
            for x in [a] + all_p:
                if equal_extreme(x, a) and (prior is None or edge(prior, x)):
                    for v in all_p:
                        if edge(x, v):
                            append = (x, v)
                            break
                    if append is not None:
                        break
        if prepend is not None:
            return [prepend[0], prepend[1]] + rest
        if append is not None:
            return [append[0], append[1]]
        for x in all_p:
            if prefer_pivot(tie, x, a) and (prior is None or edge(prior, x)) and (nxt is None or edge(x, nxt)):
                return [x] + rest
        if nxt is not None:
            interior = [x for x in all_p if a.first < x.first < nxt.first]
            for x in interior:
                if edge(a, x):
                    for y in interior:
                        if edge(x, y) and edge(y, nxt):
                            return [a, x, y] + rest
        rec = pen_repair(a, rest)
        if rec is not None:
            return [a] + rec
        return None

    fuel = 2 * len(all_p) * len(all_p) + 1
    xs = pivots
    for _ in range(fuel):
        ys = pen_repair(None, xs)
        if ys is None:
            break
        xs = ys
    return xs

def pen_online_state(r: PenRule, bars: List[MergedBar], tie: str = 'earlier') -> Optional[Tuple[str, str]]:
    pivs = pen_pivots(r, bars, tie)
    if not pivs:
        return None
    f = pivs[-1]
    ahead = 'up' if f.kind == 'bottom' else 'down'
    back = 'down' if ahead == 'up' else 'up'
    after = bars[f.center + 1:]
    def beyond(d, p, b):
        return (p < b.range.hi) if d == 'up' else (b.range.lo < p)
    def tip(d, b):
        return b.range.hi if d == 'up' else b.range.lo
    d = back if any(beyond(back, f.extreme, b) for b in after) else ahead
    if not after:
        return (d, 'extending')
    last = after[-1]
    earlier = after[:-1]
    phase = 'extending' if all(beyond(d, tip(d, b), last) for b in earlier) else 'forming'
    return (d, phase)

def mk_point_bars(ps: List[int]) -> List[MergedBar]:
    return [MergedBar(Bar(v, v), i, i) for i, v in enumerate(ps)]

# Sanity check against 3 frozen witnesses
old_rule = PenRule(4, 0, False)
assert pen_online_state(old_rule, mk_point_bars([2, 1, 2])) == ('up', 'extending')
assert pen_online_state(old_rule, mk_point_bars([2, 1, 2, 0])) == ('down', 'extending')
assert pen_online_state(old_rule, mk_point_bars([0, 1, 0])) == ('down', 'extending')
assert pen_online_state(old_rule, mk_point_bars([0, 1, 0, 2])) == ('up', 'extending')
assert pen_online_state(old_rule, mk_point_bars([1, 0, 1, 2, 3, 4])) == ('up', 'extending')
assert pen_online_state(old_rule, mk_point_bars([1, 0, 1, 2, 3, 4, 3])) == ('down', 'extending')
print("Witnesses sanity-checked OK!")

def gen_inclusion_free(rng: random.Random, n: int, max_v: int, intervals: bool, wild_raw: bool) -> List[MergedBar]:
    bars = []
    for i in range(n):
        for _ in range(50):
            if intervals:
                a = rng.randint(0, max_v)
                b = rng.randint(a, min(max_v, a + 3))
            else:
                a = rng.randint(0, max_v)
                b = a
            bar = Bar(a, b)
            if not bars or not has_inclusion(bars[-1].range, bar):
                if wild_raw:
                    la = rng.randint(0, 20)
                    ha = rng.randint(0, 20)
                else:
                    la = i
                    ha = i
                bars.append(MergedBar(bar, la, ha))
                break
        else:
            break
    return bars

rules = [
    ("old", PenRule(4, 0, False)),
    ("new", PenRule(3, 3, False)),
    ("six", PenRule(3, 4, False)),
    ("disj_old", PenRule(4, 0, True)),
    ("disj_new", PenRule(3, 3, True)),
    ("zero", PenRule(0, 0, False)),
]

rng = random.Random(42)
counts = {}
hits = []

for trial in range(4000):
    intervals = (trial % 2 == 1)
    wild_raw = (trial % 4 == 3)
    max_v = rng.choice([4, 6, 8, 12])
    n = rng.randint(4, 22)
    bars = gen_inclusion_free(rng, n, max_v, intervals, wild_raw)
    if len(bars) < 4:
        continue
    rname, r = rng.choice(rules)
    tie = rng.choice(['earlier', 'later'])
    for k in range(3, len(bars)):
        pref = bars[:k]
        nxt = bars[:k+1]
        s = pen_online_state(r, pref, tie)
        if s is None:
            continue
        t = pen_online_state(r, nxt, tie)
        counts[(s, t)] = counts.get((s, t), 0) + 1
        if (s[0] == 'up' and t == ('down', 'forming')) or (s[0] == 'down' and t == ('up', 'forming')):
            p1 = pen_pivots(r, pref, tie)
            p2 = pen_pivots(r, nxt, tie)
            hits.append((rname, r, tie, intervals, wild_raw, s, t, pref, bars[k], [(x.first, x.kind, x.extreme) for x in p1], [(x.first, x.kind, x.extreme) for x in p2]))
            if len(hits) <= 5:
                print("COUNTEREXAMPLE FOUND!", rname, tie, "intervals=", intervals, "wild_raw=", wild_raw, s, "->", t)
                print("  bars:", [(b.range.lo, b.range.hi, b.lowAt, b.highAt) for b in nxt])
                print("  pivs before:", [(x.first, x.kind, x.extreme) for x in p1])
                print("  pivs after: ", [(x.first, x.kind, x.extreme) for x in p2])
            break

print("\nTransition counts:")
for k in sorted(counts.keys()):
    print(f"  {k[0]} -> {k[1]}: {counts[k]}")
print(f"Total counterexamples found: {len(hits)}")
