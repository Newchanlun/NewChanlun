#!/usr/bin/env python3
import random
from dataclasses import dataclass

@dataclass(frozen=True)
class Bar:
    lo: int
    hi: int

@dataclass(frozen=True)
class MergedBar:
    lo: int
    hi: int
    s_first: int
    s_last: int
    low_at: int
    high_at: int

def contains(a, b):
    return a.lo <= b.lo and b.hi <= a.hi

def has_inclusion(a, b):
    return contains(a, b) or contains(b, a)

def strict_up(a, b):
    return a.lo < b.lo and a.hi < b.hi

def strict_down(a, b):
    return b.lo < a.lo and b.hi < a.hi

def merge_pair(d, a, b):
    sf = min(a.s_first, b.s_first)
    sl = max(a.s_last, b.s_last)
    if d == 'up':
        lo = max(a.lo, b.lo)
        hi = max(a.hi, b.hi)
        la = b.low_at if a.lo < b.lo else a.low_at
        ha = b.high_at if a.hi < b.hi else a.high_at
    else:
        lo = min(a.lo, b.lo)
        hi = min(a.hi, b.hi)
        la = b.low_at if b.lo < a.lo else a.low_at
        ha = b.high_at if b.hi < a.hi else a.high_at
    return MergedBar(lo, hi, sf, sl, la, ha)

def kline_normalize(init_dir, raw):
    if not raw:
        return []
    done = []
    a = MergedBar(raw[0].lo, raw[0].hi, 0, 0, 0, 0)
    d = init_dir
    for i in range(1, len(raw)):
        b = raw[i]
        nxt = MergedBar(b.lo, b.hi, i, i, i, i)
        if has_inclusion(a, b):
            a = merge_pair(d, a, nxt)
        else:
            d = 'up' if a.hi < b.hi else 'down'
            done.append(a)
            a = nxt
    done.append(a)
    return done

@dataclass(frozen=True)
class Fractal:
    first: int
    left: MergedBar
    middle: MergedBar
    right: MergedBar
    kind: str  # 'top' or 'bottom'

    @property
    def center(self):
        return self.first + 1

    @property
    def extreme(self):
        return self.middle.hi if self.kind == 'top' else self.middle.lo

    @property
    def extreme_at(self):
        return self.middle.high_at if self.kind == 'top' else self.middle.low_at

    @property
    def range_bar(self):
        return Bar(min(self.left.lo, self.middle.lo, self.right.lo),
                   max(self.left.hi, self.middle.hi, self.right.hi))

def scan_fractals(bars):
    res = []
    for i in range(len(bars) - 2):
        a, b, c = bars[i], bars[i+1], bars[i+2]
        if strict_up(a, b) and strict_down(b, c):
            res.append(Fractal(i, a, b, c, 'top'))
        elif strict_down(a, b) and strict_up(b, c):
            res.append(Fractal(i, a, b, c, 'bottom'))
    return res

def valid_pen_pair(rule, bars, a, b):
    min_m, min_r, disj = rule
    if a.kind == b.kind:
        return False
    if a.first + 3 > b.first:
        return False
    if a.center + min_m > b.center:
        return False
    if a.extreme_at + 1 + min_r > b.extreme_at:
        return False
    if a.kind == 'bottom':
        if not strict_up(a.middle, b.middle):
            return False
        if disj and not strict_up(a.range_bar, b.range_bar):
            return False
    else:
        if not strict_up(b.middle, a.middle):
            return False
        if disj and not strict_up(b.range_bar, a.range_bar):
            return False
    lo = min(a.extreme, b.extreme)
    hi = max(a.extreme, b.extreme)
    for k in bars[a.center:b.center+1]:
        if not (lo <= k.lo and k.hi <= hi):
            return False
    return True

def better_extreme(x, a):
    if x.kind != a.kind:
        return False
    return (a.extreme < x.extreme) if a.kind == 'top' else (x.extreme < a.extreme)

def equal_extreme(x, a):
    return x.kind == a.kind and x.extreme == a.extreme

def prefer_pivot(tie, x, a):
    if better_extreme(x, a):
        return True
    if equal_extreme(x, a):
        return (x.first < a.first) if tie == 'earlier' else (a.first < x.first)
    return False

def link_pivot(edge, prior, x):
    if prior is None:
        return (x, [])
    first, later_rev = prior
    for m, pref in [first] + later_rev:
        if edge(m, x):
            return (x, [m] + pref)
    return None

def rewind_pivots(edge, x, stack):
    if not stack:
        return None
    p, rest = stack[0], stack[1:]
    if better_extreme(x, p[0][0]):
        m = link_pivot(edge, rest[0] if rest else None, x)
        if m is not None:
            return [(m, [])] + rest
        if len(rest) >= 1:
            return rewind_pivots(edge, x, rest[1:])
        return None
    return None

def step_pivots(edge, stack, x):
    if not stack:
        return [((x, []), [])]
    a, rest = stack[0], stack[1:]
    if equal_extreme(x, a[0][0]):
        m = link_pivot(edge, rest[0] if rest else None, x)
        if m is None:
            return stack
        return [(a[0], [m] + a[1])] + rest
    elif x.kind == a[0][0].kind:
        res = rewind_pivots(edge, x, stack)
        return res if res is not None else stack
    else:
        m = link_pivot(edge, a, x)
        if m is not None:
            return [(m, [])] + stack
        res = rewind_pivots(edge, x, rest)
        return res if res is not None else stack

def pen_repair(tie, edge, all_pivots, xs):
    def go(prior, cur):
        if not cur:
            return None
        a, rest = cur[0], cur[1:]
        nxt = rest[0] if rest else None
        prepend = None
        if prior is None:
            for x in [a] + all_pivots:
                if equal_extreme(x, a) and (nxt is None or edge(x, nxt)):
                    for y in all_pivots:
                        if edge(y, x):
                            prepend = (y, x)
                            break
                    if prepend is not None:
                        break
        append = None
        if nxt is None:
            for x in [a] + all_pivots:
                if equal_extreme(x, a) and (prior is None or edge(prior, x)):
                    for y in all_pivots:
                        if edge(x, y):
                            append = (x, y)
                            break
                    if append is not None:
                        break
        if prepend is not None:
            return [prepend[0], prepend[1]] + rest
        if append is not None:
            return [append[0], append[1]]
        for x in all_pivots:
            if prefer_pivot(tie, x, a) and (prior is None or edge(prior, x)) and (nxt is None or edge(x, nxt)):
                return [x] + rest
        if nxt is not None:
            interior = [x for x in all_pivots if a.first < x.first < nxt.first]
            for x in interior:
                if edge(a, x):
                    for y in interior:
                        if edge(x, y) and edge(y, nxt):
                            return [a, x, y] + rest
        sub = go(a, rest)
        return ([a] + sub) if sub is not None else None
    return go(None, xs)

def pen_pivots_trace(rule, bars, tie):
    all_p = scan_fractals(bars)
    edge = lambda a, b: valid_pen_pair(rule, bars, a, b)
    stack = []
    for x in all_p:
        stack = step_pivots(edge, stack, x)
    if not stack:
        return [], [], []
    anchor = list(reversed([stack[0][0][0]] + stack[0][0][1]))
    xs = anchor
    trace = [xs]
    for _ in range(2 * len(all_p) ** 2 + 1):
        nxt = pen_repair(tie, edge, all_p, xs)
        if nxt is None:
            break
        xs = nxt
        trace.append(xs)
    return all_p, anchor, trace

def test_random():
    rules = [(3,3,False), (4,0,False), (3,4,False), (3,3,True), (4,0,True), (3,0,True), (3,0,False)]
    rng = random.Random(42)
    z_entered = 0
    z_left = 0
    prior_moved_left = 0
    no_earlier_eq_violated = 0
    tail_locality_violated = 0
    for trial in range(3000):
        n = rng.randint(10, 45)
        raw = []
        for _ in range(n):
            a = rng.randint(0, 6)
            b = rng.randint(0, 6)
            raw.append(Bar(min(a,b), max(a,b)))
        bs_full = kline_normalize(rng.choice(['up', 'down']), raw)
        if len(bs_full) < 6:
            continue
        bs_prev = bs_full[:-1]
        for rule in rules:
            for tie in ['earlier', 'later']:
                ap0, anc0, tr0 = pen_pivots_trace(rule, bs_prev, tie)
                ap1, anc1, tr1 = pen_pivots_trace(rule, bs_full, tie)
                if not tr0 or not tr1:
                    continue
                if len(ap1) == len(ap0):
                    continue
                z = ap1[-1]
                f = tr0[-1][-1]
                g = tr1[-1][-1]
                if g != f and g != z:
                    tail_locality_violated += 1
                    print("TAIL LOCALITY VIOLATED!", rule, tie, [x.center for x in tr0[-1]], [x.center for x in tr1[-1]], "z=", z.center)
                    print("raw=", raw)
                    return
                edge1 = lambda a, b: valid_pen_pair(rule, bs_full, a, b)
                saw_z = False
                for step_i, xs in enumerate(tr1):
                    if xs[-1] == z:
                        if not saw_z:
                            z_entered += 1
                            saw_z = True
                        prior = xs[-2] if len(xs) >= 2 else None
                        if step_i > 0 and tr1[step_i-1][-1] == z:
                            prev_prior = tr1[step_i-1][-2] if len(tr1[step_i-1]) >= 2 else None
                            if prior is not None and prev_prior is not None and prior.first < prev_prior.first:
                                prior_moved_left += 1
                        if tie == 'earlier':
                            for x in ap0:
                                if equal_extreme(x, z) and (prior is None or edge1(prior, x)):
                                    no_earlier_eq_violated += 1
                                    print("NoEarlierEqualTail(earlier) VIOLATED!", rule, tie, "step=", step_i)
                                    print("  prev trace:", [[u.center for u in t] for t in tr0])
                                    print("  curr trace:", [[u.center for u in t] for t in tr1])
                                    print("  z=", z.center, "x=", x.center, "prior=", prior.center if prior else None)
                                    return
                        else:
                            for x in ap0:
                                if equal_extreme(x, z) and (prior is None or edge1(prior, x)):
                                    if any(edge1(x, y) for y in ap0):
                                        no_earlier_eq_violated += 1
                                        print("NoAppendableEqualTail(later) VIOLATED!", rule, tie, "step=", step_i)
                                        print("  prev trace:", [[u.center for u in t] for t in tr0])
                                        print("  curr trace:", [[u.center for u in t] for t in tr1])
                                        print("  z=", z.center, "x=", x.center, "prior=", prior.center if prior else None)
                                        return
                    elif saw_z:
                        z_left += 1
                        print("Z LEFT TAIL!", rule, tie, "prev=", [u.center for u in tr0[-1]], "curr=", [u.center for u in tr1[-1]])
                        return
    print(f"Done 3000 trials: z_entered={z_entered}, z_left={z_left}, prior_moved_left={prior_moved_left}, no_earlier_eq_violated={no_earlier_eq_violated}, tail_locality_violated={tail_locality_violated}")

if __name__ == '__main__':
    test_random()
