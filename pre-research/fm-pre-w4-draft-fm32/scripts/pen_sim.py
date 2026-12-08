#!/usr/bin/env python3
"""Exact Python mirror of Chan.Defs.Base.{Kline,Fractal,Pen} for FM-32 pre-research."""
from dataclasses import dataclass
from typing import List, Optional, Tuple

@dataclass(frozen=True)
class Bar:
    lo: int
    hi: int

    def contains(self, other: "Bar") -> bool:
        return self.lo <= other.lo and other.hi <= self.hi

    def strict_up(self, other: "Bar") -> bool:
        return self.lo < other.lo and self.hi < other.hi

    def strict_down(self, other: "Bar") -> bool:
        return other.strict_up(self)

def has_inclusion(a: Bar, b: Bar) -> bool:
    return a.contains(b) or b.contains(a)

def hull_interval(b: Bar, others: List[Bar]) -> Bar:
    lo, hi = b.lo, b.hi
    for o in others:
        lo = min(lo, o.lo)
        hi = max(hi, o.hi)
    return Bar(lo, hi)

@dataclass(frozen=True)
class Span:
    first: int
    last: int

    def join(self, other: "Span") -> "Span":
        return Span(min(self.first, other.first), max(self.last, other.last))

@dataclass(frozen=True)
class MergedBar:
    range: Bar
    source: Span
    lowAt: int
    highAt: int

    @staticmethod
    def singleton(b: Bar, i: int) -> "MergedBar":
        return MergedBar(b, Span(i, i), i, i)

def merge_pair(direction: str, a: MergedBar, b: MergedBar) -> MergedBar:
    if direction == "up":
        r = Bar(max(a.range.lo, b.range.lo), max(a.range.hi, b.range.hi))
        low_at = b.lowAt if a.range.lo < b.range.lo else a.lowAt
        high_at = b.highAt if a.range.hi < b.range.hi else a.highAt
        return MergedBar(r, a.source.join(b.source), low_at, high_at)
    else:
        r = Bar(min(a.range.lo, b.range.lo), min(a.range.hi, b.range.hi))
        low_at = b.lowAt if b.range.lo < a.range.lo else a.lowAt
        high_at = b.highAt if b.range.hi < a.range.hi else a.highAt
        return MergedBar(r, a.source.join(b.source), low_at, high_at)

def kline_normalize(initial_dir: str, xs: List[Bar]) -> List[MergedBar]:
    if not xs:
        return []
    done_rev: List[MergedBar] = []
    a = MergedBar.singleton(xs[0], 0)
    d = initial_dir
    for i, b in enumerate(xs[1:], start=1):
        nxt = MergedBar.singleton(b, i)
        if has_inclusion(a.range, b):
            a = merge_pair(d, a, nxt)
        else:
            d = "up" if a.range.hi < b.hi else "down"
            done_rev.append(a)
            a = nxt
    done_rev.append(a)
    return done_rev

def is_inclusion_free(bars: List[MergedBar]) -> bool:
    for i in range(len(bars) - 1):
        if has_inclusion(bars[i].range, bars[i + 1].range):
            return False
    return True

def classify_triple(a: Bar, b: Bar, c: Bar) -> Optional[str]:
    if a.strict_up(b):
        if b.strict_up(c):
            return "rising"
        elif b.strict_down(c):
            return "top"
        else:
            return None
    elif a.strict_down(b):
        if b.strict_down(c):
            return "falling"
        elif b.strict_up(c):
            return "bottom"
        else:
            return None
    else:
        return None

@dataclass(frozen=True)
class LocalFractal:
    first: int
    left: MergedBar
    middle: MergedBar
    right: MergedBar
    kind: str  # "top" or "bottom"

    @property
    def center(self) -> int:
        return self.first + 1

    @property
    def range(self) -> Bar:
        return hull_interval(self.middle.range, [self.left.range, self.right.range])

    @property
    def extreme(self) -> int:
        return self.middle.range.hi if self.kind == "top" else self.middle.range.lo

    @property
    def extremeAt(self) -> int:
        return self.middle.highAt if self.kind == "top" else self.middle.lowAt

    @property
    def edge(self) -> int:
        return self.range.lo if self.kind == "top" else self.range.hi

def scan_local_fractals(bars: List[MergedBar]) -> List[LocalFractal]:
    out = []
    for i in range(len(bars) - 2):
        k = classify_triple(bars[i].range, bars[i + 1].range, bars[i + 2].range)
        if k in ("top", "bottom"):
            out.append(LocalFractal(i, bars[i], bars[i + 1], bars[i + 2], k))
    return out

@dataclass(frozen=True)
class PenRule:
    minMergedSpan: int
    minRawSpan: int
    requireDisjointFractal: bool = False

OLD_RULE = PenRule(4, 0, False)
NEW_RULE = PenRule(3, 3, False)
SIX_RULE = PenRule(3, 4, False)

def valid_pen_pair(r: PenRule, bars: List[MergedBar], a: LocalFractal, b: LocalFractal) -> bool:
    if a.kind == b.kind:
        return False
    if not (a.first + 3 <= b.first):
        return False
    if not (a.center + r.minMergedSpan <= b.center):
        return False
    if not (a.extremeAt + 1 + r.minRawSpan <= b.extremeAt):
        return False
    if a.kind == "bottom":
        if not a.middle.range.strict_up(b.middle.range):
            return False
        if r.requireDisjointFractal and not a.range.strict_up(b.range):
            return False
    else:
        if not b.middle.range.strict_up(a.middle.range):
            return False
        if r.requireDisjointFractal and not b.range.strict_up(a.range):
            return False
    lo = min(a.extreme, b.extreme)
    hi = max(a.extreme, b.extreme)
    for k in bars[a.center : b.center + 1]:
        if not (lo <= k.range.lo and k.range.hi <= hi):
            return False
    return True

def better_extreme(x: LocalFractal, a: LocalFractal) -> bool:
    if x.kind != a.kind:
        return False
    return a.extreme < x.extreme if a.kind == "top" else x.extreme < a.extreme

def equal_extreme(x: LocalFractal, a: LocalFractal) -> bool:
    return x.kind == a.kind and x.extreme == a.extreme

def prefer_pivot(tie: str, x: LocalFractal, a: LocalFractal) -> bool:
    if better_extreme(x, a):
        return True
    if equal_extreme(x, a):
        return x.first < a.first if tie == "earlier" else a.first < x.first
    return False

def pen_pivots(r: PenRule, bars: List[MergedBar], tie: str = "earlier") -> List[LocalFractal]:
    all_pivots = scan_local_fractals(bars)
    edge_cache = {}
    def edge(a: LocalFractal, b: LocalFractal) -> bool:
        key = (a.first, b.first)
        if key not in edge_cache:
            edge_cache[key] = valid_pen_pair(r, bars, a, b)
        return edge_cache[key]

    def link_pivot(prior, x):
        if prior is None:
            return (x, [])
        first_m, later_rev = prior
        for m, pref_rev in [first_m] + later_rev:
            if edge(m, x):
                return (x, [m] + pref_rev)
        return None

    def rewind_pivots(x, stack):
        if not stack:
            return None
        p, *rest = stack
        if better_extreme(x, p[0][0]):
            m = link_pivot(rest[0] if rest else None, x)
            if m is not None:
                return [(m, [])] + rest
            if len(rest) >= 1:
                return rewind_pivots(x, rest[1:])
            return None
        return None

    def step_pivots(stack, x):
        if not stack:
            return [((x, []), [])]
        a, *rest = stack
        if equal_extreme(x, a[0][0]):
            m = link_pivot(rest[0] if rest else None, x)
            if m is None:
                return stack
            return [(a[0], [m] + a[1])] + rest
        elif x.kind == a[0][0].kind:
            rw = rewind_pivots(x, stack)
            return rw if rw is not None else stack
        else:
            m = link_pivot(a, x)
            if m is not None:
                return [(m, [])] + stack
            rw = rewind_pivots(x, rest)
            return rw if rw is not None else stack

    stack = []
    for x in all_pivots:
        stack = step_pivots(stack, x)
    pivots = list(reversed([stack[0][0][0]] + stack[0][0][1])) if stack else []

    def pen_repair(prior, xs):
        if not xs:
            return None
        a, *rest = xs
        nxt = rest[0] if rest else None
        prepend = None
        if prior is None:
            for x in [a] + all_pivots:
                if equal_extreme(x, a) and (nxt is None or edge(x, nxt)):
                    for u in all_pivots:
                        if edge(u, x):
                            prepend = (u, x)
                            break
                    if prepend is not None:
                        break
        append = None
        if nxt is None:
            for x in [a] + all_pivots:
                if equal_extreme(x, a) and (prior is None or edge(prior, x)):
                    for v in all_pivots:
                        if edge(x, v):
                            append = (x, v)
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
            b = nxt
            interior = [x for x in all_pivots if a.first < x.first < b.first]
            for x in interior:
                if edge(a, x):
                    for y in interior:
                        if edge(x, y) and edge(y, b):
                            return [a, x, y] + rest
        sub = pen_repair(a, rest)
        if sub is not None:
            return [a] + sub
        return None

    fuel = 2 * len(all_pivots) ** 2 + 1
    xs = pivots
    for _ in range(fuel):
        ys = pen_repair(None, xs)
        if ys is None:
            return xs
        xs = ys
    return xs

def parse_pens(r: PenRule, bars: List[MergedBar], tie: str = "earlier") -> List[Tuple[LocalFractal, LocalFractal]]:
    ps = pen_pivots(r, bars, tie)
    out = []
    for i in range(len(ps) - 1):
        a, b = ps[i], ps[i + 1]
        if a.kind != b.kind and a.first + 3 <= b.first:
            out.append((a, b))
        else:
            break
    return out

def pen_choices_saturated(r: PenRule, bars: List[MergedBar], all_pivots: List[LocalFractal], xs: List[LocalFractal]) -> bool:
    def edge(a, b):
        return valid_pen_pair(r, bars, a, b)
    for idx, a in enumerate(xs):
        prior = xs[idx - 1] if idx > 0 else None
        nxt = xs[idx + 1] if idx + 1 < len(xs) else None
        twin = lambda x: x.kind == a.kind and x.extreme == a.extreme
        can_ext = False
        if prior is None:
            if any(twin(x) and (nxt is None or edge(x, nxt)) and any(edge(u, x) for u in all_pivots) for x in all_pivots):
                can_ext = True
        if nxt is None:
            if any(twin(x) and (prior is None or edge(prior, x)) and any(edge(x, v) for v in all_pivots) for x in all_pivots):
                can_ext = True
        if can_ext:
            return False
        dominated = any(
            better_extreme(x, a) and (prior is None or edge(prior, x)) and (nxt is None or edge(x, nxt))
            for x in all_pivots
        )
        if dominated:
            return False
        if nxt is not None:
            b = nxt
            interior = [x for x in all_pivots if a.first < x.first < b.first]
            if any(edge(a, x) and any(edge(x, y) and edge(y, b) for y in interior) for x in interior):
                return False
    return True

def pen_chain_undominated(r: PenRule, bars: List[MergedBar], all_pivots: List[LocalFractal], xs: List[LocalFractal]) -> bool:
    def beats(x):
        return all(c.kind != x.kind or (c.extreme < x.extreme if c.kind == "top" else x.extreme < c.extreme) for c in xs)
    for u in all_pivots:
        if not beats(u):
            continue
        for v in all_pivots:
            if valid_pen_pair(r, bars, u, v) and beats(v):
                return False
    return True

def all_valid_pen_decomps(r: PenRule, bars: List[MergedBar]) -> List[List[LocalFractal]]:
    fs = scan_local_fractals(bars)
    if not fs:
        return [[]]
    n = len(fs)
    adj = [[valid_pen_pair(r, bars, fs[i], fs[j]) for j in range(n)] for i in range(n)]
    chains: List[List[int]] = []
    def dfs(path: List[int]):
        if path:
            chains.append(list(path))
            last = path[-1]
            for j in range(last + 1, n):
                if adj[last][j]:
                    path.append(j)
                    dfs(path)
                    path.pop()
        else:
            for i in range(n):
                path.append(i)
                dfs(path)
                path.pop()
    dfs([])
    res = []
    for ch in chains:
        xs = [fs[i] for i in ch]
        if pen_choices_saturated(r, bars, fs, xs) and pen_chain_undominated(r, bars, fs, xs):
            res.append(xs)
    return res

def mk_point_bars(vals: List[int]) -> List[MergedBar]:
    return [MergedBar.singleton(Bar(v, v), i) for i, v in enumerate(vals)]

def mk_raw_points(vals: List[int]) -> List[Bar]:
    return [Bar(v, v) for v in vals]

if __name__ == "__main__":
    # Quick sanity check against known Lean test cases
    w7c = [Bar(lo, hi) for lo, hi in [(2,4),(0,2),(8,10),(13,15),(11,13),(9,11),(7,9),(5,7),(9,11),(12,14),(15,17),(18,20),(16,18)]]
    m_w7c = kline_normalize("up", w7c)
    decomps = [[f.center for f in d] for d in all_valid_pen_decomps(OLD_RULE, m_w7c)]
    print("w7c decomps:", decomps, "penPivots:", [f.center for f in pen_pivots(OLD_RULE, m_w7c)])

    raw_b7 = mk_raw_points([2, 0, 2, 2, 3, 5, 4])
    m_b7 = kline_normalize("up", raw_b7)
    print("b7 new/old/six:", len(parse_pens(NEW_RULE, m_b7)), len(parse_pens(OLD_RULE, m_b7)), len(parse_pens(SIX_RULE, m_b7)))
