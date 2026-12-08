#!/usr/bin/env python3
"""Independent Python implementation of Chan.Defs.Base.{Kline,Fractal,Pen} and FM-32 readouts."""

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


def hull_interval(a: Bar, bs: List[Bar]) -> Bar:
    lo, hi = a.lo, a.hi
    for b in bs:
        if b.lo < lo:
            lo = b.lo
        if b.hi > hi:
            hi = b.hi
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
    low_at: int
    high_at: int

    @staticmethod
    def singleton(b: Bar, i: int) -> "MergedBar":
        return MergedBar(b, Span(i, i), i, i)


def merge_pair(direction: str, a: MergedBar, b: MergedBar) -> MergedBar:
    if direction == "up":
        lo = max(a.range.lo, b.range.lo)
        hi = max(a.range.hi, b.range.hi)
        low_at = b.low_at if a.range.lo < b.range.lo else a.low_at
        high_at = b.high_at if a.range.hi < b.range.hi else a.high_at
        return MergedBar(Bar(lo, hi), a.source.join(b.source), low_at, high_at)
    else:
        lo = min(a.range.lo, b.range.lo)
        hi = min(a.range.hi, b.range.hi)
        low_at = b.low_at if b.range.lo < a.range.lo else a.low_at
        high_at = b.high_at if b.range.hi < a.range.hi else a.high_at
        return MergedBar(Bar(lo, hi), a.source.join(b.source), low_at, high_at)


def kline_normalize(init_dir: str, xs: List[Bar]) -> List[MergedBar]:
    if not xs:
        return []
    done_rev: List[MergedBar] = []
    cur = MergedBar.singleton(xs[0], 0)
    direction = init_dir
    for i in range(1, len(xs)):
        b = xs[i]
        nxt = MergedBar.singleton(b, i)
        if has_inclusion(cur.range, b):
            cur = merge_pair(direction, cur, nxt)
        else:
            direction = "up" if cur.range.hi < b.hi else "down"
            done_rev.append(cur)
            cur = nxt
    done_rev.append(cur)
    return done_rev


def is_inclusion_free(xs: List[MergedBar]) -> bool:
    return all(not has_inclusion(xs[i].range, xs[i + 1].range) for i in range(len(xs) - 1))


def classify_triple(a: Bar, b: Bar, c: Bar) -> Optional[str]:
    if a.strict_up(b):
        if b.strict_up(c):
            return "rising"
        if b.strict_down(c):
            return "top"
        return None
    if a.strict_down(b):
        if b.strict_down(c):
            return "falling"
        if b.strict_up(c):
            return "bottom"
        return None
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
    def extreme_at(self) -> int:
        return self.middle.high_at if self.kind == "top" else self.middle.low_at


def scan_local_fractals(xs: List[MergedBar]) -> List[LocalFractal]:
    res: List[LocalFractal] = []
    for i in range(len(xs) - 2):
        k = classify_triple(xs[i].range, xs[i + 1].range, xs[i + 2].range)
        if k in ("top", "bottom"):
            res.append(LocalFractal(i, xs[i], xs[i + 1], xs[i + 2], k))
    return res


@dataclass(frozen=True)
class PenRule:
    min_merged_span: int
    min_raw_span: int
    require_disjoint_fractal: bool


OLD_PEN_RULE = PenRule(4, 0, False)
NEW_PEN_RULE = PenRule(3, 3, False)
SIX_BAR_PEN_RULE = PenRule(3, 4, False)


def disjoint_rule(r: PenRule) -> PenRule:
    return PenRule(r.min_merged_span, r.min_raw_span, True)


SIX_RULES = [
    OLD_PEN_RULE,
    NEW_PEN_RULE,
    SIX_BAR_PEN_RULE,
    disjoint_rule(OLD_PEN_RULE),
    disjoint_rule(NEW_PEN_RULE),
    disjoint_rule(SIX_BAR_PEN_RULE),
]


def valid_pen_pair(r: PenRule, bars: List[MergedBar], a: LocalFractal, b: LocalFractal) -> bool:
    if a.kind == b.kind:
        return False
    if a.first + 3 > b.first:
        return False
    if a.center + r.min_merged_span > b.center:
        return False
    if a.extreme_at + 1 + r.min_raw_span > b.extreme_at:
        return False
    if a.kind == "bottom":
        if not a.middle.range.strict_up(b.middle.range):
            return False
    else:
        if not b.middle.range.strict_up(a.middle.range):
            return False
    if r.require_disjoint_fractal:
        if a.kind == "bottom":
            if not a.range.strict_up(b.range):
                return False
        else:
            if not b.range.strict_up(a.range):
                return False
    lo_bound = min(a.extreme, b.extreme)
    hi_bound = max(a.extreme, b.extreme)
    for k in bars[a.center : b.center + 1]:
        if not (lo_bound <= k.range.lo and k.range.hi <= hi_bound):
            return False
    return True


def _better_extreme(x: LocalFractal, a: LocalFractal) -> bool:
    if x.kind != a.kind:
        return False
    return (a.extreme < x.extreme) if a.kind == "top" else (x.extreme < a.extreme)


def _equal_extreme(x: LocalFractal, a: LocalFractal) -> bool:
    return x.kind == a.kind and x.extreme == a.extreme


def _prefer_pivot(tie: str, x: LocalFractal, a: LocalFractal) -> bool:
    if _better_extreme(x, a):
        return True
    if _equal_extreme(x, a):
        return (x.first < a.first) if tie == "preferEarlier" else (a.first < x.first)
    return False


def pen_pivots(r: PenRule, bars: List[MergedBar], tie: str = "preferEarlier") -> List[LocalFractal]:
    all_pivots = scan_local_fractals(bars)
    edge_cache = {}

    def edge(a: LocalFractal, b: LocalFractal) -> bool:
        key = (a.first, b.first)
        v = edge_cache.get(key)
        if v is None:
            v = valid_pen_pair(r, bars, a, b)
            edge_cache[key] = v
        return v

    # Cluster = (first_entry, later_rev) where entry = (pivot, prefix_rev)
    def link_pivot(prior, x: LocalFractal):
        if prior is None:
            return (x, [])
        first_e, later_rev = prior
        for m, pref_rev in [first_e] + later_rev:
            if edge(m, x):
                return (x, [m] + pref_rev)
        return None

    def rewind_pivots(x: LocalFractal, stack):
        if not stack:
            return None
        p = stack[0]
        rest = stack[1:]
        if _better_extreme(x, p[0][0]):
            m = link_pivot(rest[0] if rest else None, x)
            if m is not None:
                return [(m, [])] + rest
            if len(rest) >= 1:
                return rewind_pivots(x, rest[1:])
            return None
        return None

    stack = []
    for x in all_pivots:
        if not stack:
            stack = [((x, []), [])]
        else:
            a = stack[0]
            rest = stack[1:]
            if _equal_extreme(x, a[0][0]):
                m = link_pivot(rest[0] if rest else None, x)
                if m is not None:
                    stack = [(a[0], [m] + a[1])] + rest
            elif x.kind == a[0][0].kind:
                rw = rewind_pivots(x, stack)
                if rw is not None:
                    stack = rw
            else:
                m = link_pivot(a, x)
                if m is not None:
                    stack = [(m, [])] + stack
                else:
                    rw = rewind_pivots(x, rest)
                    if rw is not None:
                        stack = rw

    if not stack:
        pivots: List[LocalFractal] = []
    else:
        c0 = stack[0][0]
        pivots = list(reversed([c0[0]] + c0[1]))

    def pen_repair(xs: List[LocalFractal]) -> Optional[List[LocalFractal]]:
        for idx, a in enumerate(xs):
            prior = xs[idx - 1] if idx > 0 else None
            nxt = xs[idx + 1] if idx + 1 < len(xs) else None
            prepend = None
            if prior is None:
                for x in [a] + all_pivots:
                    if _equal_extreme(x, a) and (nxt is None or edge(x, nxt)):
                        for u in all_pivots:
                            if edge(u, x):
                                prepend = (u, x)
                                break
                        if prepend is not None:
                            break
            append = None
            if nxt is None:
                for x in [a] + all_pivots:
                    if _equal_extreme(x, a) and (prior is None or edge(prior, x)):
                        for v in all_pivots:
                            if edge(x, v):
                                append = (x, v)
                                break
                        if append is not None:
                            break
            if prepend is not None:
                return xs[:idx] + [prepend[0], prepend[1]] + xs[idx + 1 :]
            if append is not None:
                return xs[:idx] + [append[0], append[1]]
            repl = None
            for x in all_pivots:
                if (
                    _prefer_pivot(tie, x, a)
                    and (prior is None or edge(prior, x))
                    and (nxt is None or edge(x, nxt))
                ):
                    repl = x
                    break
            if repl is not None:
                return xs[:idx] + [repl] + xs[idx + 1 :]
            if nxt is not None:
                interior = [x for x in all_pivots if a.first < x.first and x.first < nxt.first]
                ins = None
                for x in interior:
                    if edge(a, x):
                        for y in interior:
                            if edge(x, y) and edge(y, nxt):
                                ins = (x, y)
                                break
                        if ins is not None:
                            break
                if ins is not None:
                    return xs[:idx] + [a, ins[0], ins[1]] + xs[idx + 1 :]
        return None

    fuel = 2 * (len(all_pivots) ** 2) + 1
    xs = pivots
    for _ in range(fuel):
        ys = pen_repair(xs)
        if ys is None:
            break
        xs = ys
    return xs


def parse_pens(r: PenRule, bars: List[MergedBar], tie: str = "preferEarlier") -> List[Tuple[LocalFractal, LocalFractal]]:
    pivs = pen_pivots(r, bars, tie)
    if not pivs:
        return []
    pens: List[Tuple[LocalFractal, LocalFractal]] = []
    cur = pivs[0]
    for nxt in pivs[1:]:
        if cur.kind != nxt.kind and cur.first + 3 <= nxt.first:
            pens.append((cur, nxt))
            cur = nxt
        else:
            break
    return pens


def valid_pen_decomp(r: PenRule, bars: List[MergedBar], xs: List[LocalFractal]) -> bool:
    all_pivots = scan_local_fractals(bars)
    # Sublist check
    it = iter(all_pivots)
    for x in xs:
        found = False
        for y in it:
            if y == x:
                found = True
                break
        if not found:
            return False
    # IsChain ValidPenPair
    for a, b in zip(xs, xs[1:]):
        if not valid_pen_pair(r, bars, a, b):
            return False
    # empty -> all_pivots empty
    if not xs and all_pivots:
        return False

    def edge(a: LocalFractal, b: LocalFractal) -> bool:
        return valid_pen_pair(r, bars, a, b)

    # penChoicesSaturated
    for idx, a in enumerate(xs):
        prior = xs[idx - 1] if idx > 0 else None
        nxt = xs[idx + 1] if idx + 1 < len(xs) else None
        can_extend = (
            prior is None
            and any(
                _equal_extreme(x, a)
                and (nxt is None or edge(x, nxt))
                and any(edge(u, x) for u in all_pivots)
                for x in all_pivots
            )
        ) or (
            nxt is None
            and any(
                _equal_extreme(x, a)
                and (prior is None or edge(prior, x))
                and any(edge(x, v) for v in all_pivots)
                for x in all_pivots
            )
        )
        dominated = any(
            _better_extreme(x, a)
            and (prior is None or edge(prior, x))
            and (nxt is None or edge(x, nxt))
            for x in all_pivots
        )
        subdivides = False
        if nxt is not None:
            interior = [x for x in all_pivots if a.first < x.first and x.first < nxt.first]
            subdivides = any(
                edge(a, x) and any(edge(x, y) and edge(y, nxt) for y in interior)
                for x in interior
            )
        if can_extend or dominated or subdivides:
            return False

    # penChainUndominated
    def beats(x: LocalFractal) -> bool:
        return all(
            (c.kind != x.kind) or (_better_extreme(x, c))
            for c in xs
        )

    for u in all_pivots:
        if not beats(u):
            continue
        for v in all_pivots:
            if edge(u, v) and beats(v):
                return False
    return True


def mk_raw_points(xs: List[int]) -> List[Bar]:
    return [Bar(v, v) for v in xs]


def mk_merged_points(xs: List[int]) -> List[MergedBar]:
    return [MergedBar.singleton(Bar(v, v), i) for i, v in enumerate(xs)]


# FM-32 readouts relevant to the 2 appended statements
def merged_settled_pen_ending_at(r: PenRule, tie: str, h: List[MergedBar], i: int):
    pens = parse_pens(r, h, tie)
    for q in pens[:-1]:
        if q[1].center == i:
            return q
    return None


def merged_has_pivot_at(r: PenRule, tie: str, h: List[MergedBar], i: int) -> bool:
    return any(f.center == i for f in pen_pivots(r, h, tie))


def raw_settled_pen_ending_at_end(init_dir: str, r: PenRule, tie: str, h: List[Bar], i: int):
    pens = parse_pens(r, kline_normalize(init_dir, h), tie)
    for q in pens[:-1]:
        if q[1].middle.source.last == i:
            return q
    return None


def raw_has_pivot_at_end(init_dir: str, r: PenRule, tie: str, h: List[Bar], i: int) -> bool:
    return any(f.middle.source.last == i for f in pen_pivots(r, kline_normalize(init_dir, h), tie))
