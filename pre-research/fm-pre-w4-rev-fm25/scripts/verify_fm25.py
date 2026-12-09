#!/usr/bin/env python3
"""
FM-25 (#2708) 独立复核脚本：
逐行对照主干 8852fec33e6a2750b45f803e6a93bb354efb75fe 的
Center.lean / TrendType.lean / Rule.lean / CarryNine.lean / NoCap.lean / Phase.lean / Points.lean
独立实现忠实模型，并执行校准、第 7 项读法穷举与替代读法探索、
strongest_thirdPoint_on_extended_view 穷举与前提必要性检验、以及两处主干缝隙实算。
"""

from dataclasses import dataclass
from typing import List, Optional, Tuple, Callable
import itertools
import random
import time

# ---- 基础类型 ----

@dataclass(frozen=True)
class Bar:
    lo: int
    hi: int

def overlaps(a: Bar, b: Bar) -> bool:
    return max(a.lo, b.lo) <= min(a.hi, b.hi)

def gap_up(a: Bar, b: Bar) -> bool:
    return a.hi < b.lo

def gap_down(a: Bar, b: Bar) -> bool:
    return b.hi < a.lo

def strict_above(a: Bar, p: int) -> bool:
    return p < a.lo

def strict_below(a: Bar, p: int) -> bool:
    return a.hi < p

def hull_bars(bars: List[Bar]) -> Bar:
    lo = min(b.lo for b in bars)
    hi = max(b.hi for b in bars)
    return Bar(lo, hi)

def flip(d: str) -> str:
    return "down" if d == "up" else "up"

def ahead(side: str, x: int, y: int) -> bool:
    return (y < x) if side == "up" else (x < y)

def edge(side: str, b: Bar) -> int:
    return b.hi if side == "up" else b.lo

@dataclass(frozen=True)
class Seg:
    dir: str  # "up" | "down"
    range: Bar
    entry: int
    exit: int

def leg(a: int, b: int) -> Seg:
    d = "up" if a < b else "down"
    return Seg(d, Bar(min(a, b), max(a, b)), a, b)

def legs(prices: List[int]) -> List[Seg]:
    return [leg(prices[i], prices[i+1]) for i in range(len(prices) - 1)]

# ---- Center.lean ----

def seed_bounds(a: Seg, b: Seg, c: Seg) -> Tuple[int, int]:
    return (max(a.range.lo, b.range.lo, c.range.lo),
            min(a.range.hi, b.range.hi, c.range.hi))

def can_seed_center(xs: List[Seg], i: int) -> bool:
    if i + 2 >= len(xs):
        return False
    lo, hi = seed_bounds(xs[i], xs[i+1], xs[i+2])
    return lo <= hi

@dataclass(frozen=True)
class Center:
    start: int
    stop: int
    core: Bar
    cover: Tuple[Seg, ...]

    def extends_with(self, s: Seg) -> bool:
        return overlaps(self.core, s.range)

    def leaves_up(self, s: Seg) -> bool:
        return strict_above(s.range, self.core.hi)

    def leaves_down(self, s: Seg) -> bool:
        return strict_below(s.range, self.core.lo)

    def z_zone_hull(self) -> Bar:
        first_dir = self.cover[0].dir
        lo, hi = self.core.lo, self.core.hi
        for s in self.cover:
            if s.dir == first_dir:
                lo = min(lo, s.range.lo)
                hi = max(hi, s.range.hi)
        return Bar(lo, hi)

    def third_buy_event(self, leave: Seg, back: Seg) -> bool:
        return self.core.hi < leave.range.hi and back.dir == "down" and self.leaves_up(back)

    def third_sell_event(self, leave: Seg, back: Seg) -> bool:
        return leave.range.lo < self.core.lo and back.dir == "up" and self.leaves_down(back)

    def third_shape_at(self, d: str, xs: List[Seg], k: int) -> bool:
        if tuple(xs[self.start:self.stop]) != self.cover:
            return False
        if k + 1 >= len(xs):
            return False
        leave, back = xs[k], xs[k+1]
        if d == "up":
            pos_ok = (k + 1 == self.stop) or (k == self.stop and self.leaves_up(leave))
            return pos_ok and self.third_buy_event(leave, back)
        else:
            pos_ok = (k + 1 == self.stop) or (k == self.stop and self.leaves_down(leave))
            return pos_ok and self.third_sell_event(leave, back)

    def first_shape_index(self, d: str, xs: List[Seg]) -> Optional[int]:
        for cand in (self.stop - 1, self.stop):
            if self.third_shape_at(d, xs, cand):
                return cand
        return None

    def third_at(self, d: str, xs: List[Seg], k: int) -> bool:
        return (self.start + 3 <= k) and (self.first_shape_index(d, xs) == k)

    def departure_index(self, d: str, xs: List[Seg]) -> Optional[int]:
        for cand in (self.stop - 1, self.stop):
            if self.third_at(d, xs, cand):
                return cand
        return None

def center_window(xs: List[Seg], i: int, j: int) -> Optional[Center]:
    if j > len(xs) or j < i + 3:
        return None
    sub = xs[i:j]
    lo, hi = seed_bounds(sub[0], sub[1], sub[2])
    if lo > hi:
        return None
    core = Bar(lo, hi)
    for s in sub[3:]:
        if not overlaps(core, s.range):
            return None
    return Center(i, j, core, tuple(sub))

def ext_run(xs: List[Seg], start: int) -> int:
    if start + 3 > len(xs):
        return 0
    lo, hi = seed_bounds(xs[start], xs[start+1], xs[start+2])
    if lo > hi:
        return 0
    core = Bar(lo, hi)
    n = 3
    for s in xs[start+3:]:
        if overlaps(core, s.range):
            n += 1
        else:
            break
    return n

# ---- TrendType.lean ----

@dataclass(frozen=True)
class Finished:
    first: int
    stop: int
    centers: Tuple[Center, ...]

def check_finished(xs: List[Seg], first: int, stop: int, centers: List[Center]) -> bool:
    if not (first < stop <= len(xs)):
        return False
    for z in centers:
        if not (first <= z.start and z.stop <= stop and tuple(xs[z.start:z.stop]) == z.cover):
            return False
    for idx in range(len(centers) - 1):
        if centers[idx].stop > centers[idx+1].start:
            return False
    for i in range(first, stop):
        if i + 3 <= stop and can_seed_center(xs, i):
            if not any(i < z.stop and z.start < i + 3 for z in centers):
                return False
    return True

def classify_trend(b: Finished) -> Optional[str]:
    if len(b.centers) == 0:
        return None
    if len(b.centers) == 1:
        return "consolidation"
    hulls = [z.z_zone_hull() for z in b.centers]
    if all(gap_up(hulls[i], hulls[i+1]) for i in range(len(hulls) - 1)):
        return "uptrend"
    if all(gap_down(hulls[i], hulls[i+1]) for i in range(len(hulls) - 1)):
        return "downtrend"
    return None

# ---- CarryNine.lean / NoCap.lean ----

def first_seed_from(xs: List[Seg], start: int) -> Optional[int]:
    for n in range(start, len(xs)):
        if center_window(xs, n, n + 3) is not None:
            return n
    return None

def rel_pos(z1: Center, z2: Center) -> str:
    h1, h2 = z1.z_zone_hull(), z2.z_zone_hull()
    c1, c2 = z1.core, z2.core
    if gap_up(h1, h2): return "separatedUp"
    if gap_down(h1, h2): return "separatedDown"
    if gap_up(c1, c2): return "expansionUp"
    if gap_down(c1, c2): return "expansionDown"
    return "coresOverlap"

def expands_with(z: Center, nxt: Center) -> bool:
    return rel_pos(z, nxt) in ("expansionUp", "expansionDown")

def has_expansion_after(xs: List[Seg], z: Center, k: int) -> bool:
    n = first_seed_from(xs, k + 1)
    if n is None:
        return False
    er = ext_run(xs, n)
    for extra in range(max(0, er - 2)):
        w = center_window(xs, n, n + 3 + extra)
        if w is not None and expands_with(z, w):
            return True
    return False

def first_break_or_expand(xs: List[Seg], seed: int, require_third: bool) -> Optional[Tuple[int, bool]]:
    z = center_window(xs, seed, seed + ext_run(xs, seed))
    if z is None:
        return None
    if z.stop >= len(xs):
        return None
    nxt = xs[z.stop]
    if z.extends_with(nxt):
        return None
    start = z.stop - 1
    for k in range(start, len(xs) - 1):
        leave, back = xs[k], xs[k+1]
        side = flip(back.dir)
        if side == "up":
            crosses = z.core.hi < leave.range.hi
            gap = z.leaves_up(leave)
        else:
            crosses = leave.range.lo < z.core.lo
            gap = z.leaves_down(leave)
        third = z.third_at(side, xs, k)
        cut_end = k if gap else k + 1
        if third:
            return (cut_end, has_expansion_after(xs, z, k))
        elif (not require_third) and k <= z.stop and z.start + 3 <= k and crosses and has_expansion_after(xs, z, k):
            return (cut_end, True)
    return None

def completes_uncapped(xs: List[Seg], i: int, j: int) -> bool:
    seed = first_seed_from(xs, i)
    if seed is None:
        return False
    for t in range(len(xs) + 1):
        res = first_break_or_expand(xs[:t], seed, False)
        if res is not None:
            return res[0] == j
    return False

def nine_at(xs: List[Seg], i: int) -> bool:
    if center_window(xs, i, i + 9) is None:
        return False
    a = hull_bars([s.range for s in xs[i:i+3]])
    b = hull_bars([s.range for s in xs[i+3:i+6]])
    c = hull_bars([s.range for s in xs[i+6:i+9]])
    return max(a.lo, b.lo, c.lo) <= min(a.hi, b.hi, c.hi)

def early_timing_pullback(xs: List[Seg], seed: int, j: int) -> bool:
    sub = xs[:j]
    for extra in range(7):
        z = center_window(sub, seed, seed + 3 + extra)
        if z is None:
            continue
        k = z.departure_index("up", sub)
        if k is None:
            k = z.departure_index("down", sub)
        if k is None:
            continue
        n = first_seed_from(sub, k + 1)
        if n is None:
            continue
        nxt = center_window(sub, n, j)
        if nxt is not None and len(nxt.cover) <= 9 and expands_with(z, nxt):
            return True
    return False

def block_ext_within(bound: int, blk: List[Seg]) -> bool:
    return all(ext_run(blk, st) <= bound for st in range(len(blk)))

def carry_class_default(xs: List[Seg], i: int, j: int) -> Optional[int]:
    # default = coreBroken, afterNine, mayIncludeFirst, searchLead=True
    seed = first_seed_from(xs, i)
    if seed is None or j > len(xs) or j < seed + 3:
        return None
    cap = seed + 9
    if cap <= j and center_window(xs, seed, cap) is not None:
        if j != cap:
            return None
        return 1 if nine_at(xs, seed) else 0
    if early_timing_pullback(xs, seed, j) and block_ext_within(9, xs[i:j]):
        return 1
    if cap <= j:
        return None
    z = center_window(xs, seed, j)
    if z is not None and j < len(xs) and not z.extends_with(xs[j]):
        return 0
    return None

# ---- Phase.lean & Points.lean ----

@dataclass(frozen=True)
class Decomposition:
    depth: int
    steps: Tuple[Seg, ...]
    marks: Tuple[int, ...]
    completed: Tuple[Finished, ...]
    centers: Tuple[Center, ...]
    origin: int
    closing_dirs: Tuple[Optional[str], ...]  # length >= len(steps)

    def prices(self, i: int) -> Optional[Tuple[int, int]]:
        if i < len(self.steps):
            s = self.steps[i]
            return (s.entry, s.exit)
        return None

    def closing_dir(self, i: int) -> Optional[str]:
        if 0 <= i < len(self.closing_dirs):
            return self.closing_dirs[i]
        return None

    def recent(self, since: int, cut: int) -> Optional[Center]:
        cands = [z for z in self.centers if since <= z.start and z.start + 3 <= cut]
        return cands[-1] if cands else None

    def reorigin(self, o: int) -> Optional['Decomposition']:
        if o <= len(self.steps):
            return Decomposition(self.depth, self.steps, self.marks, self.completed, self.centers, o, self.closing_dirs)
        return None

def phase_at(d: Decomposition, cut: int) -> Optional[str]:
    if cut < d.origin or len(d.steps) < cut:
        return None
    z = d.recent(d.origin, cut)
    if z is None:
        return "transition"
    if cut <= z.stop:
        return "oscillation"
    if cut - 1 < len(d.steps):
        s = d.steps[cut - 1]
        return "oscillation" if z.extends_with(s) else "departure"
    return None

def first_exit(z: Center, departure: str, last_price: int) -> bool:
    return ahead(departure, last_price, edge(departure, z.core))

def first_point(d: Decomposition, judge: Callable, side: str, cut: int) -> bool:
    trend = "downtrend" if side == "up" else "uptrend"
    if not (cut == d.origin and phase_at(d, cut) == "transition"):
        return False
    for b in d.completed:
        if b.stop == cut and classify_trend(b) == trend:
            if len(b.centers) >= 2:
                z = b.centers[-1]
                prev = b.centers[-2]
                closing = d.closing_dir(cut - 1) if cut >= 1 else None
                pr = d.prices(cut - 1) if cut >= 1 else None
                if closing is not None and pr is not None:
                    _, last_price = pr
                    if z.stop < cut and prev.stop < z.start and closing == flip(side):
                        if first_exit(z, flip(side), last_price):
                            for i in range(prev.stop, z.start):
                                if i < len(d.steps) and d.steps[i].dir == closing and judge(d, z, i, cut - 1):
                                    return True
    return False

def third_geometry(d: Decomposition, side: str, cut: int) -> bool:
    if cut < 2:
        return False
    i = cut - 2
    z = d.recent(d.origin, cut)
    pr = d.prices(i)
    if z is None or pr is None:
        return False
    entry, _ = pr
    if not z.third_at(side, list(d.steps), i):
        return False
    if i == z.stop:
        return True
    sub = list(d.steps[z.start:i])
    if not sub:
        return False
    h = hull_bars([s.range for s in sub])
    return h.lo <= entry <= h.hi

def third_point(d: Decomposition, side: str, cut: int) -> bool:
    return (third_geometry(d, side, cut)
            and phase_at(d, cut) == "departure"
            and phase_at(d, cut - 2) == "oscillation")

def second_strength(d: Decomposition, judge: Callable, side: str, cut: int) -> Optional[str]:
    if cut < 3 or (not first_point(d, judge, side, cut - 2)) or phase_at(d, cut) != "transition":
        return None
    if cut - 1 >= len(d.steps):
        return None
    rebound = d.steps[cut - 2]
    test = d.steps[cut - 1]
    pr1 = d.prices(cut - 3)
    pr2 = d.prices(cut - 1)
    z = d.recent(0, cut - 2)
    if pr1 is None or pr2 is None or z is None:
        return None
    _, first_price = pr1
    _, second_price = pr2
    if rebound.dir != side or test.dir != flip(side):
        return None
    if ahead(side, edge(flip(side), test.range), edge(side, z.core)):
        return "strongest"
    elif ahead(side, second_price, first_price):
        return "intermediate"
    else:
        return "weak"

def oscillation_point(d: Decomposition, side: str, cut: int) -> bool:
    if not (cut > 0 and phase_at(d, cut) == "oscillation"):
        return False
    z = d.recent(d.origin, cut)
    if z is None or cut - 1 >= len(d.steps):
        return False
    a = d.steps[cut - 1]
    pr = d.prices(cut - 1)
    if pr is None:
        return False
    _, p = pr
    return a.dir == flip(side) and z.extends_with(a) and (not ahead(side, p, edge(flip(side), z.core)))

def const_true_judge(d, z, i, k) -> bool:
    return True

def any_four_signal(d: Decomposition, judge: Callable, cut: int) -> bool:
    for side in ("up", "down"):
        if first_point(d, judge, side, cut):
            return True
        if second_strength(d, judge, side, cut) is not None:
            return True
        if third_point(d, side, cut):
            return True
        if oscillation_point(d, side, cut):
            return True
    return False

def make_honest_closing(xs: List[Seg]) -> Tuple[Optional[str], ...]:
    return tuple(s.dir for s in xs)

def make_decomp(xs: List[Seg], marks: List[int], completed: List[Finished], centers: List[Center],
                origin: int = 0, depth: int = 1, closing_dirs=None) -> Decomposition:
    if closing_dirs is None:
        closing_dirs = make_honest_closing(xs)
    return Decomposition(depth, tuple(xs), tuple(marks), tuple(completed), tuple(centers), origin, tuple(closing_dirs))

# ---- 1. 校准 ----

def run_calibration():
    print("=== 1. Calibration against Fm25Witnesses.revised.lean ===")
    # phaseReturnStage
    xs = legs([0, 1, 0, 3, 2, 3, 0])
    z = center_window(xs, 0, 3)
    d = make_decomp(xs, [0], [], [z], origin=0, depth=1)
    phases = [phase_at(d, c) for c in range(8)]
    assert phases == ["transition", "transition", "transition", "oscillation", "departure", "departure", "oscillation", None], phases

    # consolCompleteStage & consolAltStage
    xs_c = legs([10, 15, 11, 16, 13])
    zc1 = center_window(xs_c, 0, 4)
    fc1 = Finished(0, 4, (zc1,))
    assert check_finished(xs_c, 0, 4, [zc1])
    assert classify_trend(fc1) == "consolidation"
    dc1 = make_decomp(xs_c, [0, 4], [fc1], [zc1], origin=0)
    for o in range(5):
        assert not any_four_signal(dc1.reorigin(o), const_true_judge, 0)
        assert not any_four_signal(dc1.reorigin(o), const_true_judge, 4)

    zc2 = center_window(xs_c, 1, 4)
    fc2 = Finished(0, 4, (zc2,))
    assert check_finished(xs_c, 0, 4, [zc2])
    assert classify_trend(fc2) == "consolidation"
    dc2 = make_decomp(xs_c, [0, 4], [fc2], [zc2], origin=0)
    assert zc2.core == Bar(13, 15)
    assert oscillation_point(dc2, "up", 4)

    # nonDivTrendStage
    xs_t = legs([10, 14, 11, 15, 19, 17, 21, 18, 28])
    zt1, zt2 = center_window(xs_t, 0, 3), center_window(xs_t, 4, 7)
    ft = Finished(0, 8, (zt1, zt2))
    assert check_finished(xs_t, 0, 8, [zt1, zt2])
    assert classify_trend(ft) == "uptrend"
    dt = make_decomp(xs_t, [0, 8], [ft], [zt1, zt2], origin=8)
    assert first_point(dt, const_true_judge, "down", 8)
    assert oscillation_point(dt.reorigin(0), "down", 8)

    # oppThirdSell
    xs_o = legs([12, 16, 12, 15, 8, 13, 6, 9])
    zo1 = center_window(xs_o, 0, 6)
    zo2 = center_window(xs_o, 3, 6)
    zo0 = center_window(xs_o, 0, 3)
    do1 = make_decomp(xs_o, [0], [], [zo1], origin=0)
    do2 = make_decomp(xs_o, [0], [], [zo2], origin=0)
    do2f = make_decomp(xs_o, [0], [], [zo0, zo2], origin=0)
    assert third_point(do1, "down", 7) and phase_at(do1, 7) == "departure"
    assert (not third_point(do2, "down", 7)) and phase_at(do2, 7) == "oscillation"
    assert (not third_point(do2f, "down", 7)) and phase_at(do2f, 7) == "oscillation"
    assert can_seed_center(xs_o, 0)
    assert not completes_uncapped(xs_o, 0, 7)

    print("Calibration PASSED (all assertions matched Lean kernel).")

# ---- 2. 最小例 [0, 1, 0, 3, 2] 彻底核查 ----

def verify_r2_minimal_example():
    print("\n=== 2. Exhaustive Check of R2 Minimal Example [0, 1, 0, 3, 2] ===")
    xs = legs([0, 1, 0, 3, 2])
    print("Steps:", xs)
    valid_centers = []
    for i in range(len(xs)):
        for j in range(i + 3, len(xs) + 1):
            c = center_window(xs, i, j)
            if c is not None:
                valid_centers.append(c)
    print("All valid centers on [0,1,0,3,2]:", [(c.start, c.stop, c.core) for c in valid_centers])
    assert len(valid_centers) == 1 and valid_centers[0].start == 0 and valid_centers[0].stop == 3
    z = valid_centers[0]
    print("z.third_shape_at('up', xs, 2):", z.third_shape_at("up", xs, 2))
    print("z.first_shape_index('up', xs):", z.first_shape_index("up", xs))
    print("z.third_at('up', xs, 2):", z.third_at("up", xs, 2))
    print("z.departure_index('up', xs):", z.departure_index("up", xs))
    print("z.departure_index('down', xs):", z.departure_index("down", xs))

    # 穷举所有合法中心表 ([], [z])、所有 origin (0..4)、所有 depth (0..1)、所有任意 closingDir? 组合
    checked = 0
    for centers in ([], [z]):
        for origin in range(5):
            for depth in (0, 1):
                for cd in itertools.product(["up", "down", None], repeat=4):
                    if depth == 0 and cd != make_honest_closing(xs):
                        continue
                    d = make_decomp(xs, [0, 4], [Finished(0, 4, (z,))] if centers else [], centers, origin=origin, depth=depth, closing_dirs=cd)
                    assert not any_four_signal(d, const_true_judge, 4), f"Unexpected signal at {d}"
                    checked += 1
    print(f"Verified {checked} legal decompositions on [0,1,0,3,2]: ALL have ZERO signal at cut=4.")

# ---- 3. 第 7 项穷举与候选替代读法探索 ----

def all_center_chains(xs: List[Seg], lo: int, hi: int, max_c: int = 2) -> List[List[Center]]:
    windows = []
    for i in range(lo, hi):
        for j in range(i + 3, hi + 1):
            c = center_window(xs, i, j)
            if c is not None:
                windows.append(c)
    res = [[]]
    for w in windows:
        res.append([w])
    if max_c >= 2:
        for w1 in windows:
            for w2 in windows:
                if w1.stop <= w2.start:
                    res.append([w1, w2])
    return res

def run_item7_exploration():
    print("\n=== 3. Item 7 Exhaustive Search & Alternative Readings ===")
    t0 = time.time()

    # 3A: 小模型全穷举 (诚实严格交替折线，值 0..3，段数 3..6)
    # 对比 R1, R2, R2+thirdShapeAt, 以及限制块规则为 noCapRule / carryNineRule.default / sameLevelRule
    stats = {
        "r1_total": 0, "r1_fail": 0,
        "r2_total": 0, "r2_fail": 0,
        "r2_alt_total": 0, "r2_alt_fail": 0,
        "r2_shape_total": 0, "r2_shape_fail": 0,
        "nocap_total": 0, "nocap_fail": 0,
        "nocap_same_total": 0, "nocap_same_fail": 0,
        "carry9_total": 0, "carry9_fail": 0,
        "carry9_r2_fail": 0,
        "samelevel_total": 0, "samelevel_fail": 0,
        "samelevel_r2_fail": 0,
    }
    examples = {}

    # 枚举段数 n = 3..6，严格交替诚实折线，值域 0..3 (去掉起点平移等价可省时？先直接枚举 0..3 严格交替折线)
    alt_lines = []
    for n in range(3, 7):
        def gen(cur):
            if len(cur) == n + 1:
                alt_lines.append(cur)
                return
            last = cur[-1]
            if len(cur) == 1:
                for nxt in range(4):
                    if nxt != last:
                        gen(cur + [nxt])
            else:
                prev_up = cur[-1] > cur[-2]
                for nxt in range(4):
                    if prev_up and nxt < last:
                        gen(cur + [nxt])
                    elif (not prev_up) and nxt > last:
                        gen(cur + [nxt])
        for s0 in range(4):
            gen([s0])

    print(f"Generated {len(alt_lines)} strictly alternating polylines (len 3..6, vals 0..3).")

    for prices in alt_lines:
        xs = legs(prices)
        n = len(xs)
        # 收集所有在 [0, n) 上可行的中心链（用于 R2 并集）
        chains_all = all_center_chains(xs, 0, n, max_c=2)
        # 预计算该段表在任意合法分解 d' 下的信号覆盖 (针对 cut = 1..n)
        # 注意对单块 [0, stop)，任意 d' 的 centers 只要 actual+chronological 即可；
        # 因为 n <= 6 < 8，firstPoint / secondStrength 恒为 false，只需查 thirdPoint / oscillationPoint
        r2_has_sig = {}
        r2_has_sig_or_shape = {}
        for cut in range(1, n + 1):
            ok = False
            ok_shape = False
            for ch in chains_all:
                for o in range(cut + 1):
                    d_try = make_decomp(xs, [0], [], ch, origin=o)
                    if any_four_signal(d_try, const_true_judge, cut):
                        ok = True
                        ok_shape = True
                        break
                    # 检查不带时序门的 thirdShapeAt
                    if not ok_shape and cut >= 2:
                        z = d_try.recent(o, cut)
                        if z is not None and phase_at(d_try, cut) == "departure" and phase_at(d_try, cut - 2) == "oscillation":
                            if z.third_shape_at("up", xs, cut - 2) or z.third_shape_at("down", xs, cut - 2):
                                ok_shape = True
                if ok:
                    break
            r2_has_sig[cut] = ok
            r2_has_sig_or_shape[cut] = ok_shape

        # 检查所有完成块 [0, stop) (stop = 3..n)
        for stop in range(3, n + 1):
            chains_blk = all_center_chains(xs, 0, stop, max_c=2)
            for ch in chains_blk:
                if not ch:
                    continue
                if not check_finished(xs, 0, stop, ch):
                    continue
                b = Finished(0, stop, tuple(ch))
                tk = classify_trend(b)
                if tk is None:
                    continue
                d = make_decomp(xs, [0, stop], [b], ch, origin=0)
                # R1 at stop (0 is head of marks so excluded)
                r1_ok = any(any_four_signal(d.reorigin(o), const_true_judge, stop) for o in range(n + 1))
                stats["r1_total"] += 1
                if not r1_ok:
                    stats["r1_fail"] += 1
                    examples.setdefault("r1", (prices, stop, [(c.start, c.stop, c.core) for c in ch]))
                # R2 at stop
                stats["r2_alt_total"] += 1
                if not r2_has_sig[stop]:
                    stats["r2_alt_fail"] += 1
                    examples.setdefault("r2_alt", (prices, stop, [(c.start, c.stop, c.core) for c in ch]))
                stats["r2_shape_total"] += 1
                if not r2_has_sig_or_shape[stop]:
                    stats["r2_shape_fail"] += 1
                    examples.setdefault("r2_shape", (prices, stop, [(c.start, c.stop, c.core) for c in ch]))

                # 规则限制检验：noCapRule
                if completes_uncapped(xs, 0, stop):
                    stats["nocap_total"] += 1
                    stats["nocap_same_total"] += 1
                    if not r1_ok:
                        stats["nocap_same_fail"] += 1
                        examples.setdefault("nocap_r1", (prices, stop, [(c.start, c.stop, c.core) for c in ch]))
                    if not r2_has_sig[stop]:
                        stats["nocap_fail"] += 1
                        examples.setdefault("nocap_r2", (prices, stop, [(c.start, c.stop, c.core) for c in ch]))

                # 规则限制检验：carryNineRule.default
                if carry_class_default(xs, 0, stop) is not None:
                    stats["carry9_total"] += 1
                    if not r1_ok:
                        stats["carry9_fail"] += 1
                        examples.setdefault("carry9_r1", (prices, stop, [(c.start, c.stop, c.core) for c in ch]))
                    if not r2_has_sig[stop]:
                        stats["carry9_r2_fail"] += 1
                        examples.setdefault("carry9_r2", (prices, stop, [(c.start, c.stop, c.core) for c in ch]))

                # 规则限制检验：sameLevelRule 0 (j == 3 && window? xs 0 3)
                if stop == 3 and center_window(xs, 0, 3) is not None:
                    stats["samelevel_total"] += 1
                    if not r1_ok:
                        stats["samelevel_fail"] += 1
                        examples.setdefault("samelevel_r1", (prices, stop, [(c.start, c.stop, c.core) for c in ch]))
                    if not r2_has_sig[stop]:
                        stats["samelevel_r2_fail"] += 1
                        examples.setdefault("samelevel_r2", (prices, stop, [(c.start, c.stop, c.core) for c in ch]))

    print(f"Alt polylines (len 3..6) done in {time.time()-t0:.2f}s.")
    for k, v in stats.items():
        print(f"  {k}: {v}")
    print("Sample counterexamples:")
    for k, v in examples.items():
        print(f"  {k}: {v}")

    # 3B: 对 noCapRule 和 carryNineRule.default 在更长折线（len 4..10）上随机采样，
    # 同时测试严格交替诚实折线 vs 一般合法段表（含非极值端点/非交替）！
    print("\n--- 3B. Deeper test of noCapRule & carryNineRule.default (len 5..12, honest + general Segs) ---")
    rng = random.Random(20261209)
    nocap_honest_tot, nocap_honest_r1_fail, nocap_honest_r2_fail = 0, 0, 0
    nocap_gen_tot, nocap_gen_r1_fail = 0, 0
    carry9_honest_tot, carry9_honest_r1_fail = 0, 0
    nocap_honest_cex = None
    nocap_gen_cex = None
    carry9_honest_cex = None

    for trial in range(15000):
        n = rng.randint(5, 11)
        # 诚实交替折线
        p = [rng.randint(0, 6)]
        up = rng.choice([True, False])
        for _ in range(n):
            if up:
                nxt = rng.randint(p[-1] + 1, p[-1] + 5)
            else:
                nxt = rng.randint(p[-1] - 5, p[-1] - 1)
            p.append(nxt)
            up = not up
        xs = legs(p)
        seed = first_seed_from(xs, 0)
        if seed is not None:
            # check noCapRule
            for stop in range(seed + 3, n + 1):
                if completes_uncapped(xs, 0, stop):
                    z = center_window(xs, seed, min(stop, seed + ext_run(xs, seed)))
                    if z is not None and check_finished(xs, 0, stop, [z]):
                        b = Finished(0, stop, (z,))
                        d = make_decomp(xs, [0, stop], [b], [z], origin=0)
                        nocap_honest_tot += 1
                        r1_ok = any(any_four_signal(d.reorigin(o), const_true_judge, stop) for o in range(n + 1))
                        if not r1_ok:
                            nocap_honest_r1_fail += 1
                            if nocap_honest_cex is None:
                                nocap_honest_cex = (p, stop, (z.start, z.stop, z.core))
                if carry_class_default(xs, 0, stop) is not None:
                    z = center_window(xs, seed, min(stop, seed + ext_run(xs, seed)))
                    if z is not None and check_finished(xs, 0, stop, [z]):
                        b = Finished(0, stop, (z,))
                        d = make_decomp(xs, [0, stop], [b], [z], origin=0)
                        carry9_honest_tot += 1
                        r1_ok = any(any_four_signal(d.reorigin(o), const_true_judge, stop) for o in range(n + 1))
                        if not r1_ok:
                            carry9_honest_r1_fail += 1
                            if carry9_honest_cex is None:
                                carry9_honest_cex = (p, stop, (z.start, z.stop, z.core))

        # 一般合法段表（类似高阶粗化段，entry/exit在range内，非端点极值）
        xs_g = []
        for _ in range(n):
            lo = rng.randint(0, 6)
            hi = rng.randint(lo, lo + 5)
            en = rng.randint(lo, hi)
            ex = rng.randint(lo, hi)
            dr = rng.choice(["up", "down"])
            xs_g.append(Seg(dr, Bar(lo, hi), en, ex))
        seed_g = first_seed_from(xs_g, 0)
        if seed_g is not None:
            for stop in range(seed_g + 3, n + 1):
                if completes_uncapped(xs_g, 0, stop):
                    z = center_window(xs_g, seed_g, min(stop, seed_g + ext_run(xs_g, seed_g)))
                    if z is not None and check_finished(xs_g, 0, stop, [z]):
                        b = Finished(0, stop, (z,))
                        d = make_decomp(xs_g, [0, stop], [b], [z], origin=0)
                        nocap_gen_tot += 1
                        r1_ok = any(any_four_signal(d.reorigin(o), const_true_judge, stop) for o in range(n + 1))
                        if not r1_ok:
                            nocap_gen_r1_fail += 1
                            if nocap_gen_cex is None:
                                nocap_gen_cex = (xs_g, stop, (z.start, z.stop, z.core))

    print(f"  noCapRule (honest alt): total={nocap_honest_tot}, r1_fail={nocap_honest_r1_fail}, cex={nocap_honest_cex}")
    print(f"  noCapRule (general Seg): total={nocap_gen_tot}, r1_fail={nocap_gen_r1_fail}, cex_found={nocap_gen_cex is not None}")
    if nocap_gen_cex is not None:
        print(f"    nocap_gen_cex stop={nocap_gen_cex[1]}, z={nocap_gen_cex[2]}, last_seg={nocap_gen_cex[0][nocap_gen_cex[1]-1]}")
    print(f"  carryNine.default (honest alt): total={carry9_honest_tot}, r1_fail={carry9_honest_r1_fail}, cex={carry9_honest_cex}")

# ---- 4. strongest_thirdPoint_on_extended_view 独立检验 ----

def run_strongest_third_test():
    print("\n=== 4. strongest_thirdPoint_on_extended_view Exhaustive & Premise Tightness ===")
    rng = random.Random(2026120901)
    hits = 0
    fails = 0
    hits_up = 0
    hits_down = 0
    no_hrt_cex = None
    no_hcr_cex = None

    for trial in range(40000):
        side = rng.choice(["up", "down"])
        # 生成 10~12 段，含下跌/上涨双枢趋势模板 + 反弹 + 回试
        if side == "up":
            # 下跌趋势：z1 在高处，连接段，z2 在低处，末段 c 破 z2.core.lo，rebound 向上，test 向下
            p0 = rng.randint(25, 35)
            p1 = p0 - rng.randint(2, 5)
            p2 = p1 + rng.randint(1, 4)
            p3 = p2 - rng.randint(2, 5)
            # 连接段向下
            p4 = p3 - rng.randint(3, 8)
            p5 = p4 + rng.randint(1, 4)
            p6 = p5 - rng.randint(1, 4)
            p7 = p6 + rng.randint(1, 4)
            p8 = p7 - rng.randint(2, 6)
            p9 = p8 + rng.randint(3, 12)
            p10 = p9 - rng.randint(1, 5)
            prices = [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]
        else:
            p0 = rng.randint(0, 10)
            p1 = p0 + rng.randint(2, 5)
            p2 = p1 - rng.randint(1, 4)
            p3 = p2 + rng.randint(2, 5)
            p4 = p3 + rng.randint(3, 8)
            p5 = p4 - rng.randint(1, 4)
            p6 = p5 + rng.randint(1, 4)
            p7 = p6 - rng.randint(1, 4)
            p8 = p7 + rng.randint(2, 6)
            p9 = p8 - rng.randint(3, 12)
            p10 = p9 + rng.randint(1, 5)
            prices = [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10]

        xs = legs(prices)
        # 20% 概率扰动非共端或内部极值（但保持合法 Seg）
        if trial % 5 == 0:
            xs_mut = list(xs)
            for idx in range(len(xs_mut)):
                s = xs_mut[idx]
                lo = s.range.lo - rng.randint(0, 1)
                hi = s.range.hi + rng.randint(0, 1)
                xs_mut[idx] = Seg(s.dir, Bar(lo, hi), s.entry, s.exit)
            xs = xs_mut

        z1 = center_window(xs, 0, 3)
        z2 = center_window(xs, 4, 7)
        if z1 is None or z2 is None:
            continue
        if not check_finished(xs, 0, 8, [z1, z2]):
            continue
        b = Finished(0, 8, (z1, z2))
        d = make_decomp(xs, [0, 8], [b], [z1, z2], origin=8, depth=rng.choice([0, 1]))
        cut = 10
        if second_strength(d, const_true_judge, side, cut) != "strongest":
            continue
        # 尝试延伸 z2 到 cut - 1 = 9
        z_ext = center_window(xs, z2.start, cut - 1)
        if z_ext is None:
            continue
        for o2 in (0, z_ext.start):
            d2 = make_decomp(xs, [0], [], [z_ext], origin=o2, depth=rng.choice([0, 1]))
            if d2.recent(d2.origin, cut) == z_ext and z_ext.start == z2.start and z_ext.stop + 1 == cut:
                c_seg, reb, tst = xs[cut-3], xs[cut-2], xs[cut-1]
                if c_seg.exit == reb.entry and reb.exit == tst.entry:
                    hits += 1
                    if side == "up": hits_up += 1
                    else: hits_down += 1
                    if not third_point(d2, side, cut):
                        fails += 1
                        print("COUNTEREXAMPLE FOUND!", side, prices)

        # 测试去掉 hrt 的反例（手动构造非共端 rebound）
        if no_hrt_cex is None and side == "up":
            xs2 = list(xs)
            # 让 rebound 范围恰好等于 z2.core（仍与 z2.core 重叠可延伸，但不超过 z2.core.hi），保持 c.exit = reb.entry 若可能
            if z2.core.lo <= xs2[7].exit <= z2.core.hi:
                pass
            # 更直接：把 rebound 改成 range=z2.core，entry=z2.core.lo，exit=z2.core.hi，把 c 的 exit 改成 z2.core.lo（若在 c.range 内）
            c_old = xs2[7]
            if c_old.range.lo <= z2.core.lo <= c_old.range.hi:
                # 注意 firstExit 需要 c_old.exit < z2.core.lo！所以不能改 c_old.exit 到 z2.core.lo
                # 可以改 rebound.range = Bar(c_old.exit, z2.core.hi)，entry = c_old.exit，exit = z2.core.hi！
                # 它包含 z2.core.lo 故重叠 z2.core（可延伸 z2），满足 hcr (c.exit == reb.entry)，
                # 但 rebound.range.hi == z2.core.hi，故 NOT (z2.core.hi < rebound.range.hi)！
                reb_new = Seg("up", Bar(c_old.exit, z2.core.hi), c_old.exit, z2.core.hi)
                xs2[8] = reb_new
                z_ext2 = center_window(xs2, z2.start, 9)
                if z_ext2 is not None and check_finished(xs2, 0, 8, [z1, z2]):
                    d_a = make_decomp(xs2, [0, 8], [Finished(0, 8, (z1, z2))], [z1, z2], origin=8)
                    d_b = make_decomp(xs2, [0], [], [z_ext2], origin=0)
                    if (second_strength(d_a, const_true_judge, "up", 10) == "strongest"
                        and d_a.recent(0, 8) == z2 and d_b.recent(0, 10) == z_ext2
                        and c_old.exit == reb_new.entry
                        and reb_new.exit != xs2[9].entry
                        and not third_point(d_b, "up", 10)):
                        no_hrt_cex = (xs2[7], xs2[8], xs2[9], z2.core)

        # 测试去掉 hcr 的反例
        if no_hcr_cex is None and side == "up":
            xs3 = list(xs)
            # 计算前序波动凸包 xs3[4:8]
            hull_lo = min(s.range.lo for s in xs3[4:8])
            # 让 rebound.entry = hull_lo - 5（低于前序凸包！），range 扩大到 [hull_lo - 5, reb.range.hi]，保持 reb.exit = test.entry
            reb_old = xs3[8]
            reb_new = Seg("up", Bar(hull_lo - 5, reb_old.range.hi), hull_lo - 5, reb_old.exit)
            xs3[8] = reb_new
            z_ext3 = center_window(xs3, z2.start, 9)
            if z_ext3 is not None and check_finished(xs3, 0, 8, [z1, z2]):
                d_a = make_decomp(xs3, [0, 8], [Finished(0, 8, (z1, z2))], [z1, z2], origin=8)
                d_b = make_decomp(xs3, [0], [], [z_ext3], origin=0)
                if (second_strength(d_a, const_true_judge, "up", 10) == "strongest"
                    and d_a.recent(0, 8) == z2 and d_b.recent(0, 10) == z_ext3
                    and xs3[7].exit != reb_new.entry
                    and reb_new.exit == xs3[9].entry
                    and not third_point(d_b, "up", 10)):
                    no_hcr_cex = (hull_lo, reb_new, xs3[9], z2.core)

    print(f"  hits={hits} (up={hits_up}, down={hits_down}), fails={fails}")
    print(f"  dropping hrt yields counterexample: {no_hrt_cex is not None}")
    if no_hrt_cex:
        print(f"    no_hrt: c={no_hrt_cex[0]}, reb={no_hrt_cex[1]}, test={no_hrt_cex[2]}, core={no_hrt_cex[3]}")
    print(f"  dropping hcr yields counterexample: {no_hcr_cex is not None}")
    if no_hcr_cex:
        print(f"    no_hcr: prior_hull_lo={no_hcr_cex[0]}, reb={no_hcr_cex[1]}, test={no_hcr_cex[2]}, core={no_hcr_cex[3]}")

# ---- 5. 两处主干缝隙实算 ----

def run_two_gaps():
    print("\n=== 5. Two Trunk Gaps Concrete Computations ===")
    # 缝隙 1: classifyTrend 承认两中枢紧挨的趋势 (prev.stop == z.start)，而 firstPoint 要求 prev.stop < z.start
    # 构造一个干净的 7 段下跌趋势：[20, 16, 19, 15, 10, 13, 9, 5]
    # 段 0: [20,16]↓, 段 1: [16,19]↑, 段 2: [19,15]↓ => z1 = [0, 3), core = [16, 19], zSegs (↓) = s0,s2 => zZone.hull = [15, 20]
    # 段 3: [15,10]↓? 等等要严格交替：段 2 是 ↓，段 3 须 ↑ 或先看下紧挨两枢：
    # 如果 z1 = [0, 3) 是 3 段 (↓, ↑, ↓)，z2 = [3, 6) 首段是 ↑：[20,16,19,15, ...]，那 s3 起点是 15，往上走就会与 z1.zZone.hull=[15,20] 重叠！
    # 所以在严格交替共端折线上，z1 要 4 段 (↓, ↑, ↓, ↑? 不，末段向下破低，比如 4 段 z1=[0,4): ↑,↓,↑,↓ 或 ↓,↑,↓,↑)：
    # 试试 4 段 z1 = [0, 4)：起点高，s0=[20,24]↑, s1=[24,21]↓, s2=[21,23]↑, s3=[23,19]↓?
    # 看 z1.zSegs：首段 s0 是 ↑，所以 zSegs = {s0=[20,24], s2=[21,23]}，z1.zZone.hull = [20, 24]！（注意 s3 是 ↓ 不在 zSegs 里，虽然 s3=[19,23] 触核 [21,23]！）
    # 接着 s4 = [19, 16]? 不，严格交替 s3 是 ↓，s4 须 ↑。反过来让 z1 首段是 ↓：
    # s0=[24,20]↓, s1=[20,23]↑, s2=[23,21]↓ => core=[21,23], zSegs={s0,s2}, hull=[20,24]
    # 再看 s3=[21,24]↑? 末点在 24。其实报告首例是 [30, 34, 26, 33, 20, 21, 19, 21, 16, 17, 14]！让我们先算这个首例，再找更短的！
    p_rep = [30, 34, 26, 33, 20, 21, 19, 21, 16, 17, 14]
    xs_rep = legs(p_rep)
    z1_adj = center_window(xs_rep, 0, 4)
    z2_adj = center_window(xs_rep, 4, 8)
    print(f"Gap 1 (report example): prices={p_rep}")
    print(f"  z1=[0,4): core={z1_adj.core}, zZone={z1_adj.z_zone_hull()}")
    print(f"  z2=[4,8): core={z2_adj.core}, zZone={z2_adj.z_zone_hull()}")
    print(f"  gapDown(z1.zZone, z2.zZone) = {gap_down(z1_adj.z_zone_hull(), z2_adj.z_zone_hull())}")
    f_adj = Finished(0, 10, (z1_adj, z2_adj))
    print(f"  check_finished(0, 10, [z1, z2]) = {check_finished(xs_rep, 0, 10, [z1_adj, z2_adj])}")
    print(f"  classify_trend = {classify_trend(f_adj)}")
    d_adj = make_decomp(xs_rep, [0, 10], [f_adj], [z1_adj, z2_adj], origin=10)
    print(f"  first_point(constTrue, 'up', 10) = {first_point(d_adj, const_true_judge, 'up', 10)}")
    print(f"  first_point(constTrue, 'down', 10) = {first_point(d_adj, const_true_judge, 'down', 10)}")

    # 找一个最短的严格交替共端折线示例（8 段！z1=[0,4), z2=[4,7), c=段7）
    # z1: s0=[20,24]↑, s1=[24,21]↓, s2=[21,23]↑, s3=[23,19]↓ (core=[21,23], zSegs={s0,s2}, zZone=[20,24])
    # 等一下 s3=[23,19]↓, 如果 s4 是 ↑：s4=[19,17] 不行。如果 s4=[19,15]↓ 不交替。
    # 试试 s3 降到 15：s0=[20,24]↑, s1=[24,21]↓, s2=[21,23]↑, s3=[23,15]↓ (zZone=[20,24]!)
    # 然后 z2=[4,7): s4=[15,18]↑, s5=[18,16]↓, s6=[16,19]↑ => core=[16,18], zSegs={s4,s6}, zZone=[15,19] < 20!
    # 再加末段 s7=[19,12]↓! 总共只要 8 段（9 个价格）！
    p_min = [20, 24, 21, 23, 15, 18, 16, 19, 12]
    xs_min = legs(p_min)
    zm1 = center_window(xs_min, 0, 4)
    zm2 = center_window(xs_min, 4, 7)
    fm = Finished(0, 8, (zm1, zm2))
    print(f"Gap 1 (minimal 8-seg alt example): prices={p_min}")
    print(f"  zm1=[0,4): core={zm1.core}, zZone={zm1.z_zone_hull()}")
    print(f"  zm2=[4,7): core={zm2.core}, zZone={zm2.z_zone_hull()}")
    print(f"  check_finished(0, 8, [zm1, zm2]) = {check_finished(xs_min, 0, 8, [zm1, zm2])}")
    print(f"  classify_trend = {classify_trend(fm)}")
    dm = make_decomp(xs_min, [0, 8], [fm], [zm1, zm2], origin=8)
    print(f"  first_point(constTrue, 'up', 8) = {first_point(dm, const_true_judge, 'up', 8)}")
    print(f"  any_four_signal(origin=8, constTrue, 8) = {any_four_signal(dm, const_true_judge, 8)}")
    print(f"  any_four_signal(origin=0, constTrue, 8) = {any_four_signal(dm.reorigin(0), const_true_judge, 8)}")
    print(f"  phase_at(origin=0, 8) = {phase_at(dm.reorigin(0), 8)}")

    # 缝隙 2: [0, 1, 0, 3, 2]
    xs_g2 = legs([0, 1, 0, 3, 2])
    zg2 = center_window(xs_g2, 0, 3)
    dg2 = make_decomp(xs_g2, [0], [], [zg2], origin=0, depth=1)
    print(f"\nGap 2 (minimal 4-seg example): prices=[0, 1, 0, 3, 2]")
    print(f"  z=[0,3): core={zg2.core}")
    print(f"  z.third_shape_at('up', xs, 2) = {zg2.third_shape_at('up', xs_g2, 2)}")
    print(f"  z.first_shape_index('up', xs) = {zg2.first_shape_index('up', xs_g2)}")
    print(f"  z.third_at('up', xs, 2) = {zg2.third_at('up', xs_g2, 2)}")
    print(f"  third_geometry(d, 'up', 4) = {third_geometry(dg2, 'up', 4)}")
    print(f"  third_point(d, 'up', 4) = {third_point(dg2, 'up', 4)}")
    print(f"  phase_at(d, 2) = {phase_at(dg2, 2)}, phase_at(d, 3) = {phase_at(dg2, 3)}, phase_at(d, 4) = {phase_at(dg2, 4)}")

if __name__ == "__main__":
    run_calibration()
    verify_r2_minimal_example()
    run_item7_exploration()
    run_strongest_third_test()
    run_two_gaps()
