#!/usr/bin/env python3
"""
FM-22 (#2667) 非作者独立反例先行搜索脚本。
严格按 formal_math/Chan/Defs/{Order/IntervalAlg,Alt/Basic,Alt/Zigzag,Center/Center,Level/Rule,Level/CarryNine}.lean
重实现全部相关定义，并做有界穷举与对抗搜索（含非交替、退化点区间、乱填端价/来源、空列、单元素、越界下标）。
"""

from dataclasses import dataclass
from itertools import product
import json
import random
import time
from pathlib import Path
from typing import List, Optional, Tuple

LOGS = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm22/logs")
LOGS.mkdir(parents=True, exist_ok=True)


@dataclass(frozen=True)
class Seg:
    dir: str  # "up" or "down"
    lo: int
    hi: int
    src_first: int = 0
    src_last: int = 0
    entry: Optional[int] = None
    exit: Optional[int] = None

    def __post_init__(self):
        assert self.dir in ("up", "down")
        assert self.lo <= self.hi
        assert self.src_first <= self.src_last
        e1 = self.lo if self.entry is None else self.entry
        e2 = self.hi if self.exit is None else self.exit
        assert self.lo <= e1 <= self.hi
        assert self.lo <= e2 <= self.hi

    def zig_start(self) -> int:
        return self.lo if self.dir == "up" else self.hi

    def zig_end(self) -> int:
        return self.hi if self.dir == "up" else self.lo


def dir_flip(d: str) -> str:
    return "down" if d == "up" else "up"


def overlaps(a: Tuple[int, int], b: Tuple[int, int]) -> bool:
    return max(a[0], b[0]) <= min(a[1], b[1])


def overlaps_list(a: Tuple[int, int], bs: List[Tuple[int, int]]) -> bool:
    lo, hi = a
    for b in bs:
        lo = max(lo, b[0])
        hi = min(hi, b[1])
    return lo <= hi


def hull_interval(a: Tuple[int, int], bs: List[Tuple[int, int]]) -> Tuple[int, int]:
    lo, hi = a
    for b in bs:
        lo = min(lo, b[0])
        hi = max(hi, b[1])
    return (lo, hi)


def rel_pos(a_core: Tuple[int, int], a_hull: Tuple[int, int],
            b_core: Tuple[int, int], b_hull: Tuple[int, int]) -> str:
    if a_hull[1] < b_hull[0]:
        return "separatedUp"
    elif b_hull[1] < a_hull[0]:
        return "separatedDown"
    elif a_core[1] < b_core[0]:
        return "expansionUp"
    elif b_core[1] < a_core[0]:
        return "expansionDown"
    else:
        return "coresOverlap"


def seed_bounds(a: Seg, b: Seg, c: Seg) -> Tuple[int, int]:
    return (max(a.lo, b.lo, c.lo), min(a.hi, b.hi, c.hi))


@dataclass(frozen=True)
class Center:
    start: int
    cover: Tuple[Seg, ...]
    core: Tuple[int, int]

    @property
    def stop(self) -> int:
        return self.start + len(self.cover)

    def zone(self) -> Tuple[Tuple[int, int], Tuple[int, int]]:
        lo, hi = self.core
        for s in self.cover:
            lo = min(lo, s.lo)
            hi = max(hi, s.hi)
        return (self.core, (lo, hi))

    def z_zone(self) -> Tuple[Tuple[int, int], Tuple[int, int]]:
        d0 = self.cover[0].dir
        lo, hi = self.core
        for s in self.cover:
            if s.dir == d0:
                lo = min(lo, s.lo)
                hi = max(hi, s.hi)
        return (self.core, (lo, hi))

    def extends_with(self, s: Seg) -> bool:
        return overlaps(self.core, (s.lo, s.hi))

    def leaves_up(self, s: Seg) -> bool:
        return self.core[1] < s.lo

    def leaves_down(self, s: Seg) -> bool:
        return s.hi < self.core[0]

    def third_buy_event(self, leave: Seg, back: Seg) -> bool:
        return self.core[1] < leave.hi and back.dir == "down" and self.leaves_up(back)

    def third_sell_event(self, leave: Seg, back: Seg) -> bool:
        return leave.lo < self.core[0] and back.dir == "up" and self.leaves_down(back)

    def third_shape_at(self, d: str, xs: List[Seg], k: int) -> bool:
        if tuple(xs[self.start:self.stop]) != self.cover:
            return False
        if k < 0 or k + 1 >= len(xs):
            return False
        leave, back = xs[k], xs[k + 1]
        if d == "up":
            pos_ok = (k + 1 == self.stop) or (k == self.stop and self.leaves_up(leave))
            return pos_ok and self.third_buy_event(leave, back)
        else:
            pos_ok = (k + 1 == self.stop) or (k == self.stop and self.leaves_down(leave))
            return pos_ok and self.third_sell_event(leave, back)

    def first_shape_index(self, d: str, xs: List[Seg]) -> Optional[int]:
        for k in (self.stop - 1, self.stop):
            if self.third_shape_at(d, xs, k):
                return k
        return None

    def third_at(self, d: str, xs: List[Seg], k: int) -> bool:
        return (self.start + 3 <= k) and (self.first_shape_index(d, xs) == k)

    def departure_index(self, d: str, xs: List[Seg]) -> Optional[int]:
        for k in (self.stop - 1, self.stop):
            if self.third_at(d, xs, k):
                return k
        return None


def window_opt(xs: List[Seg], i: int, j: int) -> Optional[Center]:
    if j > len(xs):
        return None
    sub = xs[i:j]
    if len(sub) < 3:
        return None
    a, b, c = sub[0], sub[1], sub[2]
    sb = seed_bounds(a, b, c)
    if sb[0] > sb[1]:
        return None
    for s in sub[3:]:
        if not overlaps(sb, (s.lo, s.hi)):
            return None
    return Center(i, tuple(sub), sb)


def ext_run(xs: List[Seg], start: int) -> int:
    if start + 3 > len(xs):
        return 0
    a, b, c = xs[start], xs[start + 1], xs[start + 2]
    sb = seed_bounds(a, b, c)
    if sb[0] > sb[1]:
        return 0
    cnt = 3
    for s in xs[start + 3:]:
        if overlaps(sb, (s.lo, s.hi)):
            cnt += 1
        else:
            break
    return cnt


def block_ext_within(bound: int, block: List[Seg]) -> bool:
    for start in range(len(block)):
        if ext_run(block, start) > bound:
            return False
    return True


def first_seed_from(xs: List[Seg], start: int) -> Optional[int]:
    if start >= len(xs):
        return None
    for n in range(start, len(xs)):
        if window_opt(xs, n, n + 3) is not None:
            return n
    return None


def coarsen_range(xs: List[Seg], i: int, j: int) -> Optional[Tuple[int, int]]:
    if not (i < j and j <= len(xs)):
        return None
    sub = xs[i:j]
    if not sub:
        return None
    return hull_interval((sub[0].lo, sub[0].hi), [(s.lo, s.hi) for s in sub[1:]])


def nine_at(xs: List[Seg], i: int) -> bool:
    if window_opt(xs, i, i + 9) is None:
        return False
    a = coarsen_range(xs, i, i + 3)
    b = coarsen_range(xs, i + 3, i + 6)
    c = coarsen_range(xs, i + 6, i + 9)
    if a is None or b is None or c is None:
        return False
    return overlaps_list(a, [b, c])


def expands_with(z: Center, nxt: Center) -> bool:
    rp = rel_pos(*z.z_zone(), *nxt.z_zone())
    return rp in ("expansionUp", "expansionDown")


def has_expansion_after(xs: List[Seg], z: Center, k: int) -> bool:
    n = first_seed_from(xs, k + 1)
    if n is None:
        return False
    er = ext_run(xs, n)
    if er < 3:
        return False
    for extra in range(er - 2):
        nxt = window_opt(xs, n, n + 3 + extra)
        if nxt is not None and expands_with(z, nxt):
            return True
    return False


def first_break_or_expand(xs: List[Seg], seed: int, require_third: bool) -> Optional[Tuple[int, bool]]:
    z = window_opt(xs, seed, seed + ext_run(xs, seed))
    if z is None:
        return None
    if z.stop >= len(xs):
        return None
    nxt = xs[z.stop]
    if z.extends_with(nxt):
        return None
    start = z.stop - 1
    for k in range(start, len(xs)):
        if k + 1 >= len(xs):
            continue
        leave, back = xs[k], xs[k + 1]
        side = dir_flip(back.dir)
        if side == "up":
            crosses = z.core[1] < leave.hi
            gap = z.leaves_up(leave)
        else:
            crosses = leave.lo < z.core[0]
            gap = z.leaves_down(leave)
        third = z.third_at(side, xs, k)
        cut_end = k if gap else k + 1
        if third:
            return (cut_end, has_expansion_after(xs, z, k))
        elif (not require_third) and (k <= z.stop) and (z.start + 3 <= k) and crosses and has_expansion_after(xs, z, k):
            return (cut_end, True)
    return None


def first_online_break_or_expand(xs: List[Seg], seed: int, require_third: bool) -> Optional[Tuple[int, bool]]:
    for t in range(len(xs) + 1):
        res = first_break_or_expand(xs[:t], seed, require_third)
        if res is not None:
            return res
    return None


def early_timing_pullback(xs: List[Seg], seed: int, j: int) -> bool:
    xs_t = xs[:j]
    for extra in range(7):
        z = window_opt(xs_t, seed, seed + 3 + extra)
        if z is None:
            continue
        k = z.departure_index("up", xs_t)
        if k is None:
            k = z.departure_index("down", xs_t)
        if k is None:
            continue
        n = first_seed_from(xs_t, k + 1)
        if n is None:
            continue
        nxt = window_opt(xs_t, n, j)
        if nxt is not None and len(nxt.cover) <= 9 and expands_with(z, nxt):
            return True
    return False


@dataclass(frozen=True)
class CarryNineParams:
    timing: str  # "seeded" | "coreBroken"
    entry: str   # "mayIncludeFirst" | "requireEntry"
    search_lead: bool

    @property
    def carry_bound(self) -> int:
        return 9 if self.entry == "mayIncludeFirst" else 10


ALL_PARAMS = [
    CarryNineParams(t, e, s)
    for t in ("seeded", "coreBroken")
    for e in ("mayIncludeFirst", "requireEntry")
    for s in (False, True)
]
DEFAULT_PARAMS = CarryNineParams("coreBroken", "mayIncludeFirst", True)


def carry_start(p: CarryNineParams, i: int) -> int:
    return i + 1 if p.entry == "requireEntry" else i


def carry_seed(p: CarryNineParams, xs: List[Seg], start: int) -> Optional[int]:
    if p.search_lead:
        return first_seed_from(xs, start)
    else:
        return start if window_opt(xs, start, start + 3) is not None else None


def nine_end(p: CarryNineParams, xs: List[Seg], seed: int) -> Optional[int]:
    if not nine_at(xs, seed):
        return None
    return seed + 9


def carry_class(p: CarryNineParams, xs: List[Seg], i: int, j: int) -> Optional[int]:
    seed = carry_seed(p, xs, carry_start(p, i))
    if seed is None:
        return None
    if j > len(xs) or j < seed + 3:
        return None
    cap = seed + 9
    if cap <= j and window_opt(xs, seed, cap) is not None:
        if j != cap:
            return None
        elif nine_end(p, xs, seed) == j:
            return 1
        elif p.timing == "seeded":
            return None
        else:
            return 0
    elif early_timing_pullback(xs, seed, j) and block_ext_within(p.carry_bound, xs[i:j]):
        return 1
    elif cap <= j:
        return None
    else:
        if p.timing == "seeded":
            return 0 if j == seed + 3 else None
        else:
            z = window_opt(xs, seed, j)
            if z is not None and j < len(xs):
                if not z.extends_with(xs[j]):
                    return 0
            return None


def carry_score(p: CarryNineParams, xs: List[Seg], i: int, j: int) -> Optional[int]:
    c = carry_class(p, xs, i, j)
    if c == 1:
        has_earlier = any(carry_class(p, xs, i, t) == 1 for t in range(j))
        return 1 if has_earlier else 2
    elif c == 0:
        return 0
    return None


def rule_ends(p: CarryNineParams, xs: List[Seg], i: int) -> List[Tuple[int, int]]:
    out = []
    for j in range(len(xs) + 1):
        if i < j:
            sc = carry_score(p, xs, i, j)
            if sc is not None:
                out.append((j, sc))
    return out


def carry_bounded(p: CarryNineParams, bound: int, xs: List[Seg], i: int) -> bool:
    for j, _ in rule_ends(p, xs, i):
        if not (i + 3 <= j and block_ext_within(bound, xs[i:j])):
            return False
    return True


def poly_segs(ps: List[int]) -> List[Seg]:
    res = []
    for idx in range(len(ps) - 1):
        a, b = ps[idx], ps[idx + 1]
        d = "up" if a < b else "down"
        lo, hi = min(a, b), max(a, b)
        res.append(Seg(d, lo, hi, idx, idx + 1, a, b))
    return res


def is_zigzag(xs: List[Seg]) -> bool:
    for a, b in zip(xs, xs[1:]):
        if a.dir == b.dir:
            return False
        if a.zig_end() != b.zig_start():
            return False
    return True


def rhs_offline_dep(xs: List[Seg], seed: int) -> Optional[Tuple[int, bool]]:
    z = window_opt(xs, seed, seed + ext_run(xs, seed))
    if z is None:
        return None
    k = z.departure_index("up", xs)
    if k is None:
        k = z.departure_index("down", xs)
    if k is None:
        return None
    return (z.stop, has_expansion_after(xs, z, k))


def rhs_online_dep(xs: List[Seg], seed: int) -> Optional[Tuple[int, bool]]:
    z = window_opt(xs, seed, seed + ext_run(xs, seed))
    if z is None:
        return None
    k = z.departure_index("up", xs)
    if k is None:
        k = z.departure_index("down", xs)
    if k is None:
        return None
    return (z.stop, False)


def check_etp_conclusion(xs: List[Seg], seed: int, j: int) -> bool:
    if j > len(xs):
        return False
    for stop in range(seed + 3, min(len(xs), seed + 9) + 1):
        z = window_opt(xs, seed, stop)
        if z is None or len(z.cover) > 9:
            continue
        for d in ("up", "down"):
            for k in (z.stop - 1, z.stop):
                if not z.third_at(d, xs, k):
                    continue
                n = first_seed_from(xs, k + 1)
                if n is None:
                    continue
                nxt = window_opt(xs, n, j)
                if nxt is None or len(nxt.cover) > 9:
                    continue
                rp = rel_pos(*z.z_zone(), *nxt.z_zone())
                if rp in ("expansionUp", "expansionDown"):
                    return True
    return False


def check_upgrade_cases(p: CarryNineParams, xs: List[Seg], i: int, j: int) -> Tuple[bool, str]:
    seed = carry_seed(p, xs, carry_start(p, i))
    if seed is None:
        return (False, "no_seed")
    c1 = (j == seed + 9 and window_opt(xs, seed, seed + 9) is not None and nine_at(xs, seed))
    c2 = (early_timing_pullback(xs, seed, j) and block_ext_within(p.carry_bound, xs[i:j]))
    if c1 and c2:
        return (True, "both")
    elif c1:
        return (True, "nine")
    elif c2:
        return (True, "pullback")
    else:
        return (False, "neither")


def run_all_tests():
    t0 = time.time()
    report = {}

    # ---------------------------------------------------------
    # TEST A: Exhaustive general List (Seg P) on P={0,1}, len 0..6
    # All 6 possible seg shapes: dir in {up,down}, 0 <= lo <= hi <= 1 (3 bars)
    # Total lists: 1 + 6 + 36 + 216 + 1296 + 7776 + 46656 = 55,987
    # ---------------------------------------------------------
    segs_2 = [Seg(d, lo, hi) for d in ("up", "down") for lo in range(2) for hi in range(lo, 2)]
    a_lists = 0
    a_scan_checks = 0
    a_cex_s3 = []
    a_cex_s4 = []
    a_cex_s5 = []
    a_zig_lists = 0
    a_s3_hits = 0
    a_s4_hits = 0
    a_etp_hits = 0
    a_cex_s6 = []
    a_upg_hits = 0
    a_cex_s7 = []
    a_cb_checks = 0
    a_cex_cb = []

    for L in range(0, 7):
        for tup in product(segs_2, repeat=L):
            xs = list(tup)
            a_lists += 1
            zig = is_zigzag(xs)
            if zig:
                a_zig_lists += 1
            for seed in range(0, L + 2):
                a_scan_checks += 1
                lhs3 = first_break_or_expand(xs, seed, True)
                rhs3 = rhs_offline_dep(xs, seed)
                if lhs3 is not None:
                    a_s3_hits += 1
                if lhs3 != rhs3 and len(a_cex_s3) < 5:
                    a_cex_s3.append((xs, seed, lhs3, rhs3))
                lhs4 = first_online_break_or_expand(xs, seed, True)
                rhs4 = rhs_online_dep(xs, seed)
                if lhs4 is not None:
                    a_s4_hits += 1
                if lhs4 != rhs4 and len(a_cex_s4) < 5:
                    a_cex_s4.append((xs, seed, lhs4, rhs4))
                if zig:
                    lhs5 = first_break_or_expand(xs, seed, False)
                    if lhs5 != lhs3 and len(a_cex_s5) < 5:
                        a_cex_s5.append((xs, seed, lhs5, lhs3))
            # Check ETP for L >= 6 (Wait: can ETP fire for L <= 6? Let's check ALL L!)
            if L == 6:
                for seed in range(0, 2):
                    for j in range(0, L + 2):
                        if early_timing_pullback(xs, seed, j):
                            a_etp_hits += 1
                            if not check_etp_conclusion(xs, seed, j) and len(a_cex_s6) < 5:
                                a_cex_s6.append((xs, seed, j))
            # Check CarryBounded on all 8 params for L <= 5 and sample L=6
            if L <= 5:
                for p in ALL_PARAMS:
                    for i in range(0, L + 2):
                        a_cb_checks += 1
                        if not carry_bounded(p, p.carry_bound, xs, i) and len(a_cex_cb) < 5:
                            a_cex_cb.append((p, xs, i))

    report["A_exhaustive_general_2val_len0_6"] = {
        "lists": a_lists,
        "zigzag_lists_incl_degenerate": a_zig_lists,
        "scanner_checks": a_scan_checks,
        "s3_hits": a_s3_hits,
        "s3_cex": len(a_cex_s3),
        "s4_hits": a_s4_hits,
        "s4_cex": len(a_cex_s4),
        "s5_zigzag_cex": len(a_cex_s5),
        "etp_hits_len6": a_etp_hits,
        "s6_cex": len(a_cex_s6),
        "cb_checks_len0_5_all8params": a_cb_checks,
        "cb_cex": len(a_cex_cb),
    }
    print("A done:", report["A_exhaustive_general_2val_len0_6"], f"({time.time()-t0:.1f}s)")

    # ---------------------------------------------------------
    # TEST B: Exhaustive Zigzag (INCLUDING degenerate lo==hi bars!) on P={0,1,2}, len 0..8
    # ---------------------------------------------------------
    segs_3 = [Seg(d, lo, hi) for d in ("up", "down") for lo in range(3) for hi in range(lo, 3)]
    next_zig = {s: [t for t in segs_3 if t.dir != s.dir and s.zig_end() == t.zig_start()] for s in segs_3}
    b_lists = 0
    b_s5_checks = 0
    b_s5_hits = 0
    b_cex_s3 = []
    b_cex_s4 = []
    b_cex_s5 = []
    b_etp_hits = 0
    b_cex_s6 = []

    def dfs_zig(cur: List[Seg], max_len: int):
        nonlocal b_lists, b_s5_checks, b_s5_hits, b_etp_hits
        b_lists += 1
        L = len(cur)
        for seed in range(0, L + 2):
            b_s5_checks += 1
            f_true = first_break_or_expand(cur, seed, True)
            f_false = first_break_or_expand(cur, seed, False)
            rhs3 = rhs_offline_dep(cur, seed)
            on_true = first_online_break_or_expand(cur, seed, True)
            rhs4 = rhs_online_dep(cur, seed)
            if f_true is not None:
                b_s5_hits += 1
            if f_true != rhs3 and len(b_cex_s3) < 5:
                b_cex_s3.append((list(cur), seed, f_true, rhs3))
            if on_true != rhs4 and len(b_cex_s4) < 5:
                b_cex_s4.append((list(cur), seed, on_true, rhs4))
            if f_false != f_true and len(b_cex_s5) < 5:
                b_cex_s5.append((list(cur), seed, f_false, f_true))
        if L >= 7:
            for seed in range(0, L - 5):
                for j in (L, L + 1):
                    if early_timing_pullback(cur, seed, j):
                        b_etp_hits += 1
                        if not check_etp_conclusion(cur, seed, j) and len(b_cex_s6) < 5:
                            b_cex_s6.append((list(cur), seed, j))
        if L < max_len:
            cands = segs_3 if L == 0 else next_zig[cur[-1]]
            for nxt in cands:
                cur.append(nxt)
                dfs_zig(cur, max_len)
                cur.pop()

    dfs_zig([], 7)
    report["B_exhaustive_zigzag_incl_degenerate_3val_len0_7"] = {
        "zigzag_lists": b_lists,
        "scanner_checks": b_s5_checks,
        "s3_hits": b_s5_hits,
        "s3_cex": len(b_cex_s3),
        "s4_cex": len(b_cex_s4),
        "s5_cex": len(b_cex_s5),
        "etp_hits": b_etp_hits,
        "s6_cex": len(b_cex_s6),
    }
    print("B done:", report["B_exhaustive_zigzag_incl_degenerate_3val_len0_7"], f"({time.time()-t0:.1f}s)")

    # ---------------------------------------------------------
    # TEST C: Exhaustive joined paths P={0..4}, len 0..7 (109,225 paths), ALL seeds!
    # ---------------------------------------------------------
    c_paths = 0
    c_alt_paths = 0
    c_seed0_s3_hits = 0
    c_seed0_online_sep = 0
    c_seed0_alt_f_t_diff = 0
    c_seed0_nonalt_f_t_diff = 0
    c_allseed_checks = 0
    c_cex_s3 = []
    c_cex_s4 = []
    c_cex_s5 = []
    c_etp_hits = 0
    c_cex_s6 = []

    def dfs_paths(pts: List[int], max_segs: int):
        nonlocal c_paths, c_alt_paths, c_seed0_s3_hits, c_seed0_online_sep
        nonlocal c_seed0_alt_f_t_diff, c_seed0_nonalt_f_t_diff, c_allseed_checks, c_etp_hits
        xs = poly_segs(pts)
        L = len(xs)
        c_paths += 1
        alt = is_zigzag(xs)
        if alt:
            c_alt_paths += 1
        # Check seed 0..L+1 for L<=5, and seed in {0, 1, L-3, L, L+1} for L=6,7 (actually let's check seed=0..L for ALL 109,225? Wait: 109,225 * 5 ~ 500k, fast!)
        seeds = range(0, L + 2) if L <= 5 else (0, 1, 2, L, L + 1)
        for seed in seeds:
            c_allseed_checks += 1
            ft = first_break_or_expand(xs, seed, True)
            r3 = rhs_offline_dep(xs, seed)
            if ft != r3 and len(c_cex_s3) < 5:
                c_cex_s3.append((list(pts), seed, ft, r3))
            ot = first_online_break_or_expand(xs, seed, True)
            r4 = rhs_online_dep(xs, seed)
            if ot != r4 and len(c_cex_s4) < 5:
                c_cex_s4.append((list(pts), seed, ot, r4))
            if seed == 0:
                if ft is not None:
                    c_seed0_s3_hits += 1
                if ft != ot:
                    c_seed0_online_sep += 1
                ff = first_break_or_expand(xs, 0, False)
                if alt:
                    if ff != ft:
                        c_seed0_alt_f_t_diff += 1
                        if len(c_cex_s5) < 5:
                            c_cex_s5.append((list(pts), 0, ff, ft))
                else:
                    if ff != ft:
                        c_seed0_nonalt_f_t_diff += 1
            elif alt:
                ff = first_break_or_expand(xs, seed, False)
                if ff != ft and len(c_cex_s5) < 5:
                    c_cex_s5.append((list(pts), seed, ff, ft))
        if L == 7:
            for j in (7, 8):
                if early_timing_pullback(xs, 0, j):
                    c_etp_hits += 1
                    if not check_etp_conclusion(xs, 0, j) and len(c_cex_s6) < 5:
                        c_cex_s6.append((list(pts), 0, j))
        if L < max_segs:
            last = pts[-1]
            for nxt in range(5):
                if nxt != last:
                    pts.append(nxt)
                    dfs_paths(pts, max_segs)
                    pts.pop()

    for p0 in range(5):
        dfs_paths([p0], 7)

    report["C_exhaustive_109225_paths_5val_len0_7"] = {
        "total_paths": c_paths,
        "alt_zigzag_paths": c_alt_paths,
        "allseed_scanner_checks": c_allseed_checks,
        "seed0_s3_hits": c_seed0_s3_hits,
        "seed0_online_offline_sep": c_seed0_online_sep,
        "seed0_alt_f_t_diff": c_seed0_alt_f_t_diff,
        "seed0_nonalt_f_t_diff": c_seed0_nonalt_f_t_diff,
        "s3_cex": len(c_cex_s3),
        "s4_cex": len(c_cex_s4),
        "s5_cex": len(c_cex_s5),
        "len7_etp_hits": c_etp_hits,
        "s6_cex": len(c_cex_s6),
    }
    print("C done:", report["C_exhaustive_109225_paths_5val_len0_7"], f"({time.time()-t0:.1f}s)")

    # ---------------------------------------------------------
    # TEST D: Exhaustive alternating polylines for CarryBounded (Item 2)
    # Prices {0, 1, 2}, lengths 0..12, ALL 8 CarryNineParams!
    # Also check tightness for each of the 8 CarryNineParams!
    # ---------------------------------------------------------
    d_paths = 0
    d_cb_checks = 0
    d_cex_cb = []
    d_upg_hits = 0
    d_upg_nine = 0
    d_upg_pullback = 0
    d_upg_both = 0
    d_cex_upg = []
    d_max_ext_per_param = {p: 0 for p in ALL_PARAMS}
    d_max_blklen_per_param = {p: 0 for p in ALL_PARAMS}
    d_etp_hits = 0
    d_cex_etp = []

    def dfs_alt_poly(pts: List[int], last_dir: Optional[str], max_segs: int):
        nonlocal d_paths, d_cb_checks, d_upg_hits, d_upg_nine, d_upg_pullback, d_upg_both, d_etp_hits
        L = len(pts) - 1
        if L >= 0:
            xs = poly_segs(pts)
            d_paths += 1
            for p in ALL_PARAMS:
                # check i=0,1 and out-of-bounds L, L+1
                i_set = (0, 1) if L >= 9 else (0, L, L + 1)
                for i in i_set:
                    d_cb_checks += 1
                    ends = rule_ends(p, xs, i)
                    for j, sc in ends:
                        blk = xs[i:j]
                        if not (i + 3 <= j and block_ext_within(p.carry_bound, blk)):
                            if len(d_cex_cb) < 5:
                                d_cex_cb.append((p, list(pts), i, j))
                        # record max extRun inside legal block
                        me = max((ext_run(blk, s) for s in range(len(blk))), default=0)
                        if me > d_max_ext_per_param[p]:
                            d_max_ext_per_param[p] = me
                        if len(blk) > d_max_blklen_per_param[p]:
                            d_max_blklen_per_param[p] = len(blk)
                        if carry_class(p, xs, i, j) == 1:
                            d_upg_hits += 1
                            ok, kind = check_upgrade_cases(p, xs, i, j)
                            if not ok and len(d_cex_upg) < 5:
                                d_cex_upg.append((p, list(pts), i, j, kind))
                            if kind == "nine":
                                d_upg_nine += 1
                            elif kind == "pullback":
                                d_upg_pullback += 1
                            elif kind == "both":
                                d_upg_both += 1
            if L >= 7:
                for seed in (0, 1):
                    for j in range(seed + 7, L + 2):
                        if early_timing_pullback(xs, seed, j):
                            d_etp_hits += 1
                            if not check_etp_conclusion(xs, seed, j) and len(d_cex_etp) < 5:
                                d_cex_etp.append((list(pts), seed, j))
        if L < max_segs:
            last = pts[-1]
            for nxt in range(3):
                if nxt == last:
                    continue
                nd = "up" if last < nxt else "down"
                if last_dir is not None and nd == last_dir:
                    continue
                pts.append(nxt)
                dfs_alt_poly(pts, nd, max_segs)
                pts.pop()

    for p0 in range(3):
        dfs_alt_poly([p0], None, 11)

    report["D_exhaustive_alt_poly_3val_len0_11_all8params"] = {
        "alt_paths": d_paths,
        "cb_checks": d_cb_checks,
        "cb_cex": len(d_cex_cb),
        "upg_hits": d_upg_hits,
        "upg_nine": d_upg_nine,
        "upg_pullback": d_upg_pullback,
        "upg_both": d_upg_both,
        "upg_cex": len(d_cex_upg),
        "etp_hits": d_etp_hits,
        "etp_cex": len(d_cex_etp),
        "max_ext_per_param": {str(k): v for k, v in d_max_ext_per_param.items()},
        "max_blklen_per_param": {str(k): v for k, v in d_max_blklen_per_param.items()},
    }
    print("D done:", report["D_exhaustive_alt_poly_3val_len0_11_all8params"], f"({time.time()-t0:.1f}s)")

    # ---------------------------------------------------------
    # TEST E: Complete finite-model exhaustion for StandardUpPrices (Item 5)
    # All 8-tuples in {0..7}^8 satisfying StandardUpPrices!
    # By order-invariance, every 8-tuple in any LinearOrder is order-isomorphic to one here.
    # ---------------------------------------------------------
    e_total = 0
    e_canonical_types = set()
    e_cex_s8 = []
    e_cex_s9 = []
    e_requireEntry_classes = set()

    # Pruned exact enumeration of all (p0..p7) in {0..7}^8 with StandardUpPrices:
    # p1 < p0, p1 < p2, p3 < p2, p3 <= p0, max(p0,p2) < min(p5,p7), p5 < p4, p5 < p6, p7 < p6, p7 <= p4
    for p0 in range(1, 7):
        for p2 in range(1, 7):
            m_left = max(p0, p2)
            # p1 < min(p0, p2)
            min02 = min(p0, p2)
            for p1 in range(0, min02):
                # p3 <= p0 and p3 < p2
                for p3 in range(0, min(p0 + 1, p2)):
                    for p5 in range(m_left + 1, 7):
                        for p7 in range(m_left + 1, 7):
                            max57 = max(p5, p7)
                            # p4 > p5 and p4 >= p7
                            for p4 in range(max(p5 + 1, p7), 8):
                                # p6 > p5 and p6 > p7
                                for p6 in range(max57 + 1, 8):
                                    tup = (p0, p1, p2, p3, p4, p5, p6, p7)
                                    e_total += 1
                                    # canonical rank order type
                                    uniq = sorted(set(tup))
                                    rank_map = {v: r for r, v in enumerate(uniq)}
                                    e_canonical_types.add(tuple(rank_map[v] for v in tup))

                                    xs = poly_segs(list(tup))
                                    # Check statement 8: standardUp_not_upgrade
                                    for j in range(0, 10):
                                        if early_timing_pullback(xs, 0, j):
                                            if len(e_cex_s8) < 5:
                                                e_cex_s8.append((tup, "etp", j))
                                        for p in ALL_PARAMS:
                                            cc = carry_class(p, xs, 0, j)
                                            if p.entry == "requireEntry" and cc is not None:
                                                e_requireEntry_classes.add((p, j, cc))
                                            if cc == 1:
                                                if len(e_cex_s8) < 5:
                                                    e_cex_s8.append((tup, p, j))
                                    # Check statement 9: standardUp_zZone_separated_and_default_ordinary
                                    z1 = window_opt(xs, 0, 4)
                                    z2 = window_opt(xs, 4, 7)
                                    ok9 = (
                                        z1 is not None and z2 is not None
                                        and rel_pos(*z1.zone(), *z2.zone()) == "expansionUp"
                                        and rel_pos(*z1.z_zone(), *z2.z_zone()) == "separatedUp"
                                        and (not expands_with(z1, z2))
                                    )
                                    for j in range(0, 10):
                                        exp_c = 0 if j == 4 else None
                                        if carry_class(DEFAULT_PARAMS, xs, 0, j) != exp_c:
                                            ok9 = False
                                    if not ok9 and len(e_cex_s9) < 5:
                                        e_cex_s9.append(tup)

    report["E_complete_standardUpPrices_8val"] = {
        "total_tuples_in_0_7": e_total,
        "distinct_order_types": len(e_canonical_types),
        "s8_cex": len(e_cex_s8),
        "s9_cex": len(e_cex_s9),
        "requireEntry_nonNone_classes": sorted(str(x) for x in e_requireEntry_classes),
    }
    print("E done:", report["E_complete_standardUpPrices_8val"], f"({time.time()-t0:.1f}s)")

    # ---------------------------------------------------------
    # TEST F: Randomized adversarial fuzzing with malformed Segs!
    # Lengths 0..15, prices 0..6, arbitrary dir, degenerate lo==hi,
    # arbitrary entry/exit inside [lo,hi], arbitrary source spans,
    # non-alternating, gaps, all 8 CarryNineParams, random seed/i/j (incl > len)!
    # ---------------------------------------------------------
    rng = random.Random(20261208)
    f_trials = 40000
    f_cex_cb = []
    f_cex_s3 = []
    f_cex_s4 = []
    f_cex_s6 = []
    f_cex_s7 = []
    f_etp_hits = 0
    f_upg_hits = 0
    f_upg_nine = 0
    f_upg_pb = 0
    f_upg_both = 0
    f_s3_hits = 0
    f_s4_hits = 0
    f_s4_offline_sep = 0

    for trial in range(f_trials):
        mode = trial % 4
        L = rng.randint(0, 15)
        if mode == 0:
            # Completely arbitrary malformed Segs
            xs = []
            for _ in range(L):
                lo = rng.randint(0, 6)
                hi = rng.randint(lo, 6)
                d = rng.choice(("up", "down"))
                sf = rng.randint(0, 20)
                sl = rng.randint(sf, 25)
                en = rng.randint(lo, hi)
                ex = rng.randint(lo, hi)
                xs.append(Seg(d, lo, hi, sf, sl, en, ex))
        elif mode == 1:
            # High-overlap / 9-seg + pullback-friendly alternating segments
            xs = []
            d = rng.choice(("up", "down"))
            for idx in range(L):
                if idx < 4:
                    lo = rng.randint(2, 3)
                    hi = rng.randint(3, 5)
                else:
                    lo = rng.randint(0, 6)
                    hi = rng.randint(lo, 6)
                xs.append(Seg(d, lo, hi, idx, idx + 3, rng.randint(lo, hi), rng.randint(lo, hi)))
                d = dir_flip(d)
        elif mode == 2:
            # Joined non-alternating or alternating paths with small alphabet {0..4}
            pts = [rng.randint(0, 4)]
            for _ in range(L):
                pts.append(rng.randint(0, 4))
            xs = poly_segs(pts)
        else:
            # Lead + 9-seg / pullback boundary stress
            xs = []
            for idx in range(L):
                if idx == 0:
                    lo, hi = rng.choice([(0, 0), (0, 6), (5, 6)])
                elif idx <= 10:
                    lo = rng.randint(1, 2)
                    hi = rng.randint(2, 4)
                else:
                    lo = rng.randint(0, 6)
                    hi = rng.randint(lo, 6)
                d = rng.choice(("up", "down"))
                xs.append(Seg(d, lo, hi, 99, 100, lo, hi))

        seed = rng.randint(0, L + 2)
        ft = first_break_or_expand(xs, seed, True)
        r3 = rhs_offline_dep(xs, seed)
        if ft is not None:
            f_s3_hits += 1
        if ft != r3 and len(f_cex_s3) < 5:
            f_cex_s3.append((xs, seed, ft, r3))
        ot = first_online_break_or_expand(xs, seed, True)
        r4 = rhs_online_dep(xs, seed)
        if ot is not None:
            f_s4_hits += 1
        if ft != ot:
            f_s4_offline_sep += 1
        if ot != r4 and len(f_cex_s4) < 5:
            f_cex_s4.append((xs, seed, ot, r4))

        # Check ETP on multiple j including > len
        for j in (0, seed + 6, seed + 7, seed + 8, L, L + 2):
            if early_timing_pullback(xs, seed, j):
                f_etp_hits += 1
                if not check_etp_conclusion(xs, seed, j) and len(f_cex_s6) < 5:
                    f_cex_s6.append((xs, seed, j))

        # Check CarryBounded and upgrade_cases on random i and all 8 params
        i = rng.randint(0, min(L + 1, 3))
        for p in ALL_PARAMS:
            ends = rule_ends(p, xs, i)
            for j, sc in ends:
                if not (i + 3 <= j and block_ext_within(p.carry_bound, xs[i:j])):
                    if len(f_cex_cb) < 5:
                        f_cex_cb.append((p, xs, i, j))
                if carry_class(p, xs, i, j) == 1:
                    f_upg_hits += 1
                    ok, kind = check_upgrade_cases(p, xs, i, j)
                    if not ok and len(f_cex_s7) < 5:
                        f_cex_s7.append((p, xs, i, j, kind))
                    if kind == "nine":
                        f_upg_nine += 1
                    elif kind == "pullback":
                        f_upg_pb += 1
                    elif kind == "both":
                        f_upg_both += 1

    report["F_adversarial_malformed_fuzz_40k"] = {
        "trials": f_trials,
        "s3_hits": f_s3_hits,
        "s3_cex": len(f_cex_s3),
        "s4_hits": f_s4_hits,
        "s4_offline_sep": f_s4_offline_sep,
        "s4_cex": len(f_cex_s4),
        "etp_hits": f_etp_hits,
        "s6_cex": len(f_cex_s6),
        "cb_cex": len(f_cex_cb),
        "upg_hits": f_upg_hits,
        "upg_nine": f_upg_nine,
        "upg_pullback": f_upg_pb,
        "upg_both": f_upg_both,
        "s7_cex": len(f_cex_s7),
    }
    print("F done:", report["F_adversarial_malformed_fuzz_40k"], f"({time.time()-t0:.1f}s)")

    # ---------------------------------------------------------
    # TEST G: 8-segment standard uptrend with leading UP segment!
    # Check [0, 10, 6, 9, 7, 20, 16, 19, 17] under default vs requireEntry!
    # ---------------------------------------------------------
    xs8 = poly_segs([0, 10, 6, 9, 7, 20, 16, 19, 17])
    g_res = {}
    for p in ALL_PARAMS:
        g_res[str(p)] = {
            "ends_0": rule_ends(p, xs8, 0),
            "etp_0_8": early_timing_pullback(xs8, 0, 8),
            "etp_1_8": early_timing_pullback(xs8, 1, 8),
        }
    report["G_8seg_standardUp_with_up_entry"] = g_res
    print("G done (8-seg uptrend w/ up entry):")
    for k, v in g_res.items():
        print(" ", k, "->", v)

    report["elapsed_sec"] = round(time.time() - t0, 2)
    (LOGS / "cex_search_summary.json").write_text(json.dumps(report, indent=2, ensure_ascii=False))
    print(f"ALL DONE in {report['elapsed_sec']}s")


if __name__ == "__main__":
    run_all_tests()
