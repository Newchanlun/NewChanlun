#!/usr/bin/env python3
"""
FM-23 (#2668) 独立反例先行有界穷举脚本。
严格按主干 commit 93e86d558563463f1765b880ae1eb91b454ee6b6 的 Chan/Defs/Level/* 语义实现，
包含退化区间 (lo = hi)、乱填 entry/exit/source、乱填 past、空输入、单元素输入、越界下标及怪异 sub 规则。
"""
from dataclasses import dataclass
from itertools import product
import random
import sys
from typing import Callable, List, Optional, Tuple

@dataclass(frozen=True)
class Seg:
    dir: str      # 'up' or 'down'
    lo: int
    hi: int
    src_first: int = 0
    src_last: int = 0
    entry: int = 0
    exit: int = 0

    def zig_start(self) -> int:
        return self.lo if self.dir == 'up' else self.hi

    def zig_end(self) -> int:
        return self.hi if self.dir == 'up' else self.lo

def flip(d: str) -> str:
    return 'down' if d == 'up' else 'up'

def overlaps(a_lo: int, a_hi: int, b_lo: int, b_hi: int) -> bool:
    return max(a_lo, b_lo) <= min(a_hi, b_hi)

def overlaps_list(bars: List[Tuple[int, int]]) -> bool:
    if not bars:
        return False
    lo = bars[0][0]
    hi = bars[0][1]
    for b_lo, b_hi in bars[1:]:
        lo = max(lo, b_lo)
        hi = min(hi, b_hi)
    return lo <= hi

def hull_interval(bars: List[Tuple[int, int]]) -> Tuple[int, int]:
    lo = bars[0][0]
    hi = bars[0][1]
    for b_lo, b_hi in bars[1:]:
        lo = min(lo, b_lo)
        hi = max(hi, b_hi)
    return (lo, hi)

def list_extract(xs: List[Seg], i: int, j: int) -> List[Seg]:
    if j <= i:
        return []
    return xs[i:j]

@dataclass(frozen=True)
class Center:
    start: int
    cover: Tuple[Seg, ...]
    core_lo: int
    core_hi: int

    @property
    def stop(self) -> int:
        return self.start + len(self.cover)

    def extends_with(self, s: Seg) -> bool:
        return overlaps(self.core_lo, self.core_hi, s.lo, s.hi)

    def leaves_up(self, s: Seg) -> bool:
        return self.core_hi < s.lo

    def leaves_down(self, s: Seg) -> bool:
        return s.hi < self.core_lo

    def z_zone(self) -> Tuple[int, int, int, int]:
        # returns (core_lo, core_hi, hull_lo, hull_hi)
        a_dir = self.cover[0].dir
        h_lo, h_hi = self.core_lo, self.core_hi
        for s in self.cover:
            if s.dir == a_dir:
                h_lo = min(h_lo, s.lo)
                h_hi = max(h_hi, s.hi)
        return (self.core_lo, self.core_hi, h_lo, h_hi)

def seed_bounds(a: Seg, b: Seg, c: Seg) -> Tuple[int, int]:
    return (max(a.lo, b.lo, c.lo), min(a.hi, b.hi, c.hi))

def window_opt(xs: List[Seg], i: int, j: int) -> Optional[Center]:
    if j > len(xs):
        return None
    sub = list_extract(xs, i, j)
    if len(sub) < 3:
        return None
    c_lo, c_hi = seed_bounds(sub[0], sub[1], sub[2])
    if c_lo > c_hi:
        return None
    for s in sub[3:]:
        if not overlaps(c_lo, c_hi, s.lo, s.hi):
            return None
    return Center(i, tuple(sub), c_lo, c_hi)

def ext_run(xs: List[Seg], start: int) -> int:
    sub = xs[start:]
    if len(sub) < 3:
        return 0
    c_lo, c_hi = seed_bounds(sub[0], sub[1], sub[2])
    if c_lo > c_hi:
        return 0
    cnt = 3
    for s in sub[3:]:
        if overlaps(c_lo, c_hi, s.lo, s.hi):
            cnt += 1
        else:
            break
    return cnt

def block_ext_within(bound: int, block: List[Seg]) -> bool:
    return all(ext_run(block, st) <= bound for st in range(len(block)))

def first_seed_from(xs: List[Seg], start: int) -> Optional[int]:
    n_iter = max(0, len(xs) - start)
    for off in range(n_iter):
        pos = start + off
        if window_opt(xs, pos, pos + 3) is not None:
            return pos
    return None

def rel_pos(a: Tuple[int, int, int, int], b: Tuple[int, int, int, int]) -> str:
    ac_lo, ac_hi, ah_lo, ah_hi = a
    bc_lo, bc_hi, bh_lo, bh_hi = b
    if ah_hi < bh_lo:
        return 'separatedUp'
    if bh_hi < ah_lo:
        return 'separatedDown'
    if ac_hi < bc_lo:
        return 'expansionUp'
    if bc_hi < ac_lo:
        return 'expansionDown'
    return 'coresOverlap'

def expands_with(z: Center, nxt: Center) -> bool:
    return rel_pos(z.z_zone(), nxt.z_zone()) in ('expansionUp', 'expansionDown')

def third_buy_event(z: Center, leave: Seg, back: Seg) -> bool:
    return z.core_hi < leave.hi and back.dir == 'down' and z.leaves_up(back)

def third_sell_event(z: Center, leave: Seg, back: Seg) -> bool:
    return leave.lo < z.core_lo and back.dir == 'up' and z.leaves_down(back)

def third_shape_at(z: Center, d: str, xs: List[Seg], k: int) -> bool:
    if tuple(list_extract(xs, z.start, z.stop)) != z.cover:
        return False
    if k >= len(xs) or k + 1 >= len(xs):
        return False
    leave = xs[k]
    back = xs[k + 1]
    if d == 'up':
        return (k + 1 == z.stop or (k == z.stop and z.leaves_up(leave))) and third_buy_event(z, leave, back)
    else:
        return (k + 1 == z.stop or (k == z.stop and z.leaves_down(leave))) and third_sell_event(z, leave, back)

def first_shape_index(z: Center, d: str, xs: List[Seg]) -> Optional[int]:
    for cand in (max(0, z.stop - 1), z.stop):
        if third_shape_at(z, d, xs, cand):
            return cand
    return None

def third_at(z: Center, d: str, xs: List[Seg], k: int) -> bool:
    return z.start + 3 <= k and first_shape_index(z, d, xs) == k

def departure_index(z: Center, d: str, xs: List[Seg]) -> Optional[int]:
    for cand in (max(0, z.stop - 1), z.stop):
        if third_at(z, d, xs, cand):
            return cand
    return None

def has_expansion_after(xs: List[Seg], z: Center, k: int) -> bool:
    n = first_seed_from(xs, k + 1)
    if n is None:
        return False
    er = ext_run(xs, n)
    for extra in range(max(0, er - 2)):
        nxt = window_opt(xs, n, n + 3 + extra)
        if nxt is not None and expands_with(z, nxt):
            return True
    return False

def first_break_or_expand(xs: List[Seg], seed: int, require_third: bool) -> Optional[Tuple[int, bool]]:
    er = ext_run(xs, seed)
    z = window_opt(xs, seed, seed + er)
    if z is None:
        return None
    if z.stop >= len(xs):
        return None
    nxt = xs[z.stop]
    if z.extends_with(nxt):
        return None
    start = max(0, z.stop - 1)
    for off in range(max(0, len(xs) - start)):
        k = start + off
        if k >= len(xs) or k + 1 >= len(xs):
            continue
        leave = xs[k]
        back = xs[k + 1]
        d = flip(back.dir)
        if d == 'up':
            crosses = z.core_hi < leave.hi
            gap = z.leaves_up(leave)
        else:
            crosses = leave.lo < z.core_lo
            gap = z.leaves_down(leave)
        third = third_at(z, d, xs, k)
        cut_end = k if gap else k + 1
        if third:
            return (cut_end, has_expansion_after(xs, z, k))
        elif (not require_third) and k <= z.stop and z.start + 3 <= k and crosses and has_expansion_after(xs, z, k):
            return (cut_end, True)
    return None

def first_online_break_or_expand(xs: List[Seg], seed: int, require_third: bool) -> Optional[Tuple[int, bool]]:
    for t in range(len(xs) + 1):
        res = first_break_or_expand(xs[:t], seed, require_third)
        if res is not None:
            return res
    return None

def completes_uncapped(xs: List[Seg], i: int, j: int) -> bool:
    seed = first_seed_from(xs, i)
    if seed is None:
        return False
    res = first_online_break_or_expand(xs, seed, False)
    return res is not None and res[0] == j

def coarsen(xs: List[Seg], i: int, j: int) -> Optional[Seg]:
    if not (i < j and j <= len(xs)):
        return None
    sub = list_extract(xs, i, j)
    if not sub:
        return None
    h_lo, h_hi = hull_interval([(s.lo, s.hi) for s in sub])
    sf = min(s.src_first for s in sub)
    sl = max(s.src_last for s in sub)
    return Seg(sub[0].dir, h_lo, h_hi, sf, sl, sub[0].entry, sub[-1].exit)

def nine_at(xs: List[Seg], i: int) -> bool:
    if window_opt(xs, i, i + 9) is None:
        return False
    a = coarsen(xs, i, i + 3)
    b = coarsen(xs, i + 3, i + 6)
    c = coarsen(xs, i + 6, i + 9)
    if a is None or b is None or c is None:
        return False
    return overlaps_list([(a.lo, a.hi), (b.lo, b.hi), (c.lo, c.hi)])

def early_timing_pullback(xs: List[Seg], seed: int, j: int) -> bool:
    xs_t = xs[:j]
    for extra in range(7):
        z = window_opt(xs_t, seed, seed + 3 + extra)
        if z is None:
            continue
        k = departure_index(z, 'up', xs_t)
        if k is None:
            k = departure_index(z, 'down', xs_t)
        if k is None:
            continue
        n = first_seed_from(xs_t, k + 1)
        if n is None:
            continue
        nxt = window_opt(xs_t, n, j)
        if nxt is not None and len(nxt.cover) <= 9 and expands_with(z, nxt):
            return True
    return False

def carry_class_default(xs: List[Seg], i: int, j: int) -> Optional[int]:
    seed = first_seed_from(xs, i)
    if seed is None or j > len(xs) or j < seed + 3:
        return None
    cap = seed + 9
    if cap <= j and window_opt(xs, seed, cap) is not None:
        if j != cap:
            return None
        elif nine_at(xs, seed):
            return 1
        else:
            return 0
    elif early_timing_pullback(xs, seed, j) and block_ext_within(9, list_extract(xs, i, j)):
        return 1
    elif cap <= j:
        return None
    else:
        z = window_opt(xs, seed, j)
        if z is not None and j < len(xs) and (not z.extends_with(xs[j])):
            return 0
        return None

def carry_score_default(xs: List[Seg], i: int, j: int) -> Optional[int]:
    cls = carry_class_default(xs, i, j)
    if cls == 1:
        earlier = any(carry_class_default(xs, i, t) == 1 for t in range(j))
        return 1 if earlier else 2
    elif cls == 0:
        return 0
    return None

def carry_confirmed_default(xs: List[Seg], i: int, j: int) -> bool:
    sc = carry_score_default(xs, i, j)
    if sc == 2:
        return True
    seed = first_seed_from(xs, i)
    at_cap = (seed is not None and j == seed + 9 and window_opt(xs, seed, j) is not None)
    if at_cap and not any(carry_class_default(xs, i, t) == 1 for t in range(j)):
        return True
    return False

class BlockRule:
    def __init__(self, name: str, rank_fn: Callable, conf_fn: Callable):
        self.name = name
        self.rank = rank_fn
        self.confirmed = conf_fn

    def ends(self, k: int, xs: List[Seg], past: List[int], i: int) -> List[Tuple[int, int]]:
        res = []
        for j in range(len(xs) + 1):
            if i < j:
                sc = self.rank(k, xs, past, i, j)
                if sc is not None:
                    res.append((j, sc))
        return res

    def preferred(self, k: int, xs: List[Seg], past: List[int], i: int, j: int) -> bool:
        sc = self.rank(k, xs, past, i, j)
        if sc is None:
            return False
        if not (i < j and j <= len(xs)):
            return False
        return all(p[1] <= sc for p in self.ends(k, xs, past, i))

    def carry_bounded(self, bound: int, k: int, xs: List[Seg], past: List[int], i: int) -> bool:
        for j, _ in self.ends(k, xs, past, i):
            if not (i + 3 <= j and block_ext_within(bound, list_extract(xs, i, j))):
                return False
        return True

    def block_length_bounded(self, bound: int, k: int, xs: List[Seg], past: List[int], i: int) -> bool:
        for j, _ in self.ends(k, xs, past, i):
            if not (j - i <= bound):
                return False
        return True

r_nocap = BlockRule(
    "noCapRule",
    lambda k, xs, past, i, j: 0 if completes_uncapped(xs, i, j) else None,
    lambda k, xs, past, i, j: completes_uncapped(xs, i, j),
)

r_carry = BlockRule(
    "carryNineDefault",
    lambda k, xs, past, i, j: carry_score_default(xs, i, j),
    lambda k, xs, past, i, j: carry_confirmed_default(xs, i, j),
)

r_silent = BlockRule(
    "silentRule",
    lambda k, xs, past, i, j: None,
    lambda k, xs, past, i, j: False,
)

def make_same_level(at_depth: int, sub: BlockRule) -> BlockRule:
    def rk(k, xs, past, i, j):
        if k < at_depth:
            return sub.rank(k, xs, past, i, j)
        if k == at_depth and j == i + 3 and window_opt(xs, i, j) is not None:
            return 0
        return None
    def cf(k, xs, past, i, j):
        if k < at_depth:
            return sub.confirmed(k, xs, past, i, j)
        return k == at_depth and j == i + 3 and window_opt(xs, i, j) is not None
    return BlockRule(f"sameLevel({at_depth},{sub.name})", rk, cf)

r_same0 = make_same_level(0, r_nocap)

# Weird / adversarial sub-rules
r_bad_len1 = BlockRule(
    "badLen1",
    lambda k, xs, past, i, j: 0 if (j == i + 1 and j <= len(xs)) else None,
    lambda k, xs, past, i, j: False,
)
r_past_dep = BlockRule(
    "pastDep",
    lambda k, xs, past, i, j: 0 if (len(past) % 2 == 0 and j == i + 3 and window_opt(xs, i, j) is not None) else None,
    lambda k, xs, past, i, j: len(past) % 2 == 0 and j == i + 3 and window_opt(xs, i, j) is not None,
)
r_depth_mod2 = BlockRule(
    "depthMod2",
    lambda k, xs, past, i, j: 0 if (k % 2 == 0 and j == i + 3 and window_opt(xs, i, j) is not None) else None,
    lambda k, xs, past, i, j: k % 2 == 0 and j == i + 3 and window_opt(xs, i, j) is not None,
)

def local_canonical_cuts(r: BlockRule, xs: List[Seg]) -> Tuple[List[List[int]], bool]:
    """返回 (cuts, is_legacy_canonical)。要求规则满足确定性与收缩性。"""
    items = list(xs)
    raw = list(range(len(xs) + 1))
    rows: List[List[int]] = []
    k = 0
    while True:
        marks = [0]
        i = 0
        past: List[int] = []
        while True:
            ends = r.ends(k, items, past, i)
            if not ends:
                break
            pref = [j for (j, _) in ends if r.preferred(k, items, past, i, j)]
            assert len(pref) == 1, f"Non-unique preferred: {pref}"
            nxt = pref[0]
            past = [i] + past
            i = nxt
            marks.append(nxt)
        if len(marks) == 1:
            # top stage reached
            legacy_ok = all(len(r.ends(k, items, [], pos)) == 0 for pos in range(len(items)))
            return (rows, legacy_ok)
        raw_row = [raw[m] for m in marks]
        rows.append(raw_row)
        new_items = []
        for a, b in zip(marks, marks[1:]):
            c = coarsen(items, a, b)
            assert c is not None
            new_items.append(c)
        items = new_items
        raw = raw_row
        k += 1

def segs_from_prices(pts: List[int]) -> List[Seg]:
    res = []
    for idx in range(len(pts) - 1):
        a, b = pts[idx], pts[idx + 1]
        d = 'up' if a <= b else 'down'
        res.append(Seg(d, min(a, b), max(a, b), idx, idx + 1, a, b))
    return res

def gen_zigzags(length: int, max_val: int, allow_degen: bool = True) -> List[List[Seg]]:
    """生成所有以 .up 开头的长度 = length 的 Zigzag（包含退化平段 lo = hi，当 allow_degen=True）。"""
    out = []
    def dfs(pts: List[int]):
        idx = len(pts) - 1
        if idx == length:
            segs = []
            for i in range(length):
                d = 'up' if i % 2 == 0 else 'down'
                a, b = pts[i], pts[i + 1]
                lo, hi = (a, b) if d == 'up' else (b, a)
                # 乱填 entry/exit 在 [lo, hi] 内以测抗扰动
                segs.append(Seg(d, lo, hi, i * 3 + 7, i * 3 + 9, lo, hi))
            out.append(segs)
            return
        prev = pts[-1]
        if idx % 2 == 0:
            # up segment: next >= prev (or > prev if not allow_degen)
            lo_next = prev if allow_degen else prev + 1
            for nxt in range(lo_next, max_val + 1):
                pts.append(nxt)
                dfs(pts)
                pts.pop()
        else:
            # down segment: next <= prev (or < prev if not allow_degen)
            hi_next = prev if allow_degen else prev - 1
            for nxt in range(0, hi_next + 1):
                pts.append(nxt)
                dfs(pts)
                pts.pop()
    for p0 in range(max_val + 1):
        dfs([p0])
    return out

def all_intervals(max_val: int) -> List[Tuple[int, int]]:
    return [(lo, hi) for lo in range(max_val + 1) for hi in range(lo, max_val + 1)]

def run_all():
    print("=== 0. 自检：已知见证交叉对拍 ===")
    # Check sep5, sep6, sep7, break4, break5, gapBreak4, bS, osc9, nocapBreak12
    sep5 = [
        Seg('up', 10, 20), Seg('down', 10, 20), Seg('up', 10, 20),
        Seg('down', 10, 20), Seg('up', 25, 30)
    ]
    print("sep5 cuts:", local_canonical_cuts(r_carry, sep5)[0], local_canonical_cuts(r_nocap, sep5)[0], local_canonical_cuts(r_same0, sep5)[0])
    sep6 = segs_from_prices([0, 1, 0, 3, 2, 3, 0])
    print("sep6 cuts:", local_canonical_cuts(r_carry, sep6)[0], local_canonical_cuts(r_nocap, sep6)[0], local_canonical_cuts(r_same0, sep6)[0])
    sep7 = segs_from_prices([0, 3, 2, 3, 0, 1, 0, 1])
    print("sep7 cuts:", local_canonical_cuts(r_carry, sep7)[0], local_canonical_cuts(r_nocap, sep7)[0], local_canonical_cuts(r_same0, sep7)[0])
    assert local_canonical_cuts(r_carry, sep5)[0] == [[0, 4]]
    assert local_canonical_cuts(r_nocap, sep5)[0] == []
    assert local_canonical_cuts(r_same0, sep5)[0] == [[0, 3]]
    assert local_canonical_cuts(r_carry, sep6)[0] == [[0, 3]]
    assert local_canonical_cuts(r_nocap, sep6)[0] == []
    assert local_canonical_cuts(r_same0, sep6)[0] == [[0, 3, 6]]
    assert local_canonical_cuts(r_carry, sep7)[0] == [[0, 7]]
    assert local_canonical_cuts(r_nocap, sep7)[0] == [[0, 4]]
    assert local_canonical_cuts(r_same0, sep7)[0] == [[0, 3, 6]]

    print("\n=== 1. 实验 E1：延伸界 (第 1b、3b 项，陈述 1-5) ===")
    # Test sameLevel_zero_carryBounded3 with weird sub-rules, degenerate/weird segs, out-of-bounds i, arbitrary past/k
    e1_cases = 0
    e1_fails = 0
    ivs2 = all_intervals(2) # 6 intervals incl degenerate
    sample_seqs = [[]]
    for l in range(1, 5):
        for comb in product(ivs2, repeat=l):
            # Include both alternating and non-alternating, scrambled entry/exit/source
            for alt_mode in (0, 1):
                xs = []
                for idx, (lo, hi) in enumerate(comb):
                    d = 'up' if (idx % 2 == 0 if alt_mode == 0 else (idx == 0)) else 'down'
                    xs.append(Seg(d, lo, hi, 100 - idx, 200 + idx, hi, lo))
                sample_seqs.append(xs)
    # Cap check count nicely while being huge
    print(f"  E1 段列样本数 (len 0..4, 含退化/非交替/乱填字段): {len(sample_seqs)}")
    weird_subs = [r_silent, r_nocap, r_carry, r_same0, r_bad_len1, r_past_dep, r_depth_mod2]
    for sub in weird_subs:
        r0 = make_same_level(0, sub)
        for xs in sample_seqs[:600]:
            for k in (0, 1, 2):
                for past in ([], [0], [99, 2]):
                    for i in range(len(xs) + 2):
                        e1_cases += 1
                        if not r0.carry_bounded(3, k, xs, past, i):
                            e1_fails += 1
                            print("  [FAIL] sameLevel_zero_carryBounded3:", sub.name, xs, k, past, i)
    print(f"  陈述 1 (sameLevel_zero_carryBounded3): 检查 {e1_cases} 次, 反例 {e1_fails}")

    # 陈述 2: sameLevel_carryBounded (3 <= bound, CarryBoundedProp sub bound)
    # 用 r_silent (bound 0..10), r_same0 (bound >= 3), r_past_dep (bound >= 3), r_depth_mod2 (bound >= 3)
    e2_cases = 0
    e2_fails = 0
    for sub, min_b in [(r_silent, 3), (r_same0, 3), (r_past_dep, 3), (r_depth_mod2, 3)]:
        for d in (0, 1, 2, 3):
            rd = make_same_level(d, sub)
            for bound in (3, 4, 9):
                for xs in sample_seqs[:400]:
                    for k in (0, 1, 2, 3, 4):
                        for i in (0, 1, len(xs)):
                            e2_cases += 1
                            if not rd.carry_bounded(bound, k, xs, [7, 1], i):
                                e2_fails += 1
                                print("  [FAIL] sameLevel_carryBounded:", d, bound, sub.name)
    # Check necessity of 3 <= bound: bound=2, d=0, sub=silentRule -> counterexample on 3-seg core
    ce_b2 = not make_same_level(0, r_silent).carry_bounded(2, 0, segs_from_prices([0, 1, 0, 1]), [], 0)
    # Check necessity of hsub when d >= 1: d=1, bound=3, sub=badLen1 -> fails at k=0 on 1-seg input
    ce_nosub = not make_same_level(1, r_bad_len1).carry_bounded(3, 0, segs_from_prices([0, 1]), [], 0)
    print(f"  陈述 2 (sameLevel_carryBounded): 检查 {e2_cases} 次, 反例 {e2_fails}; 省去 3<=bound 反例存在={ce_b2}, 省去 hsub(d>=1) 反例存在={ce_nosub}")

    # 陈述 3, 4, 5: nocap / sameLevel (d+1) nocap not CarryBounded & not BlockLengthBounded
    e345_ok = True
    for bound in range(0, 16):
        m = max(4, 2 * (bound + 2))
        pts = [10 if i % 2 == 0 else 20 for i in range(m + 1)] + [30, 25]
        xs = segs_from_prices(pts)
        cb_n = r_nocap.carry_bounded(bound, 0, xs, [], 0)
        bl_n = r_nocap.block_length_bounded(bound, 0, xs, [], 0)
        cb_s1 = make_same_level(1, r_nocap).carry_bounded(bound, 0, xs, [], 0)
        cb_s3 = make_same_level(3, r_nocap).carry_bounded(bound, 0, xs, [], 0)
        if cb_n or bl_n or cb_s1 or cb_s3:
            e345_ok = False
            print(f"  [FAIL] bound={bound}: cb_n={cb_n}, bl_n={bl_n}, cb_s1={cb_s1}, cb_s3={cb_s3}")
    print(f"  陈述 3/4/5 (bound=0..15 反例族实测): 全部成立={e345_ok}")

    print("\n=== 2. 实验 E2：永久震荡 (第 4 项，陈述 6-8) ===")
    # Exhaustive AllExtendInitialCore over len 3..6 with value domain 0..2 (incl degenerate, non-zigzag, non-alternating, expanding)
    all_ext_count = 0
    all_ext_fails = 0
    all_ext_legacy_fail_witness = None
    for l in range(3, 7):
        for comb in product(ivs2, repeat=l):
            xs = [Seg('up' if idx % 2 == 0 else 'down', lo, hi, idx, idx + 1, hi, lo) for idx, (lo, hi) in enumerate(comb)]
            z = window_opt(xs, 0, 3)
            if z is None:
                continue
            if not all(z.extends_with(s) for s in xs):
                continue
            all_ext_count += 1
            for k in (0, 1, 2):
                for past in ([], [0, 5]):
                    if r_nocap.ends(k, xs, past, 0) != []:
                        all_ext_fails += 1
            cuts, leg = local_canonical_cuts(r_nocap, xs)
            if cuts != []:
                all_ext_fails += 1
            if not leg and all_ext_legacy_fail_witness is None:
                all_ext_legacy_fail_witness = (l, comb)
    # Also construct explicit non-zero sub-core breakout under AllExtendInitialCore (len=8)
    # core [0, 10], sub-core at i=3: [0, 2] x 3, leave [0, 10], back [5, 10] -> all overlap [0, 10]!
    subcore_xs = [
        Seg('up', 0, 10), Seg('down', 0, 10), Seg('up', 0, 10),
        Seg('down', 0, 2), Seg('up', 0, 2), Seg('down', 0, 2),
        Seg('up', 0, 10), Seg('down', 5, 10)
    ]
    z0 = window_opt(subcore_xs, 0, 3)
    assert z0 is not None and all(z0.extends_with(s) for s in subcore_xs)
    sc_cuts, sc_leg = local_canonical_cuts(r_nocap, subcore_xs)
    sc_ends3 = r_nocap.ends(0, subcore_xs, [], 3)
    print(f"  陈述 6/7 (AllExtendInitialCore, len=3..6, V=0..2): 满足前提 {all_ext_count} 例, 反例 {all_ext_fails}")
    print(f"  AllExtendInitialCore 非零起点破核致旧式无塔见证: cuts={sc_cuts}, legacy_ok={sc_leg}, ends(i=3)={sc_ends3}")
    # Also test oscAltSeq for n = 0..30 and 81
    osc_fails = 0
    for n in list(range(31)) + [81]:
        xs = [Seg('up' if i % 2 == 0 else 'down', 0, 1, i, i + 1, 0 if i % 2 == 0 else 1, 1 if i % 2 == 0 else 0) for i in range(n)]
        cuts_n, leg_n = local_canonical_cuts(r_nocap, xs)
        if cuts_n != [] or not leg_n:
            osc_fails += 1
        if n in (8, 9, 18, 27, 81):
            cuts_c, _ = local_canonical_cuts(r_carry, xs)
            print(f"  oscAltSeq n={n}: noCap cuts={cuts_n} (legacy={leg_n}), carryNine cuts={cuts_c}")
    print(f"  陈述 8 (oscAltSeq n=0..30,81): 反例 {osc_fails}")

    print("\n=== 3. 实验 E3：三实例分块分离下界 (第 5 项，陈述 9-11) ===")
    # E3a: General AltSeq len <= 4 (COMPLETE over V=0..5 -> 21 intervals -> 21^4 = 194,481 seqs!)
    # Note: By mirrorInvariant we fix seg 0 dir = 'up'.
    e3a_total = 0
    e3a_cex = None
    for l in range(0, 5):
        ivs = all_intervals(5 if l <= 4 else 2)
        if l == 4:
            # 21^4 = 194,481
            for comb in product(ivs, repeat=4):
                xs = [Seg('up' if i % 2 == 0 else 'down', lo, hi, i, i + 1, hi, lo) for i, (lo, hi) in enumerate(comb)]
                e3a_total += 1
                cC = local_canonical_cuts(r_carry, xs)[0]
                cN = local_canonical_cuts(r_nocap, xs)[0]
                cS = local_canonical_cuts(r_same0, xs)[0]
                if len({tuple(map(tuple, cC)), tuple(map(tuple, cN)), tuple(map(tuple, cS))}) == 3:
                    e3a_cex = (xs, cC, cN, cS)
                    break
        else:
            for comb in product(ivs, repeat=l):
                xs = [Seg('up' if i % 2 == 0 else 'down', lo, hi, i, i + 1, hi, lo) for i, (lo, hi) in enumerate(comb)]
                e3a_total += 1
                cC = local_canonical_cuts(r_carry, xs)[0]
                cN = local_canonical_cuts(r_nocap, xs)[0]
                cS = local_canonical_cuts(r_same0, xs)[0]
                if len({tuple(map(tuple, cC)), tuple(map(tuple, cN)), tuple(map(tuple, cS))}) == 3:
                    e3a_cex = (xs, cC, cN, cS)
                    break
        if e3a_cex is not None:
            break
    print(f"  陈述 9 (一般 AltSeq len<=4, V=0..5 含退化段): 实测 {e3a_total} 例, 反例={e3a_cex}")

    # E3b: Zigzag len <= 5 (100% COMPLETE for ALL LinearOrder A! 6 endpoints -> max_val=5 covers every order type!)
    e3b_total = 0
    e3b_cex = None
    for l in range(0, 6):
        zigs = gen_zigzags(l, max_val=l, allow_degen=True)
        for xs in zigs:
            e3b_total += 1
            cC = local_canonical_cuts(r_carry, xs)[0]
            cN = local_canonical_cuts(r_nocap, xs)[0]
            cS = local_canonical_cuts(r_same0, xs)[0]
            if len({tuple(map(tuple, cC)), tuple(map(tuple, cN)), tuple(map(tuple, cS))}) == 3:
                e3b_cex = (xs, cC, cN, cS)
                break
        if e3b_cex is not None:
            break
    print(f"  陈述 10 (Zigzag len<=5, 全序型完备 max_val=len 含退化平段): 实测 {e3b_total} 例, 反例={e3b_cex}")

    # E3c: All-nonempty separation len <= 6 (statement 11: tN.cuts != [] -> tC.cuts = tN.cuts)
    # Part 1: Zigzag len=5, 6 COMPLETE over max_val=6 (covers EVERY order type for Zigzag len<=6!)
    e3c_zig_total = 0
    e3c_zig_nonempty = 0
    e3c_zig_cex = None
    for l in (5, 6):
        zigs = gen_zigzags(l, max_val=l, allow_degen=True)
        for xs in zigs:
            e3c_zig_total += 1
            cN = local_canonical_cuts(r_nocap, xs)[0]
            if cN != []:
                e3c_zig_nonempty += 1
                cC = local_canonical_cuts(r_carry, xs)[0]
                if cC != cN:
                    e3c_zig_cex = (xs, cC, cN)
                    break
        if e3c_zig_cex is not None:
            break
    print(f"  陈述 11a (Zigzag len=5..6 全序型完备含退化段): 实测 {e3c_zig_total} 例 (tN非空 {e3c_zig_nonempty}), 反例={e3c_zig_cex}")

    # Part 2: General AltSeq len=5 (V=0..3, 10^5=100,000) & len=6 (V=0..2, 6^6=46,656) + 200,000 random len=6 on V=0..11
    e3c_gen_total = 0
    e3c_gen_nonempty = 0
    e3c_gen_cex = None
    ivs3 = all_intervals(3) # 10 intervals
    for comb in product(ivs3, repeat=5):
        xs = [Seg('up' if i % 2 == 0 else 'down', lo, hi) for i, (lo, hi) in enumerate(comb)]
        e3c_gen_total += 1
        cN = local_canonical_cuts(r_nocap, xs)[0]
        if cN != []:
            e3c_gen_nonempty += 1
            cC = local_canonical_cuts(r_carry, xs)[0]
            if cC != cN:
                e3c_gen_cex = (xs, cC, cN)
                break
    if e3c_gen_cex is None:
        for comb in product(ivs2, repeat=6):
            xs = [Seg('up' if i % 2 == 0 else 'down', lo, hi) for i, (lo, hi) in enumerate(comb)]
            e3c_gen_total += 1
            cN = local_canonical_cuts(r_nocap, xs)[0]
            if cN != []:
                e3c_gen_nonempty += 1
                cC = local_canonical_cuts(r_carry, xs)[0]
                if cC != cN:
                    e3c_gen_cex = (xs, cC, cN)
                    break
    # Random high-domain stress test for general AltSeq len=6 (V=0..11)
    rng = random.Random(2668)
    ivs11 = all_intervals(11)
    if e3c_gen_cex is None:
        for _ in range(150000):
            comb = [rng.choice(ivs11) for _ in range(6)]
            xs = [Seg('up' if i % 2 == 0 else 'down', lo, hi) for i, (lo, hi) in enumerate(comb)]
            e3c_gen_total += 1
            cN = local_canonical_cuts(r_nocap, xs)[0]
            if cN != []:
                e3c_gen_nonempty += 1
                cC = local_canonical_cuts(r_carry, xs)[0]
                if cC != cN:
                    e3c_gen_cex = (xs, cC, cN)
                    break
    print(f"  陈述 11b (一般 AltSeq len=5全V0..3 + len=6全V0..2 + 15万随机V0..11): 实测 {e3c_gen_total} 例 (tN非空 {e3c_gen_nonempty}), 反例={e3c_gen_cex}")

    print("\n=== 4. 实验 E4：第 6 项两条负面结果 (陈述 12-15) ===")
    e4_12_cnt, e4_12_fail = 0, 0
    e4_13_cnt, e4_13_fail = 0, 0
    e4_13_no_later_cex = None
    for l in range(0, 6):
        ivs = ivs2 if l <= 5 else ivs2
        gen_list = product(ivs, repeat=l) if l <= 4 else (tuple(rng.choice(ivs3) for _ in range(l)) for _ in range(5000))
        for comb in gen_list:
            xs = [Seg('up' if i % 2 == 0 else 'down', lo, hi) for i, (lo, hi) in enumerate(comb)]
            if window_opt(xs, 0, 3) is None:
                e4_12_cnt += 1
                cuts, leg = local_canonical_cuts(r_same0, xs)
                if cuts != []:
                    e4_12_fail += 1
                later_exists = any(window_opt(xs, pos, pos + 3) is not None for pos in range(len(xs)))
                if later_exists:
                    e4_13_cnt += 1
                    if leg:
                        e4_13_fail += 1
                else:
                    if leg and e4_13_no_later_cex is None and len(xs) >= 3:
                        e4_13_no_later_cex = (l, comb)
    print(f"  陈述 12 (首三段不成核->现式唯一空塔): 命中前提 {e4_12_cnt}, 反例 {e4_12_fail}")
    print(f"  陈述 13 (首三段不成核+后续成核->旧式无塔): 命中前提 {e4_13_cnt}, 反例 {e4_13_fail}; 缺后续成核时存在旧空塔例={e4_13_no_later_cex}")

    e4_14_cnt, e4_14_fail = 0, 0
    e4_15_cnt, e4_15_fail = 0, 0
    for xs in sample_seqs: # len 0..4, incl non-alt, degenerate, scrambled
        for k in (0, 1, 2):
            for past in ([], [0, 2]):
                for i in range(len(xs) + 2):
                    for j in range(len(xs) + 2):
                        e4_14_cnt += 1
                        if r_nocap.rank(k, xs, past, i, j) is not None:
                            e4_14_fail += 1
        # AltSeq check for statement 15
        if all(xs[m].dir != xs[m+1].dir for m in range(len(xs) - 1)):
            e4_15_cnt += 1
            cuts, leg = local_canonical_cuts(r_nocap, xs)
            if cuts != [] or not leg:
                e4_15_fail += 1
    print(f"  陈述 14 (len<=4 noCapRule.rank=none): 实测 {e4_14_cnt} 点, 反例 {e4_14_fail}")
    print(f"  陈述 15 (len<=4 noCapRule现式旧式均唯一空塔): 实测 {e4_15_cnt} 例, 反例 {e4_15_fail}")

    print("\n=== 5. 实验 E5：第 7 项塔的移位 (陈述 16-25) ===")
    small_xs_list = sample_seqs[:120] + [segs_from_prices([0, 1, 0, 1]), segs_from_prices([20, 10, 20, 10, 35, 25])]
    # 16, 17: nocap DepthShiftRank & Agreement
    e5_16_fail = 0
    for k in range(5):
        for j in range(4):
            for xs in small_xs_list:
                for i in (0, 1, len(xs)):
                    for stop in (0, 3, 4, len(xs) + 1):
                        if r_nocap.rank(j, xs, [], i, stop) != r_nocap.rank(k + j, xs, [], i, stop):
                            e5_16_fail += 1
                        if r_nocap.confirmed(j, xs, [], i, stop) != r_nocap.confirmed(k + j, xs, [], i, stop):
                            e5_16_fail += 1
    print(f"  陈述 16/17 (nocap DepthShiftRank/Agreement): 反例 {e5_16_fail}")

    # 18: unshifted sameLevel not DepthShiftRank for 0 < k
    e5_18_fail = 0
    osc3 = segs_from_prices([0, 1, 0, 1])
    for d in range(5):
        for k in range(1, 5):
            for sub in weird_subs:
                rd = make_same_level(d, sub)
                if rd.rank(d, osc3, [], 0, 3) == rd.rank(k + d, osc3, [], 0, 3):
                    e5_18_fail += 1
    print(f"  陈述 18 (sameLevel不平移否定DepthShiftRank, d=0..4, k=1..4, 7种sub): 失败 {e5_18_fail}")

    # 19-25: shifted sameLevel
    e5_19_25_fail = 0
    # Pairs (sub, subRestart, k) satisfying DepthShiftAgreement:
    shift_pairs = [
        (r_nocap, r_nocap), (r_carry, r_carry), (r_silent, r_silent),
        (r_past_dep, r_past_dep), (r_bad_len1, r_bad_len1)
    ]
    for d in range(5):
        for k in range(6):
            if k <= d:
                for sub, sub_r in shift_pairs:
                    r_orig = make_same_level(d, sub)
                    r_sh = make_same_level(d - k, sub_r)
                    for j in range(6):
                        for xs in small_xs_list[:40]:
                            for i in (0, 1):
                                for stop in (0, 3, 4, len(xs)):
                                    if r_sh.rank(j, xs, [0], i, stop) != r_orig.rank(k + j, xs, [0], i, stop):
                                        e5_19_25_fail += 1
                                    if r_sh.confirmed(j, xs, [0], i, stop) != r_orig.confirmed(k + j, xs, [0], i, stop):
                                        e5_19_25_fail += 1
                # k = d case (statement 22): arbitrary mismatched sub / subRestart!
                if k == d:
                    for sub in weird_subs:
                        for sub_r in weird_subs:
                            r_orig = make_same_level(d, sub)
                            r_sh = make_same_level(0, sub_r)
                            for j in range(5):
                                for xs in small_xs_list[:20]:
                                    if (r_sh.rank(j, xs, [], 0, 3) != r_orig.rank(d + j, xs, [], 0, 3) or
                                        r_sh.confirmed(j, xs, [], 0, 3) != r_orig.confirmed(d + j, xs, [], 0, 3)):
                                        e5_19_25_fail += 1
            else:
                # d < k (statement 25): silentRule
                for sub in weird_subs:
                    r_orig = make_same_level(d, sub)
                    for j in range(5):
                        for xs in small_xs_list[:30]:
                            for stop in (0, 3, 4):
                                if (r_silent.rank(j, xs, [], 0, stop) != r_orig.rank(k + j, xs, [], 0, stop) or
                                    r_silent.confirmed(j, xs, [], 0, stop) != r_orig.confirmed(k + j, xs, [], 0, stop)):
                                    e5_19_25_fail += 1
    # Test depth-dependent sub matching only for j < d - k (statement 19 weak premise):
    # d=3, k=1 => d-k=2, sub = sameLevel(1, r_nocap), subRestart = sameLevel(0, r_carry)
    # Wait: for j=0 < 2: subRestart.rank 0 = sameLevel(0).rank 0 == sameLevel(1).rank 1 = sub.rank(1+0)
    #       for j=1 < 2: subRestart.rank 1 = none == sameLevel(1).rank 2 = sub.rank(1+1)
    #       (even though subRestart uses r_carry and sub uses r_nocap, at j < 2 they agree on rank!)
    r_sub_a = make_same_level(1, r_nocap)
    r_sub_b = make_same_level(0, r_carry)
    r_w_orig = make_same_level(3, r_sub_a)
    r_w_sh = make_same_level(2, r_sub_b)
    for j in range(6):
        for xs in small_xs_list[:50]:
            for stop in (0, 3, 4, len(xs)):
                if r_w_sh.rank(j, xs, [], 0, stop) != r_w_orig.rank(1 + j, xs, [], 0, stop):
                    e5_19_25_fail += 1
    print(f"  陈述 19-25 (k<=d, k=d任意委托, d<k静默规则, 弱前提j<d-k): 反例 {e5_19_25_fail}")

if __name__ == "__main__":
    run_all()
