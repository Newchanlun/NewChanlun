#!/usr/bin/env python3
"""
FM-22 (#2667) 小模型实算与穷举验证脚本
严格按主干基线 93e86d558563463f1765b880ae1eb91b454ee6b6 的
Chan/Defs/Order/IntervalAlg.lean、Chan/Defs/Center/Center.lean、
Chan/Defs/Level/Rule.lean、Chan/Defs/Level/CarryNine.lean 翻译语义。
"""
import random
from dataclasses import dataclass
from itertools import product

# ---- 基础类型 ----
@dataclass(frozen=True)
class Seg:
    dir: str   # "up" | "down"
    lo: int
    hi: int
    entry: int = 0
    exit: int = 0

    def flip_dir(self):
        return "down" if self.dir == "up" else "up"

def flip(d: str) -> str:
    return "down" if d == "up" else "up"

def overlaps(a, b) -> bool:
    return max(a[0], b[0]) <= min(a[1], b[1])

def hull_list(bars):
    lo, hi = bars[0]
    for b in bars[1:]:
        lo = min(lo, b[0])
        hi = max(hi, b[1])
    return (lo, hi)

def overlaps_list(a, bs) -> bool:
    lo, hi = a
    for b in bs:
        lo = max(lo, b[0])
        hi = min(hi, b[1])
    return lo <= hi

def seed_bounds(a: Seg, b: Seg, c: Seg):
    return (max(a.lo, b.lo, c.lo), min(a.hi, b.hi, c.hi))

@dataclass(frozen=True)
class Center:
    start: int
    a: Seg
    b: Seg
    c: Seg
    more: tuple

    @property
    def core(self):
        return seed_bounds(self.a, self.b, self.c)

    @property
    def cover(self):
        return (self.a, self.b, self.c) + self.more

    @property
    def stop(self):
        return self.start + len(self.cover)

    @property
    def zone(self):
        lo, hi = self.core
        for s in self.cover:
            lo = min(lo, s.lo)
            hi = max(hi, s.hi)
        return (self.core, (lo, hi))

    @property
    def zSegs(self):
        return [s for s in self.cover if s.dir == self.a.dir]

    @property
    def zZone(self):
        lo, hi = self.core
        for s in self.zSegs:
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

    def third_shape_at(self, d: str, xs, k: int) -> bool:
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

    def first_shape_index(self, d: str, xs):
        for k in (self.stop - 1, self.stop):
            if self.third_shape_at(d, xs, k):
                return k
        return None

    def third_at(self, d: str, xs, k: int) -> bool:
        return (self.start + 3 <= k) and (self.first_shape_index(d, xs) == k)

    def departure_index(self, d: str, xs):
        for k in (self.stop - 1, self.stop):
            if self.third_at(d, xs, k):
                return k
        return None

def window_opt(xs, i: int, j: int):
    if j > len(xs):
        return None
    sub = xs[i:j]
    if len(sub) < 3:
        return None
    a, b, c = sub[0], sub[1], sub[2]
    sb = seed_bounds(a, b, c)
    if sb[0] > sb[1]:
        return None
    tail = tuple(sub[3:])
    for s in tail:
        if not overlaps(sb, (s.lo, s.hi)):
            return None
    return Center(i, a, b, c, tail)

def rel_pos(ch1, ch2) -> str:
    c1, h1 = ch1
    c2, h2 = ch2
    if overlaps(c1, c2):
        return "coreOverlap"
    elif c1[1] < c2[0]:
        if h1[1] < h2[0]:
            return "separatedUp"
        else:
            return "expansionUp"
    else:
        if h2[1] < h1[0]:
            return "separatedDown"
        else:
            return "expansionDown"

def expands_with(z: Center, nxt: Center) -> bool:
    return rel_pos(z.zZone, nxt.zZone) in ("expansionUp", "expansionDown")

def ext_run(xs, start: int) -> int:
    sub = xs[start:]
    if len(sub) < 3:
        return 0
    a, b, c = sub[0], sub[1], sub[2]
    sb = seed_bounds(a, b, c)
    if sb[0] > sb[1]:
        return 0
    cnt = 3
    for s in sub[3:]:
        if overlaps(sb, (s.lo, s.hi)):
            cnt += 1
        else:
            break
    return cnt

def block_ext_within(bound: int, block) -> bool:
    for st in range(len(block)):
        if ext_run(block, st) > bound:
            return False
    return True

def first_seed_from(xs, start: int):
    for n in range(start, len(xs)):
        if window_opt(xs, n, n + 3) is not None:
            return n
    return None

def coarsen_range(xs, i: int, j: int):
    if not (i < j <= len(xs)):
        return None
    sub = xs[i:j]
    if not sub:
        return None
    return hull_list([(s.lo, s.hi) for s in sub])

def nine_at(xs, i: int) -> bool:
    if window_opt(xs, i, i + 9) is None:
        return False
    a = coarsen_range(xs, i, i + 3)
    b = coarsen_range(xs, i + 3, i + 6)
    c = coarsen_range(xs, i + 6, i + 9)
    if a is None or b is None or c is None:
        return False
    return overlaps_list(a, [b, c])

def has_expansion_after(xs, z: Center, k: int) -> bool:
    n = first_seed_from(xs, k + 1)
    if n is None:
        return False
    er = ext_run(xs, n)
    for extra in range(max(0, er - 2)):
        nxt = window_opt(xs, n, n + 3 + extra)
        if nxt is not None and expands_with(z, nxt):
            return True
    return False

def first_break_or_expand(xs, seed: int, require_third: bool):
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
        side = flip(back.dir)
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

def first_online_break_or_expand(xs, seed: int, require_third: bool):
    for t in range(len(xs) + 1):
        res = first_break_or_expand(xs[:t], seed, require_third)
        if res is not None:
            return res
    return None

def early_timing_pullback(xs, seed: int, j: int) -> bool:
    xs_j = xs[:j]
    for extra in range(7):
        z = window_opt(xs_j, seed, seed + 3 + extra)
        if z is None:
            continue
        dep = z.departure_index("up", xs_j)
        if dep is None:
            dep = z.departure_index("down", xs_j)
        if dep is None:
            continue
        n = first_seed_from(xs_j, dep + 1)
        if n is None:
            continue
        nxt = window_opt(xs_j, n, j)
        if nxt is not None and len(nxt.cover) <= 9 and expands_with(z, nxt):
            return True
    return False

@dataclass(frozen=True)
class Params:
    timing: str      # "seeded" | "coreBroken"
    entry: str       # "mayIncludeFirst" | "requireEntry"
    searchLead: bool

    @property
    def carry_bound(self) -> int:
        return 9 if self.entry == "mayIncludeFirst" else 10

DEFAULT_PARAMS = Params("coreBroken", "mayIncludeFirst", True)
ALL_PARAMS = [Params(t, e, s) for t in ("seeded", "coreBroken")
              for e in ("mayIncludeFirst", "requireEntry")
              for s in (False, True)]

def carry_start(p: Params, i: int) -> int:
    return i + 1 if p.entry == "requireEntry" else i

def carry_seed(p: Params, xs, start: int):
    if p.searchLead:
        return first_seed_from(xs, start)
    return start if window_opt(xs, start, start + 3) is not None else None

def carry_class(p: Params, xs, i: int, j: int):
    seed = carry_seed(p, xs, carry_start(p, i))
    if seed is None:
        return None
    if j > len(xs) or j < seed + 3:
        return None
    cap = seed + 9
    if cap <= j and window_opt(xs, seed, cap) is not None:
        if j != cap:
            return None
        elif nine_at(xs, seed):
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

def carry_score(p: Params, xs, i: int, j: int):
    cls = carry_class(p, xs, i, j)
    if cls == 1:
        earlier = any(carry_class(p, xs, i, t) == 1 for t in range(j))
        return 1 if earlier else 2
    elif cls == 0:
        return 0
    return None

def carry_ends(p: Params, xs, i: int):
    out = []
    for j in range(i + 1, len(xs) + 1):
        sc = carry_score(p, xs, i, j)
        if sc is not None:
            out.append((j, sc))
    return out

def poly(ps):
    segs = []
    for a, b in zip(ps, ps[1:]):
        d = "up" if a < b else "down"
        segs.append(Seg(d, min(a, b), max(a, b), a, b))
    return segs

def is_alternating(xs):
    return all(a.dir != b.dir for a, b in zip(xs, xs[1:]))

def rand_general_segs(rng, length, max_v=6):
    out = []
    for _ in range(length):
        d = rng.choice(["up", "down"])
        a = rng.randint(0, max_v)
        b = rng.randint(0, max_v)
        out.append(Seg(d, min(a, b), max(a, b), a, b))
    return out

def rand_joined_alt(rng, length, max_v=6):
    ps = [rng.randint(0, max_v)]
    d = rng.choice([1, -1])
    for _ in range(length):
        cur = ps[-1]
        if d == 1:
            cands = [v for v in range(cur + 1, max_v + 1)]
            if not cands:
                cands = [cur]
                d = -1
        else:
            cands = [v for v in range(0, cur)]
            if not cands:
                cands = [cur]
                d = 1
        nxt = rng.choice(cands)
        if nxt == cur:
            break
        ps.append(nxt)
        d = -d
    return poly(ps)

def main():
    rng = random.Random(20261208)

    print("=== 实验 A：第 2 项 块内连续延伸界 (CarryBounded) ===")
    cb_fails = {p: 0 for p in ALL_PARAMS}
    cb_checked = 0
    max_block_len_default = (0, None)
    for trial in range(15000):
        L = rng.randint(3, 15)
        xs = rand_general_segs(rng, L, max_v=rng.choice([3, 4, 6])) if trial % 2 == 0 else rand_joined_alt(rng, L, max_v=rng.choice([4, 6, 8]))
        i = rng.randint(0, max(0, len(xs) - 3))
        cb_checked += 1
        for p in ALL_PARAMS:
            ends = carry_ends(p, xs, i)
            for j, sc in ends:
                if not (i + 3 <= j and block_ext_within(p.carry_bound, xs[i:j])):
                    cb_fails[p] += 1
                    print(f"  [FAIL] CarryBounded fail for {p} i={i} j={j} xs={xs}")
                if p == DEFAULT_PARAMS and (j - i) > max_block_len_default[0]:
                    max_block_len_default = (j - i, (i, j, sc, xs))
    print(f"  抽检样本数: {cb_checked} (8组参数共 {cb_checked * 8} 次)")
    print(f"  违例数: {cb_fails}")
    print(f"  默认档观测最大块长 (j - i): {max_block_len_default[0]}")
    # 紧性检验
    flat9 = [Seg("up" if k % 2 == 0 else "down", 0, 1) for k in range(9)]
    print(f"  默认档 flat9 ends(0): {carry_ends(DEFAULT_PARAMS, flat9, 0)}, blockExtWithin(9)={block_ext_within(9, flat9)}, blockExtWithin(8)={block_ext_within(8, flat9)}")
    p_req = Params("coreBroken", "requireEntry", True)
    flat10 = [Seg("up" if k % 2 == 0 else "down", 0, 1) for k in range(10)]
    print(f"  requireEntry档 flat10 ends(0): {carry_ends(p_req, flat10, 0)}, blockExtWithin(10)={block_ext_within(10, flat10)}, blockExtWithin(9)={block_ext_within(9, flat10)}")

    print("\n=== 实验 B1：第 3 项 109,225 条端点相接路径全量对拍 ===")
    total_paths = 0
    t_mismatch = 0
    t_hits = 0
    t_online_cut_mismatch = 0
    t_online_exp_mismatch = 0
    alt_f_vs_t_mismatch = 0
    alt_total = 0
    alt_f_hits = 0
    nonalt_f_vs_t_mismatch = 0
    first_online_exp_sep = None
    first_nonalt_f_sep = None

    # 递归生成价位 0..4、长度 0..7 的所有无连续相等相邻点的路径（恰 109,225 条）
    def gen_paths(cur):
        nonlocal total_paths, t_mismatch, t_hits, t_online_cut_mismatch, t_online_exp_mismatch
        nonlocal alt_f_vs_t_mismatch, alt_total, alt_f_hits, nonalt_f_vs_t_mismatch
        nonlocal first_online_exp_sep, first_nonalt_f_sep
        total_paths += 1
        xs = poly(cur)
        res_t = first_break_or_expand(xs, 0, True)
        z = window_opt(xs, 0, ext_run(xs, 0))
        expected_t = None
        if z is not None:
            dep = z.departure_index("up", xs)
            if dep is None:
                dep = z.departure_index("down", xs)
            if dep is not None:
                expected_t = (z.stop, has_expansion_after(xs, z, dep))
        if res_t != expected_t:
            t_mismatch += 1
            print(f"  [MISMATCH T] cur={cur} res_t={res_t} expected={expected_t}")
        if res_t is not None:
            t_hits += 1
        res_on_t = first_online_break_or_expand(xs, 0, True)
        if (res_on_t[0] if res_on_t else None) != (res_t[0] if res_t else None):
            t_online_cut_mismatch += 1
            print(f"  [MISMATCH ONLINE CUT] cur={cur} res_on={res_on_t} res_t={res_t}")
        if res_on_t != res_t:
            t_online_exp_mismatch += 1
            if first_online_exp_sep is None:
                first_online_exp_sep = (list(cur), res_t, res_on_t)
        res_f = first_break_or_expand(xs, 0, False)
        if is_alternating(xs):
            alt_total += 1
            if res_f is not None:
                alt_f_hits += 1
            if res_f != res_t:
                alt_f_vs_t_mismatch += 1
        else:
            if res_f != res_t:
                nonalt_f_vs_t_mismatch += 1
                if first_nonalt_f_sep is None:
                    first_nonalt_f_sep = (list(cur), res_t, res_f)
        if len(cur) < 8:
            last = cur[-1]
            for nxt in range(5):
                if nxt != last:
                    cur.append(nxt)
                    gen_paths(cur)
                    cur.pop()

    for start_p in range(5):
        gen_paths([start_p])

    print(f"  总路径数: {total_paths} (预期 109225)")
    print(f"  T档与departureIndex?逐分量失配: {t_mismatch}, 命中数: {t_hits}")
    print(f"  在线T档切点与离线T档切点失配: {t_online_cut_mismatch}")
    print(f"  在线T档完整二元组与离线T档失配 (hasExp分离): {t_online_exp_mismatch}, 首例: {first_online_exp_sep}")
    print(f"  严格交替共端路径数: {alt_total}, F档命中: {alt_f_hits}, F档与T档失配: {alt_f_vs_t_mismatch}")
    print(f"  非交替共端路径 F档与T档失配: {nonalt_f_vs_t_mismatch}, 首例: {first_nonalt_f_sep}")

    print("\n=== 实验 B2：第 3 项 一般非交替非共端段列随机对拍 (50,000条) ===")
    gen_t_mismatch = 0
    gen_t_hits = 0
    gen_online_cut_mismatch = 0
    gen_online_exp_true = 0
    gen_online_cut_sep_ex = None
    for trial in range(50000):
        L = rng.randint(0, 12)
        xs = rand_general_segs(rng, L, max_v=4)
        seed = rng.randint(0, max(0, L - 1)) if L > 0 else 0
        res_t = first_break_or_expand(xs, seed, True)
        z = window_opt(xs, seed, seed + ext_run(xs, seed))
        expected_t = None
        if z is not None:
            dep = z.departure_index("up", xs)
            if dep is None:
                dep = z.departure_index("down", xs)
            if dep is not None:
                expected_t = (z.stop, has_expansion_after(xs, z, dep))
        if res_t != expected_t:
            gen_t_mismatch += 1
            print(f"  [GEN MISMATCH T] seed={seed} xs={xs} res_t={res_t} expected={expected_t}")
        if res_t is not None:
            gen_t_hits += 1
        res_on_t = first_online_break_or_expand(xs, seed, True)
        if (res_on_t[0] if res_on_t else None) != (res_t[0] if res_t else None):
            gen_online_cut_mismatch += 1
            if gen_online_cut_sep_ex is None:
                gen_online_cut_sep_ex = (seed, xs, res_t, res_on_t)
        if res_on_t is not None and res_on_t[1]:
            gen_online_exp_true += 1
    print(f"  一般段列 50,000 次: T档失配={gen_t_mismatch}, 命中={gen_t_hits}")
    print(f"  一般段列 在线T档切点与离线T档切点失配={gen_online_cut_mismatch}, 在线T档hasExp为真={gen_online_exp_true}")
    if gen_online_cut_sep_ex:
        print(f"  在线T档切点分离首例: {gen_online_cut_sep_ex}")

    print("\n=== 实验 C：第 4 项 途径二 earlyTimingPullback 性质检验 ===")
    pb_hits = 0
    pb_fails = 0
    pb_full_xs_fails = 0
    pb_first_seed_full_fails = 0
    for trial in range(50000):
        L = rng.randint(5, 13)
        xs = rand_general_segs(rng, L, max_v=4)
        seed = rng.randint(0, max(0, L - 5))
        j = rng.randint(seed + 3, L + 2)
        if early_timing_pullback(xs, seed, j):
            pb_hits += 1
            # 验证 j <= len(xs) 且完整 xs 上也有第三类事件、firstSeedFrom、next 和 expandsWith
            if j > len(xs):
                pb_fails += 1
                print(f"  [PB FAIL j>len] seed={seed} j={j} L={L}")
                continue
            found_full = False
            found_full_seed = False
            for extra in range(7):
                z = window_opt(xs, seed, seed + 3 + extra)
                if z is None or z.stop > j:
                    continue
                for d in ("up", "down"):
                    k = z.departure_index(d, xs)
                    if k is None:
                        continue
                    # 检查在 xs[:j] 上也相同
                    if not z.third_at(d, xs, k):
                        continue
                    n_j = first_seed_from(xs[:j], k + 1)
                    n_full = first_seed_from(xs, k + 1)
                    if n_j is not None:
                        nxt = window_opt(xs, n_j, j)
                        if nxt is not None and len(nxt.cover) <= 9 and expands_with(z, nxt):
                            found_full = True
                            if n_full == n_j:
                                found_full_seed = True
            if not found_full:
                pb_full_xs_fails += 1
                print(f"  [PB FULL FAIL] seed={seed} j={j} xs={xs}")
            if not found_full_seed:
                pb_first_seed_full_fails += 1
                print(f"  [PB SEED FULL FAIL] seed={seed} j={j} xs={xs}")
    print(f"  50,000 次抽检: 途径二命中={pb_hits}, j>len违例={pb_fails}, 完整xs三类事件违例={pb_full_xs_fails}, 完整xs firstSeedFrom违例={pb_first_seed_full_fails}")

    print("\n=== 实验 D：第 5 项 标准上涨折线不判升级 ===")
    std_up = poly([10, 6, 9, 7, 20, 16, 19, 17])
    z1 = window_opt(std_up, 0, 4)
    z2 = window_opt(std_up, 4, 7)
    print(f"  标准例 10->6->9->7->20->16->19->17:")
    print(f"    z1={z1.core}, z1.zone={z1.zone}, z1.zZone={z1.zZone}")
    print(f"    z2={z2.core}, z2.zone={z2.zone}, z2.zZone={z2.zZone}")
    print(f"    relPos(zone)={rel_pos(z1.zone, z2.zone)}, relPos(zZone)={rel_pos(z1.zZone, z2.zZone)}, expandsWith={expands_with(z1, z2)}")
    print(f"    earlyTimingPullback(0,7)={early_timing_pullback(std_up, 0, 7)}")
    print(f"    default carry_ends(0)={carry_ends(DEFAULT_PARAMS, std_up, 0)}")
    # 穷举所有 8 点价位（取值 0..7）满足标准 7 段上涨结构约束的组合
    # 约束条件 C1:
    #   方向严格交替 (down,up,down,up,down,up,down): p1<p0, p1<p2, p3<p2, p3<p4, p5<p4, p5<p6, p7<p6
    #   前枢前三段成核: max(p1,p3) <= min(p0,p2)  (已有 p1<p0, p1<p2, p3<p2，故只需 p3 <= p0)
    #   后枢三段成核: max(p5,p7) <= min(p4,p6)    (已有 p5<p4, p5<p6, p7<p6，故只需 p7 <= p4)
    #   两枢按 zZone 严格分离向上: max(p0, p2) < min(p5, p7)
    #   (注意 s0=[p1,p0] down, s2=[p3,p2] down => z1.zZone.hull.hi = max(p0,p2);
    #    s4=[p5,p4] down, s6=[p7,p6] down => z2.zZone.hull.lo = min(p5,p7))
    # 让我们测试满足上述 C1 的全部 8 点价位（0..7），看 earlyTimingPullback 和 default carryClass=some 1 是否恒假！
    c1_total = 0
    c1_pb_true = 0
    c1_cls1_true = 0
    c1_cls0_not4 = 0
    c1_z1_not_dep3 = 0
    for p0, p1, p2, p3, p4, p5, p6, p7 in product(range(8), repeat=8):
        if not (p1 < p0 and p1 < p2 and p3 < p2 and p3 < p4 and p5 < p4 and p5 < p6 and p7 < p6):
            continue
        if not (p3 <= p0 and p7 <= p4):
            continue
        if not (max(p0, p2) < min(p5, p7)):
            continue
        c1_total += 1
        xs = poly([p0, p1, p2, p3, p4, p5, p6, p7])
        for j in range(10):
            if early_timing_pullback(xs, 0, j):
                c1_pb_true += 1
                print(f"  [C1 PB TRUE] ps={[p0,p1,p2,p3,p4,p5,p6,p7]} j={j}")
            if carry_class(DEFAULT_PARAMS, xs, 0, j) == 1:
                c1_cls1_true += 1
                print(f"  [C1 CLS1 TRUE] ps={[p0,p1,p2,p3,p4,p5,p6,p7]} j={j}")
        ends = carry_ends(DEFAULT_PARAMS, xs, 0)
        if ends != [(4, 0)]:
            c1_cls0_not4 += 1
            print(f"  [C1 ENDS != [(4,0)]] ps={[p0,p1,p2,p3,p4,p5,p6,p7]} ends={ends}")
        w4 = window_opt(xs, 0, 4)
        if w4 is None or w4.departure_index("up", xs) != 3:
            c1_z1_not_dep3 += 1
    print(f"  C1 全量穷举 (价位0..7): 总数={c1_total}, pb_true={c1_pb_true}, cls1_true={c1_cls1_true}, ends!=[(4,0)]={c1_cls0_not4}, dep!=3={c1_z1_not_dep3}")

    print("\n=== 实验 E：第 7 项 规则级确定性与多候选 score=1/2 见证 ===")
    tie_fails = 0
    multi_upgrade_ex = None
    for trial in range(20000):
        L = rng.randint(5, 14)
        xs = rand_general_segs(rng, L, max_v=4)
        for p in ALL_PARAMS:
            ends = carry_ends(p, xs, 0)
            if ends:
                mx = max(sc for _, sc in ends)
                winners = [j for j, sc in ends if sc == mx]
                if len(winners) != 1:
                    tie_fails += 1
                if p == DEFAULT_PARAMS and multi_upgrade_ex is None:
                    scores = [sc for _, sc in ends]
                    if 2 in scores and 1 in scores:
                        multi_upgrade_ex = (xs, ends)
    print(f"  20,000x8 次确定性抽检并列违例: {tie_fails}")
    print(f"  默认档同时存在 score=2 与 score=1 候选见证: {multi_upgrade_ex}")

if __name__ == "__main__":
    main()
