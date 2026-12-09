#!/usr/bin/env python3
"""
FM-24 (#2695) M9 TrendType 小模型实算与穷举验证脚本。
完全忠实复现 Chan/Defs/Order/IntervalAlg.lean、Chan/Defs/Center/Center.lean、
Chan/Defs/Level/TrendType.lean 与 Chan/Defs/Level/Rule.lean 中的核心定义，
用于写 Lean 陈述前核对各项结论、边界与反例。
"""

from dataclasses import dataclass
from itertools import product
from typing import List, Optional, Tuple


@dataclass(frozen=True)
class Bar:
    lo: int
    hi: int

    def __post_init__(self):
        assert self.lo <= self.hi


@dataclass(frozen=True)
class Seg:
    d: str  # 'up' or 'down'
    lo: int
    hi: int
    entry: int
    exit: int

    @property
    def range(self) -> Bar:
        return Bar(self.lo, self.hi)

    @property
    def zig_start(self) -> int:
        return self.lo if self.d == "up" else self.hi

    @property
    def zig_end(self) -> int:
        return self.hi if self.d == "up" else self.lo


def overlaps(a: Bar, b: Bar) -> bool:
    return max(a.lo, b.lo) <= min(a.hi, b.hi)


def gap_up(a: Bar, b: Bar) -> bool:
    return a.hi < b.lo


def gap_down(a: Bar, b: Bar) -> bool:
    return b.hi < a.lo


def hull_interval(a: Bar, bs: List[Bar]) -> Bar:
    lo, hi = a.lo, a.hi
    for b in bs:
        lo = min(lo, b.lo)
        hi = max(hi, b.hi)
    return Bar(lo, hi)


def seed_bounds(a: Seg, b: Seg, c: Seg) -> Tuple[int, int]:
    return (max(a.lo, b.lo, c.lo), min(a.hi, b.hi, c.hi))


def can_seed_center(xs: List[Seg], i: int) -> bool:
    if i + 2 >= len(xs):
        return False
    lo, hi = seed_bounds(xs[i], xs[i + 1], xs[i + 2])
    return lo <= hi


@dataclass(frozen=True)
class Center:
    start: int
    cover: Tuple[Seg, ...]
    core: Bar

    @property
    def stop(self) -> int:
        return self.start + len(self.cover)

    @property
    def z_segs(self) -> List[Seg]:
        d0 = self.cover[0].d
        return [s for s in self.cover if s.d == d0]

    @property
    def z_zone_hull(self) -> Bar:
        return hull_interval(self.core, [s.range for s in self.z_segs])

    @property
    def zone_hull(self) -> Bar:
        return hull_interval(self.core, [s.range for s in self.cover])


def window_opt(xs: List[Seg], i: int, j: int) -> Optional[Center]:
    if j > len(xs) or j < i + 3:
        return None
    cov = tuple(xs[i:j])
    lo, hi = seed_bounds(cov[0], cov[1], cov[2])
    if lo > hi:
        return None
    core = Bar(lo, hi)
    for s in cov[3:]:
        if not overlaps(core, s.range):
            return None
    return Center(i, cov, core)


def rel_pos(c1: Bar, h1: Bar, c2: Bar, h2: Bar) -> str:
    if gap_up(h1, h2):
        return "separatedUp"
    if gap_down(h1, h2):
        return "separatedDown"
    if gap_up(c1, c2):
        return "expansionUp"
    if gap_down(c1, c2):
        return "expansionDown"
    return "coresOverlap"


@dataclass(frozen=True)
class Finished:
    first: int
    stop: int
    centers: Tuple[Center, ...]


def is_valid_finished(xs: List[Seg], b: Finished) -> bool:
    if not (b.first < b.stop <= len(xs)):
        return False
    for z in b.centers:
        if not (b.first <= z.start and z.stop <= b.stop):
            return False
        if tuple(xs[z.start : z.stop]) != z.cover:
            return False
    for idx in range(len(b.centers) - 1):
        if not (b.centers[idx].stop <= b.centers[idx + 1].start):
            return False
    for i in range(b.first, b.stop):
        if i + 3 <= b.stop and can_seed_center(xs, i):
            if not any(i < z.stop and z.start < i + 3 for z in b.centers):
                return False
    return True


def classify_trend(b: Finished) -> Optional[str]:
    cs = b.centers
    if len(cs) == 0:
        return None
    if len(cs) == 1:
        return "consolidation"
    pairs = list(zip(cs, cs[1:]))
    if all(gap_up(p[0].z_zone_hull, p[1].z_zone_hull) for p in pairs):
        return "uptrend"
    if all(gap_down(p[0].z_zone_hull, p[1].z_zone_hull) for p in pairs):
        return "downtrend"
    return None


def dual_seg(s: Seg, M: int) -> Seg:
    # Reverse order on [0..M] via p -> M - p
    nd = "down" if s.d == "up" else "up"
    return Seg(nd, M - s.hi, M - s.lo, M - s.entry, M - s.exit)


def dual_kind(k: Optional[str]) -> Optional[str]:
    if k == "uptrend":
        return "downtrend"
    if k == "downtrend":
        return "uptrend"
    return k


def dual_finished(xs: List[Seg], b: Finished, M: int) -> Tuple[List[Seg], Finished]:
    xs_d = [dual_seg(s, M) for s in xs]
    cs_d = []
    for z in b.centers:
        cov_d = tuple(dual_seg(s, M) for s in z.cover)
        core_d = Bar(M - z.core.hi, M - z.core.lo)
        cs_d.append(Center(z.start, cov_d, core_d))
    return xs_d, Finished(b.first, b.stop, tuple(cs_d))


def poly_segs(ps: List[int]) -> List[Seg]:
    res = []
    for a, b in zip(ps, ps[1:]):
        d = "up" if a < b else "down"
        res.append(Seg(d, min(a, b), max(a, b), a, b))
    return res


def is_zigzag(xs: List[Seg]) -> bool:
    for a, b in zip(xs, xs[1:]):
        if a.d == b.d or a.zig_end != b.zig_start:
            return False
    return True


def all_finished_for(xs: List[Seg], first: int, stop: int) -> List[Finished]:
    # Enumerate all valid center lists inside [first, stop)
    cands_by_start = {}
    for s in range(first, stop - 2):
        for e in range(s + 3, stop + 1):
            z = window_opt(xs, s, e)
            if z is not None:
                cands_by_start.setdefault(s, []).append(z)

    results = []

    def dfs(pos: int, chosen: List[Center]):
        b = Finished(first, stop, tuple(chosen))
        if is_valid_finished(xs, b):
            results.append(b)
        for s in range(pos, stop - 2):
            for z in cands_by_start.get(s, []):
                dfs(z.stop, chosen + [z])

    dfs(first, [])
    return results


def test_items_1_2_4():
    print("=== 实算 1：项 1、2、4 充要条件、互斥性与对偶性核对 ===")
    # 枚举小规模段列，构造全部合法 Finished 块
    M = 6
    # 生成有代表性的小段（含交替与非交替、相触、分离、重叠）
    sample_bars = [Bar(0, 1), Bar(1, 2), Bar(2, 3), Bar(3, 4), Bar(4, 5), Bar(0, 2), Bar(2, 4), Bar(4, 6)]
    checked_blocks = 0
    counts = {None: 0, "consolidation": 0, "uptrend": 0, "downtrend": 0}
    down_seed_uptrend_witness = None
    touch_none_witness = None
    mixed_none_witness = None
    expansion_none_witness = None

    # 1) 测试 6 段非交替与交替样本（含 0/1/2 枢）
    seqs = [
        # 2 段无枢
        [Seg("up", 0, 1, 0, 1), Seg("down", 0, 1, 1, 0)],
        # 3 段无重叠
        [Seg("up", 0, 1, 0, 1), Seg("down", 2, 3, 3, 2), Seg("up", 4, 5, 4, 5)],
        # 6 段两枢，外缘相触 [0,2] 与 [2,4]
        [Seg("up", 0, 2, 0, 2), Seg("down", 0, 2, 2, 0), Seg("up", 0, 2, 0, 2),
         Seg("down", 2, 4, 4, 2), Seg("up", 2, 4, 2, 4), Seg("down", 2, 4, 4, 2)],
        # 6 段两枢，核不交 [0,1] vs [3,4]，教义外缘相交 [0,3] vs [2,4]
        [Seg("up", 0, 3, 0, 3), Seg("down", 0, 1, 1, 0), Seg("up", 0, 1, 0, 1),
         Seg("down", 2, 4, 4, 2), Seg("up", 3, 4, 3, 4), Seg("down", 3, 4, 4, 3)],
        # 6 段两枢，全向下却成 uptrend（验证不检查成核三段方向）
        [Seg("down", 0, 1, 1, 0), Seg("down", 0, 1, 1, 0), Seg("down", 0, 1, 1, 0),
         Seg("down", 2, 3, 3, 2), Seg("down", 2, 3, 3, 2), Seg("down", 2, 3, 3, 2)],
        # 6 段 AltSeq 紧界 uptrend（允许中枢间缺口）
        [Seg("up", 0, 1, 0, 1), Seg("down", 0, 1, 1, 0), Seg("up", 0, 1, 0, 1),
         Seg("down", 2, 3, 3, 2), Seg("up", 2, 3, 2, 3), Seg("down", 2, 3, 3, 2)],
        # 9 段三枢方向混杂（上后下）
        [Seg("up", 0, 1, 0, 1), Seg("down", 0, 1, 1, 0), Seg("up", 0, 1, 0, 1),
         Seg("down", 3, 4, 4, 3), Seg("up", 3, 4, 3, 4), Seg("down", 3, 4, 4, 3),
         Seg("up", 0, 1, 0, 1), Seg("down", 0, 1, 1, 0), Seg("up", 0, 1, 0, 1)],
        # 7 段 Zigzag 上涨（standardUp7Segs 风格）
        poly_segs([4, 0, 3, 1, 6, 4, 5, 4])[:7],
    ]
    # 再加上大量随机小段列
    import random
    rng = random.Random(2695)
    for _ in range(400):
        n = rng.randint(1, 9)
        xs = []
        for _i in range(n):
            b = rng.choice(sample_bars)
            d = rng.choice(["up", "down"])
            en, ex = (b.lo, b.hi) if d == "up" else (b.hi, b.lo)
            xs.append(Seg(d, b.lo, b.hi, en, ex))
        seqs.append(xs)

    for xs in seqs:
        for b in all_finished_for(xs, 0, len(xs)):
            checked_blocks += 1
            k = classify_trend(b)
            counts[k] += 1

            # 校验项 1 充要条件
            cs = b.centers
            is_cons = len(cs) == 1
            is_up = len(cs) >= 2 and all(gap_up(a.z_zone_hull, c.z_zone_hull) for a, c in zip(cs, cs[1:]))
            is_dn = len(cs) >= 2 and all(gap_down(a.z_zone_hull, c.z_zone_hull) for a, c in zip(cs, cs[1:]))
            assert (k == "consolidation") == is_cons
            assert (k == "uptrend") == is_up
            assert (k == "downtrend") == is_dn
            assert (k is not None) == (is_cons or is_up or is_dn)

            # 校验项 2 三条件两两互斥
            assert sum([is_cons, is_up, is_dn]) <= 1

            # 校验项 3 一般下界：趋势必 >= 6 段，有值必 >= 3 段
            if k is not None:
                assert b.stop - b.first >= 3
            if k in ("uptrend", "downtrend"):
                assert b.stop - b.first >= 6

            # 校验项 4 对偶性
            xs_d, b_d = dual_finished(xs, b, M)
            assert is_valid_finished(xs_d, b_d)
            assert classify_trend(b_d) == dual_kind(k)

            # 收集见证
            if k == "uptrend" and all(s.d == "down" for z in cs for s in z.cover) and down_seed_uptrend_witness is None:
                down_seed_uptrend_witness = (xs, b)
            if k is None and len(cs) == 2 and cs[0].z_zone_hull.hi == cs[1].z_zone_hull.lo and touch_none_witness is None:
                touch_none_witness = (xs, b)
            if k is None and len(cs) == 3 and gap_up(cs[0].z_zone_hull, cs[1].z_zone_hull) and gap_down(cs[1].z_zone_hull, cs[2].z_zone_hull) and mixed_none_witness is None:
                mixed_none_witness = (xs, b)
            if k is None and len(cs) == 2 and rel_pos(cs[0].core, cs[0].z_zone_hull, cs[1].core, cs[1].z_zone_hull) == "expansionUp" and expansion_none_witness is None:
                expansion_none_witness = (xs, b)

    print(f"检验合法 Finished 块总数: {checked_blocks}")
    print(f"各分类统计: {counts}")
    print(f"充要条件 / 互斥性 / 长度下界 / 对偶性 全部断言 0 反例。")
    print(f"已找到全向下成核却判 uptrend 见证: {down_seed_uptrend_witness is not None}")
    print(f"已找到外缘恰相触判 none 见证: {touch_none_witness is not None}")
    print(f"已找到三枢方向混杂判 none 见证: {mixed_none_witness is not None}")
    print(f"已找到核不交而教义外缘相交判 none 见证: {expansion_none_witness is not None}")


def test_item_3_zigzag_exact_bound():
    print("\n=== 实算 2：项 3 Zigzag 精确穷举（n = 1..6 与 n = 7） ===")
    # 枚举价位域 {0, 1, 2, 3, 4} 上的全部严格 Zigzag 折线（长度 n = 1..6）
    for n in range(1, 7):
        total_zz = 0
        trend_count = 0
        # 严格交替折线：首段向上或向下
        for start_dir in (1, -1):
            # 递归生成长度 n 的严格交替价位序列（n+1 个点）
            def gen(pts: List[int], step: int, cur_dir: int):
                nonlocal total_zz, trend_count
                if step == n:
                    xs = poly_segs(pts)
                    assert is_zigzag(xs)
                    total_zz += 1
                    for b in all_finished_for(xs, 0, n):
                        k = classify_trend(b)
                        if k in ("uptrend", "downtrend"):
                            trend_count += 1
                    return
                last = pts[-1]
                rng = range(last + 1, 5) if cur_dir == 1 else range(0, last)
                for nxt in rng:
                    gen(pts + [nxt], step + 1, -cur_dir)

            for p0 in range(5):
                gen([p0], 0, start_dir)
        print(f"Zigzag 长度 n={n}（值域 0..4 全穷举）: 折线数={total_zz}, 趋势块数={trend_count}")

    # 验证 n=7 存在两种 Zigzag 趋势构造
    # 类型 A：[0,4) + [4,7)
    ps_a = [3, 0, 2, 1, 6, 4, 5, 4]
    xs_a = poly_segs(ps_a)
    assert is_zigzag(xs_a)
    bs_a = [b for b in all_finished_for(xs_a, 0, 7) if classify_trend(b) == "uptrend"]
    # 类型 B：[0,3) + 独立连接段 s3 + [4,7)
    ps_b = [2, 0, 1, 0, 5, 3, 4, 3]
    xs_b = poly_segs(ps_b)
    assert is_zigzag(xs_b)
    bs_b = [b for b in all_finished_for(xs_b, 0, 7) if classify_trend(b) == "uptrend"]
    print(f"Zigzag n=7 类型A ([0,4)+[4,7)) uptrend 块数: {len(bs_a)}, 样例={[(z.start, z.stop) for z in bs_a[0].centers]}")
    print(f"Zigzag n=7 类型B ([0,3)+b+[4,7)) uptrend 块数: {len(bs_b)}, 样例={[(z.start, z.stop) for z in bs_b[0].centers]}")


def test_item_6_decomp_and_higher_center():
    print("\n=== 实算 3：项 6 分解定理一（贪心存在性）与三块高一级中枢 ===")
    # 验证贪心分解定理一：任意有限段列 xs，存在可成核三段 <=> 存在覆盖 [0, len(xs)) 的有分类相邻完成块链
    import random
    rng = random.Random(269506)
    sample_bars = [Bar(0, 1), Bar(1, 2), Bar(2, 3), Bar(0, 2), Bar(1, 3), Bar(0, 3)]
    has_seed_cnt = 0
    no_seed_cnt = 0
    for _ in range(1000):
        n = rng.randint(1, 10)
        xs = []
        for _i in range(n):
            b = rng.choice(sample_bars)
            d = rng.choice(["up", "down"])
            en, ex = (b.lo, b.hi) if d == "up" else (b.hi, b.lo)
            xs.append(Seg(d, b.lo, b.hi, en, ex))
        seeds = [i for i in range(max(0, n - 2)) if can_seed_center(xs, i)]
        if not seeds:
            no_seed_cnt += 1
            # 不存在任何有值块
            for s in range(n):
                for e in range(s + 1, n + 1):
                    for b in all_finished_for(xs, s, e):
                        assert classify_trend(b) is None
        else:
            has_seed_cnt += 1
            # 贪心选取不交 3 段中枢
            chosen = []
            pos = 0
            while pos + 3 <= n:
                if can_seed_center(xs, pos):
                    z = window_opt(xs, pos, pos + 3)
                    assert z is not None
                    chosen.append(z)
                    pos += 3
                else:
                    pos += 1
            assert len(chosen) >= 1
            # 构造相邻完成块链覆盖 [0, n)
            blocks = []
            for idx, z in enumerate(chosen):
                fst = 0 if idx == 0 else chosen[idx - 1].stop
                stp = n if idx == len(chosen) - 1 else z.stop
                blk = Finished(fst, stp, (z,))
                assert is_valid_finished(xs, blk)
                assert classify_trend(blk) == "consolidation"
                blocks.append(blk)
            assert blocks[0].first == 0 and blocks[-1].stop == n
            for a, b in zip(blocks, blocks[1:]):
                assert a.stop == b.first
    print(f"分解定理一随机验证 1000 组: 有成核三段={has_seed_cnt}（全部贪心分解成功）, 无成核三段={no_seed_cnt}（全部无有分类完成块）。")

    # 校验三区间 Helly 与相邻重叠
    bars = [Bar(lo, hi) for lo in range(5) for hi in range(lo, 5)]
    helly_checked = 0
    no_adj_counter = None
    no_13_counter = None
    for b1 in bars:
        for b2 in bars:
            for b3 in bars:
                helly_checked += 1
                triple = max(b1.lo, b2.lo, b3.lo) <= min(b1.hi, b2.hi, b3.hi)
                if overlaps(b1, b2) and overlaps(b2, b3):
                    assert triple == overlaps(b1, b3)
                    if not overlaps(b1, b3) and no_13_counter is None:
                        no_13_counter = (b1, b2, b3)
                else:
                    if overlaps(b1, b3) and not triple and no_adj_counter is None:
                        no_adj_counter = (b1, b2, b3)
    print(f"三区间全穷举 {helly_checked} 组: 相邻重叠前提下 (三者共交 <=> 第1与第3重叠) 0 反例。")
    print(f"去相邻重叠反例: {no_adj_counter}")
    print(f"去第1与第3重叠反例: {no_13_counter}")


def test_trend_forming_prospect_bound():
    print("\n=== 实算 4：TrendFormingProspect 最小步数与对偶性 ===")
    # 复现 thirdAt 和 TrendFormingProspect
    def leaves_up(z: Center, s: Seg) -> bool:
        return z.core.hi < s.lo

    def leaves_down(z: Center, s: Seg) -> bool:
        return s.hi < z.core.lo

    def third_shape_at(z: Center, d: str, xs: List[Seg], k: int) -> bool:
        if tuple(xs[z.start : z.stop]) != z.cover:
            return False
        if k + 1 >= len(xs):
            return False
        leave, back = xs[k], xs[k + 1]
        if d == "up":
            pos_ok = (k + 1 == z.stop) or (k == z.stop and leaves_up(z, leave))
            ev_ok = (z.core.hi < leave.hi) and (back.d == "down") and leaves_up(z, back)
            return pos_ok and ev_ok
        else:
            pos_ok = (k + 1 == z.stop) or (k == z.stop and leaves_down(z, leave))
            ev_ok = (leave.lo < z.core.lo) and (back.d == "up") and leaves_down(z, back)
            return pos_ok and ev_ok

    def first_shape_index(z: Center, d: str, xs: List[Seg]) -> Optional[int]:
        for k in [z.stop - 1, z.stop]:
            if third_shape_at(z, d, xs, k):
                return k
        return None

    def third_at(z: Center, d: str, xs: List[Seg], k: int) -> bool:
        return (z.start + 3 <= k) and (first_shape_index(z, d, xs) == k)

    def departure_index(z: Center, d: str, xs: List[Seg]) -> Optional[int]:
        for k in [z.stop - 1, z.stop]:
            if third_at(z, d, xs, k):
                return k
        return None

    def trend_forming_prospect(xs: List[Seg], centers: List[Center], d: str, at_cut: int) -> bool:
        if len(centers) != 1:
            return False
        z = centers[0]
        k = departure_index(z, d, xs[:at_cut])
        if k is None:
            return False
        follow = xs[k + 2 : at_cut]
        if at_cut > len(xs):
            return False
        if not all((leaves_up(z, x) if d == "up" else leaves_down(z, x)) for x in follow):
            return False
        if k >= len(xs):
            return False
        leave = xs[k]
        return any(
            x.d == d and ((leave.hi < x.hi) if d == "up" else (x.lo < leave.lo))
            for x in follow
        )

    # 6 段极小见证（Zigzag！）：[10, 6, 9, 7, 15, 11, 18] -> 6 段！
    ps6 = [10, 6, 9, 7, 15, 11, 18]
    xs6 = poly_segs(ps6)
    assert is_zigzag(xs6) and len(xs6) == 6
    z0 = window_opt(xs6, 0, 4)
    assert z0 is not None
    assert trend_forming_prospect(xs6, [z0], "up", 5) is False
    assert trend_forming_prospect(xs6, [z0], "up", 6) is True
    # 核对对偶
    M = 20
    xs6_d = [dual_seg(s, M) for s in xs6]
    z0_d = window_opt(xs6_d, 0, 4)
    assert z0_d is not None
    assert trend_forming_prospect(xs6_d, [z0_d], "down", 6) is True
    assert trend_forming_prospect(xs6_d, [z0_d], "up", 6) is False
    print("6 段 Zigzag 折线 [10,6,9,7,15,11,18]: atCut=5 为 False, atCut=6 为 True; 对偶方向翻转为 True。")


if __name__ == "__main__":
    test_items_1_2_4()
    test_item_3_zigzag_exact_bound()
    test_item_6_decomp_and_higher_center()
    test_trend_forming_prospect_bound()
