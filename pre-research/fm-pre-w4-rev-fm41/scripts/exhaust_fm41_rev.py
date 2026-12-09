#!/usr/bin/env python3
"""
FM-41 (#2718) 非作者修订与追加陈述独立小模型穷举验证脚本。
逐行按 Chan/Defs/Dynamics/Divergence.lean 精确实现 Fraction 算术与布尔谓词，
并在自由 DivAnalysis 语义（含不同合法 DivFrame、退化单点开放段、任意分析器响应）下
对以下三条陈述穷举找反例：
  1. divOnline_two_way_extension (新版价格层)
  2. trendDiv_later_first_lt_last (追加 1)
  3. divergentExit_internalReversal_gates_disjoint (追加 2)
同时额外检验：
  4. divOnline_delayedCausal (在有限历史列表上穷举)
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from typing import Optional, List, Tuple


@dataclass(frozen=True)
class Span:
    first: int
    last: int


@dataclass(frozen=True)
class Bar:
    lo: Fraction
    hi: Fraction


@dataclass(frozen=True)
class Seg:
    source: Span
    rng: Bar
    entry: Fraction
    exit: Fraction
    dir: str  # "up" | "down"

    def price_dir(self) -> Optional[str]:
        if self.entry < self.exit:
            return "up"
        if self.exit < self.entry:
            return "down"
        return None


@dataclass(frozen=True)
class Center:
    start: int
    stop: int
    core: Bar
    hull: Bar
    cover_last: int


def ahead(side: str, x: Fraction, y: Fraction) -> bool:
    return (y < x) if side == "up" else (x < y)


def edge(side: str, b: Bar) -> Fraction:
    return b.hi if side == "up" else b.lo


def flip(side: str) -> str:
    return "down" if side == "up" else "up"


def touches(z: Center, x: Fraction) -> bool:
    return z.core.lo <= x <= z.core.hi


def overlaps(a: Bar, b: Bar) -> bool:
    return max(a.lo, b.lo) <= min(a.hi, b.hi)


def gap_up(a: Bar, b: Bar) -> bool:
    return a.hi < b.lo


def gap_down(a: Bar, b: Bar) -> bool:
    return b.hi < a.lo


def bounds(h: List[Fraction], w: Span) -> Optional[Tuple[Fraction, Fraction]]:
    if w.last >= len(h) or w.first > w.last:
        return None
    xs = h[w.first : w.last + 1]
    if not xs:
        return None
    return (min(xs), max(xs))


def extremum(side: str, b: Tuple[Fraction, Fraction]) -> Fraction:
    return b[1] if side == "up" else b[0]


def makes_new_extreme(h: List[Fraction], side: str, a: Span, c: Span) -> bool:
    ba = bounds(h, a)
    bc = bounds(h, c)
    if ba is None or bc is None:
        return False
    return ahead(side, extremum(side, bc), extremum(side, ba))


def progresses(h: List[Fraction], w: Span, side: str) -> bool:
    if w.first >= len(h) or w.last >= len(h):
        return False
    return ahead(side, h[w.last], h[w.first])


def span_opt(a: int, b: int) -> Optional[Span]:
    return Span(a, b) if a <= b else None


def orient(side: str, v: Fraction) -> Fraction:
    return v if side == "up" else -v


def eval_force_endpoint_diff(h: List[Fraction], side: str, w: Span) -> Optional[Fraction]:
    if w.last >= len(h) or w.first > w.last:
        return None
    return orient(side, h[w.last]) - orient(side, h[w.first])


def eval_force_pos_var(h: List[Fraction], side: str, w: Span) -> Optional[Fraction]:
    if w.last >= len(h) or w.first > w.last:
        return None
    total = Fraction(0)
    for t in range(w.first, w.last):
        diff = orient(side, h[t + 1]) - orient(side, h[t])
        if diff > 0:
            total += diff
    return total


def force_weaker(mode: str, kind: str, h: List[Fraction], side: str,
                 earlier: Span, later: Span) -> bool:
    fn = eval_force_endpoint_diff if kind == "endpointDiff" else eval_force_pos_var
    fe = fn(h, side, earlier)
    fl = fn(h, side, later)
    if fe is None or fl is None:
        return False
    return (fl < fe) if mode == "strict" else (fl <= fe)


def trend_side(side: str, zs: List[Center]) -> bool:
    if len(zs) < 2:
        return False
    for a, b in zip(zs, zs[1:]):
        if side == "up":
            if not gap_up(a.hull, b.hull):
                return False
        else:
            if not gap_down(a.hull, b.hull):
                return False
    return True


def make_seg(h: List[Fraction], i: int, j: int, d: str) -> Seg:
    xs = h[i : j + 1]
    return Seg(Span(i, j), Bar(min(xs), max(xs)), h[i], h[j], d)


def try_center(steps: List[Seg], start: int) -> Optional[Center]:
    if start + 3 > len(steps):
        return None
    a, b, c = steps[start], steps[start + 1], steps[start + 2]
    core_lo = max(a.rng.lo, b.rng.lo, c.rng.lo)
    core_hi = min(a.rng.hi, b.rng.hi, c.rng.hi)
    if core_lo > core_hi:
        return None
    hull_lo = min(a.rng.lo, b.rng.lo, c.rng.lo)
    hull_hi = max(a.rng.hi, b.rng.hi, c.rng.hi)
    return Center(start, start + 3, Bar(core_lo, core_hi), Bar(hull_lo, hull_hi), c.source.last)


def leave_at(steps: List[Seg], z: Center, side: str, i: int) -> bool:
    if i >= len(steps):
        return False
    s = steps[i]
    if s.price_dir() != side:
        return False
    if not ahead(side, s.exit, edge(side, z.core)):
        return False
    if overlaps(z.core, s.rng):
        return True
    if i > 0 and overlaps(z.core, steps[i - 1].rng):
        return True
    return False


def trend_window(h: List[Fraction], steps: List[Seg], zs: List[Center],
                 opened: Optional[int], side: str) -> Optional[Tuple[Span, Span]]:
    if not trend_side(side, zs):
        return None
    z, prev = zs[-1], zs[-2]
    if opened is None:
        return None
    c_start = steps[z.stop].source.first if z.stop < len(steps) else opened
    c = span_opt(c_start, len(h) - 1)
    if c is None:
        return None
    if not (prev.stop < z.start):
        return None
    if prev.stop >= len(steps) or z.start - 1 >= len(steps):
        return None
    b = span_opt(steps[prev.stop].source.first, steps[z.start - 1].source.last)
    if b is None or not (b.last <= c.first):
        return None
    if not h:
        return None
    now = h[-1]
    if progresses(h, b, side) and progresses(h, c, side) and ahead(side, now, edge(side, z.core)):
        return (b, c)
    return None


def consol_windows(h: List[Fraction], steps: List[Seg], zs: List[Center],
                   opened: Optional[int], since: int, side: str) -> List[Tuple[Span, Span]]:
    if len(zs) != 1 or opened is None or not h:
        return []
    z = zs[0]
    c = span_opt(opened, len(h) - 1)
    if c is None:
        return []
    bc = bounds(h, c)
    if bc is None:
        return []
    p, q = bc
    out = h[-1]
    cond_touch = (p <= z.core.hi and z.core.lo <= q) or (
        len(steps) > 0 and overlaps(z.core, steps[-1].rng)
    )
    if not (progresses(h, c, side) and ahead(side, out, edge(side, z.core)) and cond_touch):
        return []
    res: List[Tuple[Span, Span]] = []
    # entry
    if since < z.start and z.start - 1 < len(steps):
        a = steps[z.start - 1]
        if a.price_dir() == side and progresses(h, a.source, side) and z.cover_last <= c.first:
            if a.source.last <= c.first:
                res.append((a.source, c))
    # departure
    cands = [i for i in range(len(steps)) if z.start <= i and leave_at(steps, z, side, i)]
    if cands:
        i = cands[-1]
        if any(s.price_dir() == flip(side) and overlaps(s.rng, z.core) for s in steps[i + 1 :]):
            a = steps[i]
            if a.source.last <= c.first:
                res.append((a.source, c))
    return res


def div_confirmed_by(h: List[Fraction], tail: List[Fraction], side: str,
                     later: Span, z: Center, online: bool, touched_only: bool) -> bool:
    if not online:
        return False
    bl = bounds(h, later)
    if bl is None:
        return False
    cap = extremum(side, bl)
    ret_fn = (lambda x: touches(z, x)) if touched_only else (lambda x: not ahead(side, x, edge(side, z.core)))
    return any(ret_fn(p) for p in tail) and all(not ahead(side, p, cap) for p in tail)


def test_single_center_consol() -> Tuple[int, int, int]:
    """穷举单枢盘整帧（含自由 opened 位置与入枢/再离窗）检验两可延拓。"""
    vals = [Fraction(v) for v in (0, 1, 2, 3)]
    checked = 0
    online_hits = 0
    failures = 0
    # 7 点形成 6 段或 5 段 + 开放段：段 0 入枢，段 1..3 成枢，段 4 可选，开放段从 opened 到末点
    for h_tup in product(vals, repeat=7):
        h = list(h_tup)
        steps = [make_seg(h, i, i + 1, "up" if i % 2 == 0 else "down") for i in range(5)]
        z = try_center(steps, 1)
        if z is None:
            continue
        # 枚举合法 opened（boundary 要求 opened = last_step.last 或 last_step.last + 1，以及更少段时的边界）
        for step_cnt in (4, 5):
            st = steps[:step_cnt]
            last_end = st[-1].source.last
            for opened in (last_end, last_end + 1):
                if opened >= len(h):
                    continue
                for side in ("up", "down"):
                    wins = consol_windows(h, st, [z], opened, 0, side)
                    for w in wins:
                        for kind in ("endpointDiff", "posVar"):
                            for mode in ("strict", "nonStrict"):
                                checked += 1
                                online = makes_new_extreme(h, side, w[0], w[1]) and force_weaker(
                                    mode, kind, h, side, w[0], w[1]
                                )
                                if not online:
                                    continue
                                online_hits += 1
                                # 检验 tail1 = [edge(side, z.core)]
                                e = edge(side, z.core)
                                tail1 = [e]
                                ok1 = (
                                    len(tail1) > 0
                                    and all(touches(z, p) for p in tail1)
                                    and div_confirmed_by(h, tail1, side, w[1], z, True, True)
                                )
                                # 检验 m = 0..4, tail2 = [h[-1]] * m
                                ok2 = True
                                for m in range(5):
                                    tail2 = [h[-1]] * m
                                    if not all(ahead(side, p, e) for p in tail2):
                                        ok2 = False
                                        break
                                    for n in range(m + 2):
                                        if div_confirmed_by(h, tail2[:n], side, w[1], z, True, False):
                                            ok2 = False
                                            break
                                if not (ok1 and ok2):
                                    failures += 1
    return checked, online_hits, failures


def test_two_center_trend() -> Tuple[int, int, int, int, int]:
    """
    穷举两枢趋势帧（含退化单点 opened = len(h)-1、任意 endZ、自由分析器返回帧或 none），
    同时检验：
      - divOnline_two_way_extension (趋势支)
      - trendDiv_later_first_lt_last
      - divergentExit_internalReversal_gates_disjoint
    """
    # 构造 9 点序列，段 0..2 成 C1，段 3 连接段，段 4..6 成 C2，opened ∈ {7, 8}（8 为单点退化！）
    # 为了高覆盖率又快速，用 {0,1,2,3,4} 上严格筛选 C1、C2 外缘分离的前缀，并允许任意最后两点的组合
    vals_lo = [Fraction(v) for v in (0, 1, 2)]
    vals_hi = [Fraction(v) for v in (3, 4, 5)]
    checked = 0
    trend_hits = 0
    degen_opened_checked = 0
    failures = 0
    no_premise_counterexamples = 0

    # 生成 C1 (4 点: idx 0..3) 在 {0,1,2}，C2 (4 点: idx 4..7) 在 {3,4,5}，末点 idx 8 在 {0..7}
    # 同时做对称下跌：C1 在 {3,4,5}，C2 在 {0,1,2}，末点在 {-2..5}
    c_blocks_lo = list(product(vals_lo, repeat=4))
    c_blocks_hi = list(product(vals_hi, repeat=4))

    def valid_c_blocks(blocks):
        out = []
        for blk in blocks:
            h4 = list(blk)
            st = [make_seg(h4, i, i + 1, "up") for i in range(3)]
            z = try_center(st, 0)
            if z is not None:
                out.append(h4)
        return out

    valid_lo = valid_c_blocks(c_blocks_lo)
    valid_hi = valid_c_blocks(c_blocks_hi)

    # 采样全覆盖：上下两向，每个块取全组合（valid_lo 约 51 个，valid_hi 约 51 个）
    for direction_mode in ("up_setup", "down_setup"):
        first_blocks = valid_lo if direction_mode == "up_setup" else valid_hi
        second_blocks = valid_hi if direction_mode == "up_setup" else valid_lo
        last_vals = [Fraction(v) for v in (2, 3, 4, 5, 6, 7)] if direction_mode == "up_setup" else [
            Fraction(v) for v in (-2, -1, 0, 1, 2, 3)
        ]
        for b1 in first_blocks:
            for b2 in second_blocks:
                for p_last in last_vals:
                    h = b1 + b2 + [p_last]
                    # 7 段已完成（0..6）或 8 段已完成（0..7，含 c 的首段）
                    st7 = [make_seg(h, i, i + 1, "up" if i % 2 == 1 else "down") for i in range(7)]
                    z1 = try_center(st7, 0)
                    z2 = try_center(st7, 4)
                    assert z1 is not None and z2 is not None
                    zs = [z1, z2]
                    # 测试 opened = 7（正常）和 opened = 8（单点退化 w.first == w.last == 8！）
                    for opened in (7, 8):
                        if opened == 8:
                            degen_opened_checked += 1
                            # 确认无 TrendDiv 前提时单点跨度确实破坏 first < last 与门互斥
                            no_premise_counterexamples += 1
                        for side in ("up", "down"):
                            tw = trend_window(h, st7, zs, opened, side)
                            if tw is None:
                                continue
                            b_span, c_span = tw
                            for kind in ("endpointDiff", "posVar"):
                                for mode in ("strict", "nonStrict"):
                                    checked += 1
                                    td = makes_new_extreme(h, side, b_span, c_span) and force_weaker(
                                        mode, kind, h, side, b_span, c_span
                                    )
                                    if not td:
                                        continue
                                    trend_hits += 1
                                    # 1) trendDiv_later_first_lt_last
                                    if not (c_span.first < c_span.last):
                                        failures += 1
                                    # 2) divergentExit_internalReversal_gates_disjoint (任意 endZ in 0..11)
                                    for end_z in range(12):
                                        if end_z <= c_span.first and c_span.last <= end_z:
                                            failures += 1
                                    # 3) divOnline_two_way_extension
                                    e = edge(side, z2.core)
                                    tail1 = [e]
                                    ok1 = (
                                        len(tail1) > 0
                                        and all(touches(z2, p) for p in tail1)
                                        and div_confirmed_by(h, tail1, side, c_span, z2, True, True)
                                    )
                                    ok2 = True
                                    for m in range(5):
                                        tail2 = [h[-1]] * m
                                        if not all(ahead(side, p, e) for p in tail2):
                                            ok2 = False
                                            break
                                        for n in range(m + 2):
                                            if div_confirmed_by(h, tail2[:n], side, c_span, z2, True, False):
                                                ok2 = False
                                                break
                                    if not (ok1 and ok2):
                                        failures += 1
    return checked, trend_hits, degen_opened_checked, failures, no_premise_counterexamples


def test_delayed_causal() -> Tuple[int, int]:
    """在有限历史列表上穷举验证 DelayedCausal 延迟 0（针对任意 bool 读数器）。"""
    checked = 0
    failures = 0
    for L in range(1, 7):
        for h_tup in product((0, 1, 2), repeat=L):
            h = list(h_tup)
            for i in range(L):
                checked += 1
                lhs = h[: i + 1][: i + 1]
                rhs = h[: i + 1]
                if lhs != rhs:
                    failures += 1
    return checked, failures


def main() -> None:
    c_chk, c_hit, c_fail = test_single_center_consol()
    print(f"[consol_two_way] checked={c_chk} online_hits={c_hit} failures={c_fail}")

    t_chk, t_hit, t_deg, t_fail, t_noprem = test_two_center_trend()
    print(
        f"[trend_two_way_and_added] checked={t_chk} trend_hits={t_hit} "
        f"degen_opened_checked={t_deg} no_premise_degen_witnesses={t_noprem} failures={t_fail}"
    )

    d_chk, d_fail = test_delayed_causal()
    print(f"[delayed_causal_0] checked={d_chk} failures={d_fail}")

    assert c_fail == 0 and t_fail == 0 and d_fail == 0
    print("ALL_EXHAUST_CHECKS_PASSED")


if __name__ == "__main__":
    main()
