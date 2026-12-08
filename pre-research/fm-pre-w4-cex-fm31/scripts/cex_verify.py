#!/usr/bin/env python3
"""Independent exhaustive counterexample & property verifier for FM-31 (#2650)."""

from __future__ import annotations
from dataclasses import dataclass
from itertools import product
import json
import sys
import time


@dataclass(frozen=True)
class Bar:
    lo: int
    hi: int


@dataclass(frozen=True)
class Span:
    first: int
    last: int


@dataclass(frozen=True)
class MergedBar:
    range: Bar
    source: Span
    lowAt: int
    highAt: int


@dataclass(frozen=True)
class LocalFractal:
    first: int
    left: MergedBar
    middle: MergedBar
    right: MergedBar
    kind: str  # "top" | "bottom"

    @property
    def center(self) -> int:
        return self.first + 1

    @property
    def range(self) -> Bar:
        lo = min(self.middle.range.lo, self.left.range.lo, self.right.range.lo)
        hi = max(self.middle.range.hi, self.left.range.hi, self.right.range.hi)
        return Bar(lo, hi)

    @property
    def extreme(self) -> int:
        return self.middle.range.hi if self.kind == "top" else self.middle.range.lo

    @property
    def extremeAt(self) -> int:
        return self.middle.highAt if self.kind == "top" else self.middle.lowAt

    @property
    def edge(self) -> int:
        return self.range.lo if self.kind == "top" else self.range.hi


def all_bars(n: int) -> list[Bar]:
    return [Bar(lo, hi) for lo in range(n) for hi in range(lo, n)]


def contains(a: Bar, b: Bar) -> bool:
    return a.lo <= b.lo and b.hi <= a.hi


def has_inclusion(a: Bar, b: Bar) -> bool:
    return contains(a, b) or contains(b, a)


def strict_up(a: Bar, b: Bar) -> bool:
    return a.lo < b.lo and a.hi < b.hi


def strict_down(a: Bar, b: Bar) -> bool:
    return strict_up(b, a)


def classify_triple(a: Bar, b: Bar, c: Bar) -> str | None:
    if strict_up(a, b):
        if strict_up(b, c):
            return "rising"
        elif strict_down(b, c):
            return "top"
        else:
            return None
    elif strict_down(a, b):
        if strict_down(b, c):
            return "falling"
        elif strict_up(b, c):
            return "bottom"
        else:
            return None
    else:
        return None


def triple_shape(a: Bar, b: Bar, c: Bar, kind: str) -> bool:
    if kind == "rising":
        return strict_up(a, b) and strict_up(b, c)
    if kind == "falling":
        return strict_down(a, b) and strict_down(b, c)
    if kind == "top":
        return strict_up(a, b) and strict_down(b, c)
    if kind == "bottom":
        return strict_down(a, b) and strict_up(b, c)
    raise ValueError(kind)


def merge_pair(direction: str, a: MergedBar, b: MergedBar) -> MergedBar:
    src = Span(min(a.source.first, b.source.first), max(a.source.last, b.source.last))
    if direction == "up":
        r = Bar(max(a.range.lo, b.range.lo), max(a.range.hi, b.range.hi))
        low_at = b.lowAt if a.range.lo < b.range.lo else a.lowAt
        high_at = b.highAt if a.range.hi < b.range.hi else a.highAt
        return MergedBar(r, src, low_at, high_at)
    else:
        r = Bar(min(a.range.lo, b.range.lo), min(a.range.hi, b.range.hi))
        low_at = b.lowAt if b.range.lo < a.range.lo else a.lowAt
        high_at = b.highAt if b.range.hi < a.range.hi else a.highAt
        return MergedBar(r, src, low_at, high_at)


def singleton(b: Bar, idx: int) -> MergedBar:
    return MergedBar(b, Span(idx, idx), idx, idx)


def kline_normalize(policy: str, xs: tuple[Bar, ...] | list[Bar]) -> list[MergedBar]:
    if not xs:
        return []
    done: list[MergedBar] = []
    cur = singleton(xs[0], 0)
    direction = policy
    for idx in range(1, len(xs)):
        b = xs[idx]
        nxt = singleton(b, idx)
        if has_inclusion(cur.range, b):
            cur = merge_pair(direction, cur, nxt)
        else:
            direction = "up" if cur.range.hi < b.hi else "down"
            done.append(cur)
            cur = nxt
    done.append(cur)
    return done


def scan_local_fractals(xs: list[MergedBar] | tuple[MergedBar, ...]) -> list[LocalFractal]:
    res: list[LocalFractal] = []
    n = len(xs)
    for i in range(n - 2):
        a, b, c = xs[i], xs[i + 1], xs[i + 2]
        k = classify_triple(a.range, b.range, c.range)
        if k == "top" or k == "bottom":
            res.append(LocalFractal(i, a, b, c, k))
    return res


def find_center(fs: list[LocalFractal], i: int) -> LocalFractal | None:
    for f in fs:
        if f.center == i:
            return f
    return None


def find_center_end(fs: list[LocalFractal], i: int) -> LocalFractal | None:
    for f in fs:
        if f.middle.source.last == i:
            return f
    return None


def find_right_end(fs: list[LocalFractal], i: int) -> LocalFractal | None:
    for f in fs:
        if f.right.source.last == i:
            return f
    return None


def find_extreme_at(fs: list[LocalFractal], i: int) -> LocalFractal | None:
    for f in fs:
        if f.extremeAt == i:
            return f
    return None


def check_item1() -> dict:
    out = {}
    kinds = ("rising", "falling", "top", "bottom")
    for n in (1, 2, 3, 4, 5):
        bars = all_bars(n)
        total = 0
        adj_count = 0
        pair_count = 0
        adj_by_kind = {k: 0 for k in kinds}
        pair_by_kind = {k: 0 for k in kinds}
        iff_mismatches = 0
        overlap_shapes = 0
        adj_missing = 0
        pair_missing = 0
        adj_not_pair_examples = 0
        for a, b, c in product(bars, repeat=3):
            total += 1
            matched = [k for k in kinds if triple_shape(a, b, c, k)]
            if len(matched) > 1:
                overlap_shapes += 1
            ct = classify_triple(a, b, c)
            for k in kinds:
                if (ct == k) != triple_shape(a, b, c, k):
                    iff_mismatches += 1
            adj = (not has_inclusion(a, b)) and (not has_inclusion(b, c))
            pair = adj and (not has_inclusion(a, c))
            if adj:
                adj_count += 1
                if len(matched) != 1:
                    adj_missing += 1
                else:
                    adj_by_kind[matched[0]] += 1
                if not pair:
                    adj_not_pair_examples += 1
            if pair:
                pair_count += 1
                if len(matched) != 1:
                    pair_missing += 1
                else:
                    pair_by_kind[matched[0]] += 1
        out[f"Fin {n}"] = {
            "bars": len(bars),
            "triples": total,
            "iff_mismatches": iff_mismatches,
            "overlap_shapes": overlap_shapes,
            "adj_free": adj_count,
            "adj_missing": adj_missing,
            "adj_by_kind": adj_by_kind,
            "pair_free": pair_count,
            "pair_missing": pair_missing,
            "pair_by_kind": pair_by_kind,
            "adj_not_pair": adj_not_pair_examples,
        }
    return out


def check_item2() -> dict:
    out = {}
    garbage_meta = [
        (0, Span(0, 0), 0, 0),
        (19, Span(88, 91), 7, 999),
        (0, Span(50, 50), 99, 0),
    ]
    for n in (1, 2, 3, 4):
        bars = all_bars(n)
        tested = 0
        in_range_fail = 0
        endpoint_eq_fail = 0
        for a, b, c in product(bars, repeat=3):
            ct = classify_triple(a, b, c)
            if ct in ("top", "bottom"):
                for first, sp, lo_at, hi_at in garbage_meta:
                    m_l = MergedBar(a, Span(100, 105), 3, 4)
                    m_m = MergedBar(b, sp, lo_at, hi_at)
                    m_r = MergedBar(c, Span(0, 1), 77, 88)
                    f = LocalFractal(first, m_l, m_m, m_r, ct)
                    tested += 1
                    r = f.range
                    e = f.extreme
                    if not (r.lo <= e <= r.hi):
                        in_range_fail += 1
                    if ct == "top" and e != r.hi:
                        endpoint_eq_fail += 1
                    if ct == "bottom" and e != r.lo:
                        endpoint_eq_fail += 1
        out[f"Fin {n}"] = {
            "legal_fractals_tested": tested,
            "in_range_fail": in_range_fail,
            "endpoint_eq_fail": endpoint_eq_fail,
        }
    return out


def check_merged_histories(n: int, max_len: int, garbage_mode: bool) -> dict:
    bars = all_bars(n)
    # Build MergedBar alphabet; in garbage_mode, give each bar weird non-monotone spans/indices
    if not garbage_mode:
        mbars = [singleton(b, 0) for b in bars]
    else:
        mbars = [
            MergedBar(b, Span(50 + idx, 50 + idx + (idx % 3)), 99 - idx, 200 + idx)
            for idx, b in enumerate(bars)
        ]

    total_histories = 0
    # C1, C2, C3 + Full center object
    c_stats = {
        name: {k: {"checks": 0, "violations": 0} for k in (0, 1)}
        for name in ("C1_hasCenter", "C2_kind", "C3_extreme", "extra_centerFull")
    }
    # C4 outputAt, C5 count: classify violations into real rewrite vs artifact
    c4_stats = {k: {"checks": 0, "violations": 0, "none_to_some": 0, "some_to_none": 0, "some_to_diff": 0} for k in range(max_len)}
    c5_stats = {k: {"checks": 0, "violations": 0, "inc": 0, "dec": 0} for k in range(max_len)}

    prefix_immut_fail = 0
    prefix_pairs_checked = 0

    for length in range(max_len + 1):
        for seq in product(mbars, repeat=length):
            total_histories += 1
            fs_full = scan_local_fractals(seq)

            # Precompute prefix scans once per sequence
            pref_scans = [scan_local_fractals(seq[:L]) for L in range(length + 1)]

            # Check prefix monotonicity for all cutpoints
            for L in range(length + 1):
                prefix_pairs_checked += 1
                pf = pref_scans[L]
                if fs_full[:len(pf)] != pf:
                    prefix_immut_fail += 1

            # C1, C2, C3, centerFull for k=0, 1
            for k in (0, 1):
                for i in range(length - k):
                    pf = pref_scans[i + k + 1]
                    cf_p = find_center(pf, i)
                    cf_f = find_center(fs_full, i)
                    c_stats["C1_hasCenter"][k]["checks"] += 1
                    if (cf_p is not None) != (cf_f is not None):
                        c_stats["C1_hasCenter"][k]["violations"] += 1
                    c_stats["C2_kind"][k]["checks"] += 1
                    if (None if cf_p is None else cf_p.kind) != (None if cf_f is None else cf_f.kind):
                        c_stats["C2_kind"][k]["violations"] += 1
                    c_stats["C3_extreme"][k]["checks"] += 1
                    if (None if cf_p is None else cf_p.extreme) != (None if cf_f is None else cf_f.extreme):
                        c_stats["C3_extreme"][k]["violations"] += 1
                    c_stats["extra_centerFull"][k]["checks"] += 1
                    if cf_p != cf_f:
                        c_stats["extra_centerFull"][k]["violations"] += 1

            # C4, C5 for k=0..max_len-1
            for k in range(max_len):
                for j in range(length - k):
                    pf = pref_scans[j + k + 1]
                    o_p = pf[j] if j < len(pf) else None
                    o_f = fs_full[j] if j < len(fs_full) else None
                    c4_stats[k]["checks"] += 1
                    if o_p != o_f:
                        c4_stats[k]["violations"] += 1
                        if o_p is None and o_f is not None:
                            c4_stats[k]["none_to_some"] += 1
                        elif o_p is not None and o_f is None:
                            c4_stats[k]["some_to_none"] += 1
                        else:
                            c4_stats[k]["some_to_diff"] += 1

                    cnt_p = len(pf)
                    cnt_f = len(fs_full)
                    c5_stats[k]["checks"] += 1
                    if cnt_p != cnt_f:
                        c5_stats[k]["violations"] += 1
                        if cnt_f > cnt_p:
                            c5_stats[k]["inc"] += 1
                        else:
                            c5_stats[k]["dec"] += 1

    return {
        "n": n,
        "max_len": max_len,
        "garbage_mode": garbage_mode,
        "total_histories": total_histories,
        "prefix_pairs_checked": prefix_pairs_checked,
        "prefix_immut_fail": prefix_immut_fail,
        "C1_C2_C3_full": c_stats,
        "C4_outputAt": c4_stats,
        "C5_count": c5_stats,
    }


def check_raw_histories(n: int, max_len: int, policy: str) -> dict:
    bars = all_bars(n)
    total_histories = 0

    c6 = {k: {"checks": 0, "violations": 0, "false_to_true_unformed": 0, "false_to_true_formed": 0, "true_to_false": 0} for k in range(max_len)}
    c7 = {k: {"checks": 0, "violations": 0, "none_to_some": 0, "some_to_none": 0, "some_to_diff": 0} for k in range(max_len)}
    c8 = {k: {"checks": 0, "violations": 0, "none_to_some": 0, "some_to_none": 0, "some_to_diff": 0} for k in range(max_len)}
    c9 = {k: {"checks": 0, "violations": 0, "none_to_some": 0, "some_to_none": 0, "some_to_diff_meta_only": 0, "some_to_diff_right_range": 0, "some_to_diff_frange": 0, "some_to_diff_core": 0} for k in range(max_len)}
    c10 = {k: {"checks": 0, "violations": 0, "inc": 0, "dec": 0} for k in range(max_len)}

    # Item 4 candidate settled readings
    cand_names = (
        "S1_centerEnd_hasCenter",
        "S2_centerEnd_kind",
        "S3_centerEnd_extreme",
        "S4_centerEnd_extremeAt",
        "S5_centerEnd_full",
        "S6_dropLast_centerEnd_hasCenter",
        "S7_dropLast_rightEnd_full",
        "S8_dropLast_rightEnd_kind",
        "S9_dropLast_rightEnd_extreme",
        "S10_extremeAt_hasCenter",
    )
    cands = {name: {k: {"checks": 0, "violations": 0} for k in range(min(4, max_len))} for name in cand_names}
    settled_prefix_immut_fail = 0
    settled_prefix_checked = 0
    core_immut_fail = 0

    for length in range(max_len + 1):
        for seq in product(bars, repeat=length):
            total_histories += 1
            norm_prefs = [kline_normalize(policy, seq[:L]) for L in range(length + 1)]
            fs_prefs = [scan_local_fractals(norm_prefs[L]) for L in range(length + 1)]
            fs_drop_prefs = [scan_local_fractals(norm_prefs[L][:-1]) for L in range(length + 1)]

            L_full = norm_prefs[length]
            fs_full = fs_prefs[length]
            fs_drop_full = fs_drop_prefs[length]

            # Check prefix immutability of settled fractals (scanLocalFractals (dropLast))
            # and core-fields immutability of all fractals (first, left, middle, kind)
            for L in range(length + 1):
                settled_prefix_checked += 1
                pd = fs_drop_prefs[L]
                if fs_drop_full[:len(pd)] != pd:
                    settled_prefix_immut_fail += 1
                pf = fs_prefs[L]
                if len(pf) > len(fs_full):
                    core_immut_fail += 1
                else:
                    for idx, f_old in enumerate(pf):
                        f_new = fs_full[idx]
                        if (f_old.first, f_old.left, f_old.middle, f_old.kind) != (
                            f_new.first, f_new.left, f_new.middle, f_new.kind
                        ):
                            core_immut_fail += 1

            for k in range(max_len):
                for i in range(length - k):
                    L_p = norm_prefs[i + k + 1]
                    pf = fs_prefs[i + k + 1]

                    # C6, C7, C8
                    cf_p = find_center(pf, i)
                    cf_f = find_center(fs_full, i)

                    c6[k]["checks"] += 1
                    hc_p = cf_p is not None
                    hc_f = cf_f is not None
                    if hc_p != hc_f:
                        c6[k]["violations"] += 1
                        if hc_p and not hc_f:
                            c6[k]["true_to_false"] += 1
                        else:
                            if i + 1 < len(L_p):
                                c6[k]["false_to_true_formed"] += 1
                            else:
                                c6[k]["false_to_true_unformed"] += 1

                    c7[k]["checks"] += 1
                    k_p = None if cf_p is None else cf_p.kind
                    k_f = None if cf_f is None else cf_f.kind
                    if k_p != k_f:
                        c7[k]["violations"] += 1
                        if k_p is None and k_f is not None:
                            c7[k]["none_to_some"] += 1
                        elif k_p is not None and k_f is None:
                            c7[k]["some_to_none"] += 1
                        else:
                            c7[k]["some_to_diff"] += 1

                    c8[k]["checks"] += 1
                    e_p = None if cf_p is None else cf_p.extreme
                    e_f = None if cf_f is None else cf_f.extreme
                    if e_p != e_f:
                        c8[k]["violations"] += 1
                        if e_p is None and e_f is not None:
                            c8[k]["none_to_some"] += 1
                        elif e_p is not None and e_f is None:
                            c8[k]["some_to_none"] += 1
                        else:
                            c8[k]["some_to_diff"] += 1

                    # C9
                    c9[k]["checks"] += 1
                    o_p = pf[i] if i < len(pf) else None
                    o_f = fs_full[i] if i < len(fs_full) else None
                    if o_p != o_f:
                        c9[k]["violations"] += 1
                        if o_p is None and o_f is not None:
                            c9[k]["none_to_some"] += 1
                        elif o_p is not None and o_f is None:
                            c9[k]["some_to_none"] += 1
                        else:
                            assert o_p is not None and o_f is not None
                            if (o_p.first, o_p.left, o_p.middle, o_p.kind) != (
                                o_f.first, o_f.left, o_f.middle, o_f.kind
                            ):
                                c9[k]["some_to_diff_core"] += 1
                            elif o_p.range != o_f.range:
                                c9[k]["some_to_diff_frange"] += 1
                            elif o_p.right.range != o_f.right.range:
                                c9[k]["some_to_diff_right_range"] += 1
                            else:
                                c9[k]["some_to_diff_meta_only"] += 1

                    # C10
                    c10[k]["checks"] += 1
                    if len(pf) != len(fs_full):
                        c10[k]["violations"] += 1
                        if len(fs_full) > len(pf):
                            c10[k]["inc"] += 1
                        else:
                            c10[k]["dec"] += 1

                    # Item 4 candidates (for k < 4)
                    if k < 4:
                        pd = fs_drop_prefs[i + k + 1]
                        ce_p = find_center_end(pf, i)
                        ce_f = find_center_end(fs_full, i)
                        dce_p = find_center_end(pd, i)
                        dce_f = find_center_end(fs_drop_full, i)
                        dre_p = find_right_end(pd, i)
                        dre_f = find_right_end(fs_drop_full, i)
                        ea_p = find_extreme_at(pf, i)
                        ea_f = find_extreme_at(fs_full, i)

                        pairs = (
                            ("S1_centerEnd_hasCenter", ce_p is not None, ce_f is not None),
                            ("S2_centerEnd_kind", None if ce_p is None else ce_p.kind, None if ce_f is None else ce_f.kind),
                            ("S3_centerEnd_extreme", None if ce_p is None else ce_p.extreme, None if ce_f is None else ce_f.extreme),
                            ("S4_centerEnd_extremeAt", None if ce_p is None else ce_p.extremeAt, None if ce_f is None else ce_f.extremeAt),
                            ("S5_centerEnd_full", ce_p, ce_f),
                            ("S6_dropLast_centerEnd_hasCenter", dce_p is not None, dce_f is not None),
                            ("S7_dropLast_rightEnd_full", dre_p, dre_f),
                            ("S8_dropLast_rightEnd_kind", None if dre_p is None else dre_p.kind, None if dre_f is None else dre_f.kind),
                            ("S9_dropLast_rightEnd_extreme", None if dre_p is None else dre_p.extreme, None if dre_f is None else dre_f.extreme),
                            ("S10_extremeAt_hasCenter", ea_p is not None, ea_f is not None),
                        )
                        for name, vp, vf in pairs:
                            cands[name][k]["checks"] += 1
                            if vp != vf:
                                cands[name][k]["violations"] += 1

    return {
        "n": n,
        "max_len": max_len,
        "policy": policy,
        "total_histories": total_histories,
        "settled_prefix_checked": settled_prefix_checked,
        "settled_prefix_immut_fail": settled_prefix_immut_fail,
        "core_immut_fail": core_immut_fail,
        "C6_rawHasCenter": c6,
        "C7_rawKind": c7,
        "C8_rawExtreme": c8,
        "C9_rawOutput": c9,
        "C10_rawCount": c10,
        "candidates": cands,
    }


def check_parametric_families() -> dict:
    """Verify parametric witness families for k = 0..32."""
    b0 = Bar(0, 0)
    b1 = Bar(1, 1)
    b2 = Bar(2, 2)
    b01 = Bar(0, 1)
    m0 = singleton(b0, 0)
    m1 = singleton(b1, 1)

    results = {}
    # C9 genuine rewrite family for k >= 2 (on Fin 2: right.source rewritten; on Fin 3: f.range & fractalEdge rewritten!)
    c9_fin2_ok = True
    c9_fin3_ok = True
    for pol in ("up", "down"):
        for k in range(2, 33):
            # Fin 2: [b0, b1] ++ [b0]*k  (len = k+2, j=0, j+k < len, prefix len = k+1 >= 3)
            h2 = [b0, b1] + [b0] * k
            f_p = scan_local_fractals(kline_normalize(pol, h2[: k + 1]))[0]
            f_f = scan_local_fractals(kline_normalize(pol, h2))[0]
            if not (f_p != f_f and f_p.right.source.last == k and f_f.right.source.last == k + 1):
                c9_fin2_ok = False
            # Fin 3: [b1, b2] + [b1]*(k-1) + [b01]  (len = k+2, prefix len = k+1 >= 3)
            h3 = [b1, b2] + [b1] * (k - 1) + [b01]
            g_p = scan_local_fractals(kline_normalize(pol, h3[: k + 1]))[0]
            g_f = scan_local_fractals(kline_normalize(pol, h3))[0]
            if not (g_p.range == Bar(1, 2) and g_f.range == Bar(0, 2) and g_p.edge == 1 and g_f.edge == 0):
                c9_fin3_ok = False

    # S5 (centerEnd_full) genuine rewrite for ALL k >= 1 (and k = 0 is none -> some)
    s5_fin2_ok = True
    s5_fin3_ok = True
    for pol in ("up", "down"):
        for k in range(1, 33):
            # i = 1 (middle.source.last = 1), prefix len = 1 + k + 1 = k + 2 >= 3
            h2 = [b0, b1] + [b0] * (k + 1)
            f_p = find_center_end(scan_local_fractals(kline_normalize(pol, h2[: k + 2])), 1)
            f_f = find_center_end(scan_local_fractals(kline_normalize(pol, h2)), 1)
            if not (f_p is not None and f_f is not None and f_p != f_f and f_p.right.source.last == k + 1 and f_f.right.source.last == k + 2):
                s5_fin2_ok = False
            h3 = [b1, b2] + [b1] * k + [b01]
            g_p = find_center_end(scan_local_fractals(kline_normalize(pol, h3[: k + 2])), 1)
            g_f = find_center_end(scan_local_fractals(kline_normalize(pol, h3)), 1)
            if not (g_p is not None and g_f is not None and g_p.range == Bar(1, 2) and g_f.range == Bar(0, 2)):
                s5_fin3_ok = False

    results["c9_genuine_rewrite_fin2_k2_32"] = c9_fin2_ok
    results["c9_genuine_frange_rewrite_fin3_k2_32"] = c9_fin3_ok
    results["s5_centerEnd_full_genuine_rewrite_fin2_k1_32"] = s5_fin2_ok
    results["s5_centerEnd_full_genuine_frange_rewrite_fin3_k1_32"] = s5_fin3_ok
    return results


def main() -> None:
    t0 = time.time()
    report = {}
    print("[1/6] Item 1: classifyTriple & tripleShape on Fin 1..5", flush=True)
    report["item1"] = check_item1()
    print("[2/6] Item 2: LocalFractal extreme in range on Fin 1..4 (with garbage metadata)", flush=True)
    report["item2"] = check_item2()
    print("[3/6] Item 5 & 3 (merged): Fin 1 len<=6, Fin 2 len<=7 (clean & garbage), Fin 3 len<=6 (garbage)", flush=True)
    report["merged_fin1_len6"] = check_merged_histories(1, 6, False)
    report["merged_fin2_len7_clean"] = check_merged_histories(2, 7, False)
    report["merged_fin2_len7_garbage"] = check_merged_histories(2, 7, True)
    report["merged_fin3_len6_garbage"] = check_merged_histories(3, 6, True)
    print("[4/6] Item 3 & 4 & 7 (raw Fin 1 len<=6, Fin 2 len<=7, both policies)", flush=True)
    report["raw_fin1_len6_up"] = check_raw_histories(1, 6, "up")
    report["raw_fin1_len6_down"] = check_raw_histories(1, 6, "down")
    report["raw_fin2_len7_up"] = check_raw_histories(2, 7, "up")
    report["raw_fin2_len7_down"] = check_raw_histories(2, 7, "down")
    print("[5/6] Item 3 & 4 & 7 (raw Fin 3 len<=6, both policies)", flush=True)
    report["raw_fin3_len6_up"] = check_raw_histories(3, 6, "up")
    report["raw_fin3_len6_down"] = check_raw_histories(3, 6, "down")
    print("[6/6] Parametric witness families (k=0..32)", flush=True)
    report["parametric"] = check_parametric_families()
    report["elapsed_sec"] = round(time.time() - t0, 2)

    out_path = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/logs/cex_verify.json"
    with open(out_path, "w", encoding="utf-8") as fp:
        json.dump(report, fp, indent=2, ensure_ascii=False)
    print(f"DONE in {report['elapsed_sec']}s -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
