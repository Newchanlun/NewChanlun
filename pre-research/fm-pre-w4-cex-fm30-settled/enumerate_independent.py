#!/usr/bin/env python3
"""Independent bounded exhaustive counterexample search for FM-30 settled statements.

Directly follows Chan/Defs/Base/Kline.lean (klineNormalize, mergePair, hasInclusion)
and Chan/Defs/Path/History.lean (DelayedCausal).
"""

from __future__ import annotations

import json
import sys
import time
from dataclasses import dataclass
from typing import List, Optional, Tuple

Bar = Tuple[int, int]  # (lo, hi), lo <= hi


@dataclass(frozen=True)
class MergedBar:
    lo: int
    hi: int
    first: int
    last: int
    low_at: int
    high_at: int


def has_inclusion(a_lo: int, a_hi: int, b_lo: int, b_hi: int) -> bool:
    return (a_lo <= b_lo and b_hi <= a_hi) or (b_lo <= a_lo and a_hi <= b_hi)


def merge_pair(direction: str, a: MergedBar, b: MergedBar) -> MergedBar:
    first = min(a.first, b.first)
    last = max(a.last, b.last)
    if direction == "up":
        lo = max(a.lo, b.lo)
        hi = max(a.hi, b.hi)
        low_at = b.low_at if a.lo < b.lo else a.low_at
        high_at = b.high_at if a.hi < b.hi else a.high_at
        return MergedBar(lo, hi, first, last, low_at, high_at)
    else:
        lo = min(a.lo, b.lo)
        hi = min(a.hi, b.hi)
        low_at = b.low_at if b.lo < a.lo else a.low_at
        high_at = b.high_at if b.hi < a.hi else a.high_at
        return MergedBar(lo, hi, first, last, low_at, high_at)


def kline_step(
    done: Tuple[MergedBar, ...],
    cur: Optional[MergedBar],
    direction: str,
    idx: int,
    bar: Bar,
) -> Tuple[Tuple[MergedBar, ...], MergedBar, str]:
    b_lo, b_hi = bar
    nxt = MergedBar(b_lo, b_hi, idx, idx, idx, idx)
    if cur is None:
        return done, nxt, direction
    if has_inclusion(cur.lo, cur.hi, b_lo, b_hi):
        return done, merge_pair(direction, cur, nxt), direction
    else:
        new_dir = "up" if cur.hi < b_hi else "down"
        return done + (cur,), nxt, new_dir


def kline_normalize(policy: str, h: List[Bar]) -> List[MergedBar]:
    if not h:
        return []
    done: Tuple[MergedBar, ...] = ()
    cur: Optional[MergedBar] = None
    direction = policy
    for idx, bar in enumerate(h):
        done, cur, direction = kline_step(done, cur, direction, idx, bar)
    assert cur is not None
    return list(done) + [cur]


def settled_range_at_end(settled: Tuple[MergedBar, ...], i: int) -> Optional[Tuple[int, int]]:
    for a in settled:
        if a.last == i:
            return (a.lo, a.hi)
    return None


def all_bars(n: int) -> List[Bar]:
    return [(lo, hi) for lo in range(n) for hi in range(lo, n)]


def run_exhaustive(n: int, max_len: int, policy: str) -> dict:
    bars = all_bars(n)
    stats = {
        "fin": n,
        "num_bars": len(bars),
        "max_len": max_len,
        "policy": policy,
        "histories_total": 0,
        "span_uniqueness_violations": 0,
        "span_disjoint_strict_inc_violations": 0,
        "s1_comparisons": 0,
        "s1_both_some_eq": 0,
        "s1_both_some_eq_strict_prefix": 0,
        "s1_both_none": 0,
        "s1_both_none_strict_prefix": 0,
        "s1_prefix_some_full_none": 0,
        "s1_prefix_none_full_some": 0,
        "s1_both_some_neq": 0,
        "s1_counterexamples": [],
        "s2_comparisons": 0,
        "s2_disagreements": 0,
        "s2_first_witness": None,
        "s3_split_pairs": 0,
        "s3_settled_checks": 0,
        "s3_counterexamples": [],
        "s4_settled_checks": 0,
        "s4_branch1_fail": 0,
        "s4_branch2_fail": 0,
        "s4_branch3_fail": 0,
        "s4_counterexamples": [],
    }

    # Prefix history stack: settled_by_len[k] = dropLast of klineNormalize(h[:k])
    settled_by_len: List[Tuple[MergedBar, ...]] = [()]
    path: List[Bar] = []

    def check_current(done: Tuple[MergedBar, ...], cur: Optional[MergedBar]) -> None:
        h_len = len(path)
        stats["histories_total"] += 1

        # Full output list
        full_out = done + ((cur,) if cur is not None else ())
        # Check span disjointness and strict increase of source.last
        for k in range(len(full_out) - 1):
            a, b = full_out[k], full_out[k + 1]
            if not (a.first <= a.last and a.last + 1 == b.first and b.first <= b.last):
                stats["span_disjoint_strict_inc_violations"] += 1
        if full_out:
            if not (full_out[-1].first <= full_out[-1].last):
                stats["span_disjoint_strict_inc_violations"] += 1
        # Check uniqueness of source.last == i in done
        seen_last = set()
        for a in done:
            if a.last in seen_last:
                stats["span_uniqueness_violations"] += 1
            seen_last.add(a.last)

        # Build fast lookup map for done: last -> (lo, hi)
        full_map = {a.last: (a.lo, a.hi) for a in done}

        # Statement 1: DelayedCausal f 1 -> for all i with i + 1 < h_len
        for i in range(max(0, h_len - 1)):
            stats["s1_comparisons"] += 1
            pref_settled = settled_by_len[i + 2]
            lhs = settled_range_at_end(pref_settled, i)
            rhs = full_map.get(i, None)
            strict = (i + 2) < h_len
            if lhs is None and rhs is None:
                stats["s1_both_none"] += 1
                if strict:
                    stats["s1_both_none_strict_prefix"] += 1
            elif lhs is not None and rhs is not None:
                if lhs == rhs:
                    stats["s1_both_some_eq"] += 1
                    if strict:
                        stats["s1_both_some_eq_strict_prefix"] += 1
                else:
                    stats["s1_both_some_neq"] += 1
                    if len(stats["s1_counterexamples"]) < 5:
                        stats["s1_counterexamples"].append((list(path), i, lhs, rhs))
            elif lhs is not None and rhs is None:
                stats["s1_prefix_some_full_none"] += 1
                if len(stats["s1_counterexamples"]) < 5:
                    stats["s1_counterexamples"].append((list(path), i, lhs, rhs))
            else:
                stats["s1_prefix_none_full_some"] += 1
                if len(stats["s1_counterexamples"]) < 5:
                    stats["s1_counterexamples"].append((list(path), i, lhs, rhs))

        # Statement 2: DelayedCausal f 0 -> for all i with i < h_len
        for i in range(h_len):
            stats["s2_comparisons"] += 1
            pref_settled = settled_by_len[i + 1]
            lhs = settled_range_at_end(pref_settled, i)
            rhs = full_map.get(i, None)
            if lhs != rhs:
                stats["s2_disagreements"] += 1
                if stats["s2_first_witness"] is None:
                    stats["s2_first_witness"] = {
                        "h": list(path),
                        "i": i,
                        "lhs": lhs,
                        "rhs": rhs,
                    }

        # Statement 3: all splits h = xs ++ ys, where len(xs) = split_len in 0..h_len
        for split_len in range(h_len + 1):
            stats["s3_split_pairs"] += 1
            xs_settled = settled_by_len[split_len]
            for j, a in enumerate(xs_settled):
                stats["s3_settled_checks"] += 1
                if j >= len(done) or done[j] != a:
                    if len(stats["s3_counterexamples"]) < 5:
                        stats["s3_counterexamples"].append(
                            (list(path[:split_len]), list(path[split_len:]), j, a, done[j] if j < len(done) else None)
                        )

        # Statement 4: for each j, a in enumerate(done)
        for j, a in enumerate(done):
            stats["s4_settled_checks"] += 1
            b1 = (a.last + 1) < h_len
            if not b1:
                stats["s4_branch1_fail"] += 1
            pref1 = settled_by_len[min(a.last + 1, h_len)]
            v1 = pref1[j] if j < len(pref1) else None
            b2 = v1 is None
            if not b2:
                stats["s4_branch2_fail"] += 1
            pref2 = settled_by_len[min(a.last + 2, h_len)]
            v2 = pref2[j] if j < len(pref2) else None
            b3 = v2 == a
            if not b3:
                stats["s4_branch3_fail"] += 1
            if not (b1 and b2 and b3):
                if len(stats["s4_counterexamples"]) < 5:
                    stats["s4_counterexamples"].append((list(path), j, a, b1, v1, v2))

    def dfs(done: Tuple[MergedBar, ...], cur: Optional[MergedBar], direction: str) -> None:
        check_current(done, cur)
        if len(path) == max_len:
            return
        idx = len(path)
        for bar in bars:
            new_done, new_cur, new_dir = kline_step(done, cur, direction, idx, bar)
            path.append(bar)
            settled_by_len.append(new_done)
            dfs(new_done, new_cur, new_dir)
            settled_by_len.pop()
            path.pop()

    dfs((), None, policy)
    return stats


def run_targeted_constructions() -> dict:
    """Test specifically constructed edge cases for both policies."""
    cases = [
        ("empty", []),
        ("singleton", [(1, 2)]),
        ("first_pair_inclusion_then_up", [(0, 3), (1, 2), (2, 4), (3, 5)]),
        ("first_pair_inclusion_then_down", [(0, 3), (1, 2), (0, 1), (0, 0)]),
        ("first_pair_outer_inclusion", [(1, 2), (0, 3), (2, 4), (1, 3)]),
        ("long_inclusion_chain_then_break_up", [(0, 3), (1, 2), (1, 3), (0, 2), (1, 1), (2, 4), (3, 5)]),
        ("long_inclusion_chain_then_break_down", [(0, 3), (1, 2), (1, 3), (0, 2), (1, 1), (0, 0), (1, 2)]),
        ("equal_bars_chain", [(1, 2), (1, 2), (1, 2), (1, 2), (1, 2)]),
        ("equal_bars_then_step_up_then_equal", [(1, 1), (1, 1), (1, 1), (2, 2), (2, 2), (0, 0)]),
        (
            "new_item_settled_then_absorbed_with_prior_up_dir",
            [(0, 1), (1, 3), (2, 4), (2, 3), (3, 3), (1, 2), (0, 1)],
        ),
        (
            "new_item_settled_then_absorbed_with_prior_down_dir",
            [(2, 4), (1, 3), (0, 2), (1, 2), (0, 1), (2, 3), (3, 4)],
        ),
        (
            "alternating_dir_with_subsequent_absorptions",
            [(0, 1), (1, 3), (2, 3), (1, 2), (0, 2), (1, 2), (2, 4), (2, 3), (0, 1)],
        ),
        (
            "outer_bar_swallows_high_then_extends",
            [(0, 1), (1, 3), (0, 4), (2, 3), (3, 5), (4, 5)],
        ),
    ]

    results = []
    for name, h in cases:
        for policy in ("up", "down"):
            full_out = kline_normalize(policy, h)
            full_settled = tuple(full_out[:-1])
            s1_ok = True
            s1_both_some_strict = 0
            for i in range(max(0, len(h) - 1)):
                pref = tuple(kline_normalize(policy, h[: i + 2])[:-1])
                lhs = settled_range_at_end(pref, i)
                rhs = settled_range_at_end(full_settled, i)
                if lhs != rhs:
                    s1_ok = False
                if lhs is not None and rhs is not None and lhs == rhs and (i + 2 < len(h)):
                    s1_both_some_strict += 1

            s3_ok = True
            for k in range(len(h) + 1):
                xs_settled = tuple(kline_normalize(policy, h[:k])[:-1])
                for j, a in enumerate(xs_settled):
                    if j >= len(full_settled) or full_settled[j] != a:
                        s3_ok = False

            s4_ok = True
            for j, a in enumerate(full_settled):
                p1 = tuple(kline_normalize(policy, h[: a.last + 1])[:-1])
                p2 = tuple(kline_normalize(policy, h[: a.last + 2])[:-1])
                v1 = p1[j] if j < len(p1) else None
                v2 = p2[j] if j < len(p2) else None
                if not ((a.last + 1 < len(h)) and (v1 is None) and (v2 == a)):
                    s4_ok = False

            results.append(
                {
                    "case": name,
                    "policy": policy,
                    "len": len(h),
                    "out_len": len(full_out),
                    "settled_len": len(full_settled),
                    "s1_ok": s1_ok,
                    "s1_both_some_strict": s1_both_some_strict,
                    "s3_ok": s3_ok,
                    "s4_ok": s4_ok,
                }
            )
    return {"cases": results}


def main() -> None:
    t0 = time.time()
    configs = [
        (0, 7),
        (1, 7),
        (2, 7),
        (3, 7),
        (4, 6),
    ]
    all_stats = []
    for fin_n, max_len in configs:
        for policy in ("up", "down"):
            ts = time.time()
            st = run_exhaustive(fin_n, max_len, policy)
            st["elapsed_sec"] = round(time.time() - ts, 3)
            all_stats.append(st)
            print(
                f"Fin {fin_n} len<= {max_len} policy={policy}: "
                f"hist={st['histories_total']} "
                f"s1_cmp={st['s1_comparisons']} (both_some={st['s1_both_some_eq']}, strict_some={st['s1_both_some_eq_strict_prefix']}, "
                f"pSome_fNone={st['s1_prefix_some_full_none']}, pNone_fSome={st['s1_prefix_none_full_some']}, neq={st['s1_both_some_neq']}) "
                f"s2_dis={st['s2_disagreements']} "
                f"s3_chk={st['s3_settled_checks']} cex={len(st['s3_counterexamples'])} "
                f"s4_chk={st['s4_settled_checks']} fail=({st['s4_branch1_fail']},{st['s4_branch2_fail']},{st['s4_branch3_fail']}) "
                f"uniq_viol=({st['span_uniqueness_violations']},{st['span_disjoint_strict_inc_violations']}) "
                f"[{st['elapsed_sec']}s]",
                flush=True,
            )

    targeted = run_targeted_constructions()
    target_failures = [
        r for r in targeted["cases"] if not (r["s1_ok"] and r["s3_ok"] and r["s4_ok"])
    ]
    print(
        f"Targeted constructions: {len(targeted['cases'])} runs, failures={len(target_failures)}",
        flush=True,
    )

    out = {
        "total_elapsed_sec": round(time.time() - t0, 3),
        "exhaustive": all_stats,
        "targeted": targeted,
    }
    out_path = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm30-settled/enumerate_independent.json"
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2, ensure_ascii=False)
    print(f"Wrote {out_path} in {out['total_elapsed_sec']}s")


if __name__ == "__main__":
    main()
