#!/usr/bin/env python3
"""Verify fm32_merged_allAdj_penAt_end_window and fm32_raw_settled_allAdj_penAt_end_window."""
import random
from pen_sim import (
    Bar, MergedBar, Span, PenRule, OLD_RULE, NEW_RULE, SIX_RULE,
    kline_normalize, is_inclusion_free, scan_local_fractals,
    valid_pen_pair, parse_pens,
)

def test_end_windows():
    rng = random.Random(4242)
    rules = [OLD_RULE, NEW_RULE, SIX_RULE, PenRule(4, 0, True), PenRule(3, 3, True)]
    cnt_m = 0
    cnt_r = 0
    for _ in range(3000):
        L = rng.randint(6, 20)
        raw = [Bar(a, a + rng.randint(0, 4)) for a in [rng.randint(0, 15) for _ in range(L)]]
        for d in ("up", "down"):
            ms = kline_normalize(d, raw)
            fs = scan_local_fractals(ms)
            ms_dl = ms[:-1]
            fs_dl = scan_local_fractals(ms_dl)
            for r in rules:
                if all(valid_pen_pair(r, ms, fs[t], fs[t+1]) for t in range(len(fs) - 1)):
                    for tie in ("earlier", "later"):
                        ps = parse_pens(r, ms, tie)
                        for j, q in enumerate(ps):
                            cnt_m += 1
                            c = q[1].center
                            assert c + 1 < len(ms)
                            p1 = parse_pens(r, ms[:c + 1], tie)
                            p2 = parse_pens(r, ms[:c + 2], tie)
                            assert (p1[j] if j < len(p1) else None) is None
                            assert (p2[j] if j < len(p2) else None) == q
                if all(valid_pen_pair(r, ms_dl, fs_dl[t], fs_dl[t+1]) for t in range(len(fs_dl) - 1)):
                    for tie in ("earlier", "later"):
                        ps = parse_pens(r, ms_dl, tie)
                        for j, q in enumerate(ps):
                            cnt_r += 1
                            e = q[1].right.source.last
                            assert e + 1 < len(raw)
                            p1 = parse_pens(r, kline_normalize(d, raw[:e + 1])[:-1], tie)
                            p2 = parse_pens(r, kline_normalize(d, raw[:e + 2])[:-1], tie)
                            assert (p1[j] if j < len(p1) else None) is None
                            assert (p2[j] if j < len(p2) else None) == q
    print(f"END WINDOW PASSED! merged_pens={cnt_m}, raw_settled_pens={cnt_r}")

if __name__ == "__main__":
    test_end_windows()
