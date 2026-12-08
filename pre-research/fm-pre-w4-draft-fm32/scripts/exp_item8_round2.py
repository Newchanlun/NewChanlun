#!/usr/bin/env python3
"""Item 8 Round 2: Adversarial test of U1b (no ties + same head + same last + same length + only 1 failed adjacent pair)."""
from pen_sim import (
    Bar, PenRule, OLD_RULE, NEW_RULE, SIX_RULE,
    kline_normalize, is_inclusion_free, scan_local_fractals,
    valid_pen_pair, pen_pivots, all_valid_pen_decomps, mk_raw_points,
)

def test_u1b_construction():
    # Construct:
    # idx:  0   1   2   3   4   5   6   7   8   9  10  11  12  13  14  15  16  17  18  19
    # val:  2,  0,  3,  5,  8, 10,  9,  8,  7,  5, 12, 11,  9,  8,  6,  9, 13, 17, 20, 18
    # Fractals:
    # 1: B0(0)
    # 5: T1(10)
    # 9: B2(5)
    # 10: T3(12)  <-- ONLY adjacent pair (9, 10) fails ValidPenPair!
    # 14: B4(6)
    # 18: T5(20)
    vals = [2, 0, 3, 5, 8, 10, 9, 8, 7, 5, 12, 11, 9, 8, 6, 9, 13, 17, 20, 18]
    raw = mk_raw_points(vals)
    ms = kline_normalize("up", raw)
    print("len(raw)=", len(raw), "len(ms)=", len(ms), "free=", is_inclusion_free(ms))
    fs = scan_local_fractals(ms)
    print("fractals:", [(f.kind, f.center, f.extreme) for f in fs])
    for rname, rule in [
        ("oldPenRule", OLD_RULE),
        ("newPenRule", NEW_RULE),
        ("disj-old", PenRule(4, 0, True)),
        ("disj-new", PenRule(3, 3, True)),
    ]:
        adj_ok = [valid_pen_pair(rule, ms, fs[i], fs[i+1]) for i in range(len(fs) - 1)]
        decomps = all_valid_pen_decomps(rule, ms)
        pp_e = [f.center for f in pen_pivots(rule, ms, "earlier")]
        pp_l = [f.center for f in pen_pivots(rule, ms, "later")]
        print(f"  {rname:12s}: adj_valid={adj_ok}, decomps={[[f.center for f in d] for d in decomps]}, "
              f"penPivots(E)={pp_e}, penPivots(L)={pp_l}")

if __name__ == "__main__":
    test_u1b_construction()
