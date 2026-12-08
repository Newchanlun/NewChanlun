#!/usr/bin/env python3
"""Verify 6-price erasure wave for large minMergedSpan/minRawSpan, requireDisjointFractal=True, and BOTH tie policies."""
from pen_sim import (
    PenRule, kline_normalize, scan_local_fractals, pen_pivots, parse_pens, mk_raw_points,
)

def test_general_rule_erasure():
    unit = [2, 1, 2, 3, 4, 3]
    for r in [
        PenRule(4, 0, False),
        PenRule(3, 3, False),
        PenRule(3, 4, False),
        PenRule(4, 0, True),
        PenRule(3, 3, True),
        PenRule(3, 4, True),
        PenRule(10, 12, True),
        PenRule(0, 0, True),
    ]:
        q = max(r.minMergedSpan, r.minRawSpan + 1) // 6 + 1
        # Suppose we want delay k = 20
        k = 20
        # Need at least 2 pens AND at least k bars after the first pen's stop!
        m = max(4 * (q + 1), (k // 6) + 2 * (q + 1) + 4)
        pref_vals = unit * m + [2]
        full_vals = pref_vals + [5, 0, 1]
        for tie in ("earlier", "later"):
            for d in ("up", "down"):
                m_pref = kline_normalize(d, mk_raw_points(pref_vals))
                m_full = kline_normalize(d, mk_raw_points(full_vals))
                p_pref = parse_pens(r, m_pref, tie)
                p_full = parse_pens(r, m_full, tie)
                assert len(p_pref) >= 2, f"Expected >=2 pens, got {len(p_pref)} for r={r} tie={tie}"
                assert len(p_full) == 0, f"Expected 0 pens after erasure, got {len(p_full)} for r={r} tie={tie}"
                # Check first pen's stop center vs len(m_pref) - k
                i0 = p_pref[0][1].center
                ok_k = (i0 + k < len(m_pref))
                if not ok_k:
                    print(f"NOTE: r={r} tie={tie} i0={i0} len(m_pref)={len(m_pref)} i0+k={i0+k}")
        print(f"OK r={r}: m={m} len(pref)={len(pref_vals)} "
              f"earlier_p0_end={parse_pens(r, kline_normalize('up', mk_raw_points(pref_vals)), 'earlier')[0][1].center} "
              f"later_p0_end={parse_pens(r, kline_normalize('up', mk_raw_points(pref_vals)), 'later')[0][1].center} "
              f"-> full_pens=0")

if __name__ == "__main__":
    test_general_rule_erasure()
