#!/usr/bin/env python3
"""Verify head ++ pad(p2,p3) ++ [p5,p0,p1] for exact DelayedCausal(f, k) refutation on ALL readouts."""
from pen_sim import (
    PenRule, kline_normalize, is_inclusion_free, pen_pivots, parse_pens, mk_raw_points,
)

def test_exact_delayed_causal_counterexample():
    unit = [2, 1, 2, 3, 4, 3]
    for r in [
        PenRule(4, 0, False),
        PenRule(3, 3, False),
        PenRule(3, 4, False),
        PenRule(4, 0, True),
        PenRule(3, 3, True),
        PenRule(3, 4, True),
        PenRule(8, 9, True),
        PenRule(0, 0, True),
    ]:
        q = max(r.minMergedSpan, r.minRawSpan + 1) // 6 + 1
        head = unit * (4 * (q + 1))  # ends with 3
        for k in [0, 1, 5, 17]:
            k_eff = max(k, len(head))
            # pad alternates 2, 3, 2, 3, ... starting with 2 (since head ends with 3 -> strictDown, inclusion-free!)
            pad = [2 if t % 2 == 0 else 3 for t in range(k_eff + 10)]
            # ensure tail [5, 0, 1] is inclusion-free after last of pad (which is 2 or 3, both < 5!)
            full = head + pad + [5, 0, 1]
            for tie in ("earlier", "later"):
                for d in ("up", "down"):
                    ms_full = kline_normalize(d, mk_raw_points(full))
                    assert len(ms_full) == len(full) and is_inclusion_free(ms_full)
                    assert len(parse_pens(r, ms_full, tie)) == 0, f"full not empty! r={r} tie={tie}"
                    # Check at i = stop center of pen 0 in head
                    ms_head = kline_normalize(d, mk_raw_points(head))
                    p_head = parse_pens(r, ms_head, tie)
                    assert len(p_head) >= 2
                    i = p_head[0][1].center
                    assert i + k_eff + 1 <= len(head) + len(pad)
                    # Now check exact h.take (i + k_eff + 1)!
                    raw_pref = full[:i + k_eff + 1]
                    ms_pref = kline_normalize(d, mk_raw_points(raw_pref))
                    p_pref = parse_pens(r, ms_pref, tie)
                    assert len(p_pref) >= 2, f"pref < 2 pens! r={r} k={k} tie={tie}"
                    # Check dropLast has pen ending at i!
                    dl_pref = p_pref[:-1]
                    assert any(q_[1].center == i for q_ in dl_pref), f"pen ending at i={i} not in dropLast! {[(a.center, b.center) for a,b in p_pref]}"
                    assert any(q_[1].middle.source.last == i for q_ in dl_pref)
                    # Also check pen starting at i_start = p_head[0][0].center!
                    i_start = p_head[0][0].center
                    raw_pref_s = full[:i_start + k_eff + 1]
                    ms_pref_s = kline_normalize(d, mk_raw_points(raw_pref_s))
                    p_pref_s = parse_pens(r, ms_pref_s, tie)
                    assert len(p_pref_s) >= 2
                    assert any(q_[0].center == i_start for q_ in p_pref_s[:-1])
                    assert any(q_[0].middle.source.last == i_start for q_ in p_pref_s[:-1])
                    # Also check j = 0 in dropLast!
                    raw_pref_j = full[:0 + k_eff + 1]
                    ms_pref_j = kline_normalize(d, mk_raw_points(raw_pref_j))
                    p_pref_j = parse_pens(r, ms_pref_j, tie)
                    assert len(p_pref_j) >= 2
        print(f"ALL k, tie, dir PASSED for r={r}!")

if __name__ == "__main__":
    test_exact_delayed_causal_counterexample()
