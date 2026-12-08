#!/usr/bin/env python3
"""Verify exact compact concrete witnesses for Fm32Witnesses.lean."""
from pen_sim import (
    Bar, MergedBar, Span, PenRule, OLD_RULE, NEW_RULE, SIX_RULE,
    kline_normalize, is_inclusion_free, scan_local_fractals,
    valid_pen_pair, pen_pivots, parse_pens, all_valid_pen_decomps,
    mk_point_bars, mk_raw_points,
)

def pen_online_state(r, bars, tie="earlier"):
    ps = pen_pivots(r, bars, tie)
    if not ps:
        return None
    f = ps[-1]
    ahead = "up" if f.kind == "bottom" else "down"
    back = "down" if ahead == "up" else "up"
    after = bars[f.center + 1:]
    def beyond(d, p, b):
        return p < b.range.hi if d == "up" else b.range.lo < p
    def tip(d, b):
        return b.range.hi if d == "up" else b.range.lo
    d = back if any(beyond(back, f.extreme, b) for b in after) else ahead
    if not after:
        return (d, "extending")
    last = after[-1]
    earlier = after[:-1]
    phase = "extending" if all(beyond(d, tip(d, b), last) for b in earlier) else "forming"
    return (d, phase)

# W1: 6-price erasure across all 6 rules x 2 ties x 2 policies
# unit = [2,1,2,3,4,3], repeat 4 times + [2] = 25 bars; append [5,0,1] = 28 bars!
# Also check with one more bar [3] (or [2]) to verify BOTH extending and forming online states before erasure!
unit = [2, 1, 2, 3, 4, 3]
erasure_pref = unit * 4 + [2]  # len 25
erasure_pref_form = unit * 4 + [2, 3, 2]  # len 27 -> check online state!
for name, pref in [("pref25", erasure_pref), ("pref27", erasure_pref_form)]:
    ms_p = kline_normalize("up", mk_raw_points(pref))
    ms_f = kline_normalize("up", mk_raw_points(pref + [5, 0, 1]))
    print(f"W1 {name}: len={len(pref)}, old_state={pen_online_state(OLD_RULE, ms_p)}, "
          f"pens_old={len(parse_pens(OLD_RULE, ms_p))}->{len(parse_pens(OLD_RULE, ms_f))}, "
          f"pens_disj_six={len(parse_pens(PenRule(3,4,True), ms_p))}->{len(parse_pens(PenRule(3,4,True), ms_f))}")

# W2: within-bounds dropLast rewrite
wb_vals = [4, 2, 0, 4, 2, 4, 0, 4, 3, 4, 4, 2, 1, 4, 5, 0, 4, 2]
ms_wb_full = kline_normalize("up", mk_raw_points(wb_vals))
ms_wb_pref = ms_wb_full[:14]
print("W2 within-bounds:",
      "pref_pens=", [(a.center, b.center) for a, b in parse_pens(OLD_RULE, ms_wb_pref)],
      "full_pens=", [(a.center, b.center) for a, b in parse_pens(OLD_RULE, ms_wb_full)],
      "pref_range=", (min(b.range.lo for b in ms_wb_pref), max(b.range.hi for b in ms_wb_pref)),
      "tail_range=", (min(b.range.lo for b in ms_wb_full[14:]), max(b.range.hi for b in ms_wb_full[14:])))

# W3: allAdj valid sequence (works for ALL 6 rules including disjoint(six)!)
# Bottom@1 (0), Top@6 (5), Bottom@11 (0), Top@16 (5):
# [1, 0, 1, 2, 3, 4, 5, 4, 3, 2, 1, 0, 1, 2, 3, 4, 5, 4] (len 18)
alladj_vals = [1, 0, 1, 2, 3, 4, 5, 4, 3, 2, 1, 0, 1, 2, 3, 4, 5, 4]
ms_aa = kline_normalize("up", mk_raw_points(alladj_vals))
fs_aa = scan_local_fractals(ms_aa)
print("W3 allAdj:", "len=", len(ms_aa), "centers=", [f.center for f in fs_aa],
      "all6_chain=", all(all(valid_pen_pair(r, ms_aa, fs_aa[i], fs_aa[i+1]) for i in range(len(fs_aa)-1))
                         for r in [OLD_RULE, NEW_RULE, SIX_RULE, PenRule(4,0,True), PenRule(3,3,True), PenRule(3,4,True)]),
      "pens_13=", len(parse_pens(OLD_RULE, ms_aa[:13])),
      "pens_18=", len(parse_pens(OLD_RULE, ms_aa)))

# W3b: raw allAdj with inclusion on last pen's right wing!
# Take alladj_vals[:13] = [1, 0, 1, 2, 3, 4, 5, 4, 3, 2, 1, 0, 1] (len 13, 2 pens: (1,6) and (6,11)),
# wait: last bar is [1,1] at idx 12 (right wing of bottom@11!).
# Append Bar(1, 2) (contains [1,1], merges UP into [1,1] -> [1,2]!).
# Check: (1,6) is in dropLast and UNCHANGED; (6,11) has stop.right.range.hi changed from 1 to 2!
raw_wing_pref = mk_raw_points(alladj_vals[:13])
raw_wing_full = raw_wing_pref + [Bar(1, 2)]
for d in ("up", "down"):
    mp = kline_normalize(d, raw_wing_pref)
    mf = kline_normalize(d, raw_wing_full)
    fsf = scan_local_fractals(mf)
    assert all(valid_pen_pair(OLD_RULE, mf, fsf[i], fsf[i+1]) for i in range(len(fsf)-1))
    pp = parse_pens(OLD_RULE, mp)
    pf = parse_pens(OLD_RULE, mf)
    assert pp[:-1] == pf[:-1] and pp[1] != pf[1]
print("W3b raw right-wing rewrite verified! len pref=13, full=14, dropLast identical, last pen right changed!")

# W4: fractalEdge right-wing equality & not necessary without disjoint
# [10, 0, 5, 3, 4, 5, 4] -> wait 0->5->3 is a top at 2! Use [10, 0, 2, 3, 4, 5, 4] (old/new) and [10, 0, 2, 3, 4, 5, 6, 5] (six)
# For exact equality a.right.range.hi == b.extreme: a=[10,10], [0,0], [2,5], then [3,5]? No [2,5] & [3,5] have inclusion!
# Use bars: (10,10), (0,2), (1,5), (2,5)? No, strictUp: (0,2) < (1,5) < (2,6)? Then hi=6 > 5!
# To get a.right.hi == b.extreme = 5: go DOWN after a.right=(1,5) or make a.right=(1,5), bar3=(0,3)? Wait a.right=(1,5) -> (0,3) is a top at 2!
# Wait: b.middle must have b.extreme = 5 and a.right.hi = 5, with a.middle -> a.right strictUp and NO bar exceeding 5!
# If a.right.hi = 5, can we step strictDown to (0,4) -> (1,4)? No, (0,3) -> (1,4) -> (2,5) (top at 5, extreme=5!)!
# Let's check! (10,10), (0,2), (1,5), (0,4)? No (0,4) contains? (0,2) < (1,5) > (0,4) < (1,4)? No:
# [(10,10), (0,2), (1,5), (0,3), (1,4), (2,5), (1,4)]:
# 0:(10,10), 1:(0,2) [bottom, mid=(0,2), right=(1,5)], 2:(1,5) [top], 3:(0,3) [bottom], 4:(1,4), 5:(2,5) [top, extreme=5], 6:(1,4)!
bars_eq_rw = [Bar(10,10), Bar(0,2), Bar(1,5), Bar(0,3), Bar(1,4), Bar(2,5), Bar(1,4)]
ms_eq_rw = kline_normalize("up", bars_eq_rw)
fs_eq_rw = scan_local_fractals(ms_eq_rw)
print("W4 tight right-wing:", [(f.kind, f.center, f.extreme, f.right.range.hi) for f in fs_eq_rw],
      "valid(old, 1->5)=", valid_pen_pair(OLD_RULE, ms_eq_rw, fs_eq_rw[0], fs_eq_rw[-1]))

# W5: old > new and six > new compact witnesses on klineNormalize!
# Let's find a very short raw sequence (len <= 16) for old > new and six > new using point bars or simple bars!
import random
rng = random.Random(2026)
best_on = None
best_sn = None
for _ in range(15000):
    L = rng.randint(10, 18)
    raw = mk_raw_points([rng.randint(0, 6) for _ in range(L)])
    ms = kline_normalize("up", raw)
    po = len(parse_pens(OLD_RULE, ms))
    pn = len(parse_pens(NEW_RULE, ms))
    ps = len(parse_pens(SIX_RULE, ms))
    if po > pn and (best_on is None or L < len(best_on[0])):
        best_on = (raw, po, pn)
    if ps > pn and (best_sn is None or L < len(best_sn[0])):
        best_sn = (raw, ps, pn)
print("W5 compact old > new (point bars):", None if not best_on else ([b.lo for b in best_on[0]], best_on[1], best_on[2]))
print("W5 compact six > new (point bars):", None if not best_sn else ([b.lo for b in best_sn[0]], best_sn[1], best_sn[2]))
