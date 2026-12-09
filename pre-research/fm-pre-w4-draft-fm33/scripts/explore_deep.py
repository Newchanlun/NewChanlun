#!/usr/bin/env python3
"""
Deep exploration for FM-33 items 3, 4a, 4b, 5b, 6, 7.
"""
import sys
sys.path.insert(0, "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm33/scripts")
from explore_fm33 import (
    Pen, Bar, pens_from_vertices, std_feature_seq, feature_seq,
    has_feature_gap, advances, overlaps_list, observe_break_main,
    segment_break, valid_seg_chunk, segment_trace_main, segment_trace_nonmain,
    flip, push_feature, recent_feature_turn, strict_down, strict_up
)

print("=== 1. TEST ITEM 3: Can nested case-2 pending chain repeat indefinitely on 0..3? ===")
# Pattern from previous run: [0, 1, 0, 3, 2, 3, 0, 1, 0, 3, 2, 3, 0, ...]
# Let's tile [0, 1, 0, 3, 2, 3] repeatedly!
verts_cycle = [0, 1, 0, 3, 2, 3] * 6 + [0, 1, 0]
pens_cycle = pens_from_vertices(verts_cycle)
print(f"verts_cycle len={len(verts_cycle)}, pens={len(pens_cycle)}")
print(f"segment_trace_main(pens_cycle, 0) = {segment_trace_main(pens_cycle, 0)}")
# Check splits at 3, 6, 9, 12, 15, ...
splits = list(range(3, len(pens_cycle) - 2, 3))
all_ok = True
for idx_pos in range(len(splits)):
    s = 0 if idx_pos == 0 else splits[idx_pos - 1]
    e = splits[idx_pos]
    d = pens_cycle[s].dir
    chunk = pens_cycle[s:e]
    after = pens_cycle[e:]
    v_chunk = valid_seg_chunk(chunk)
    std = std_feature_seq(d, feature_seq(d, chunk))
    l = std[-1]
    f = after[0]
    gap = has_feature_gap(l, f.range)
    ov = overlaps_list(f.range, [after[1].range, after[2].range])
    tip = f.start_val
    adv_l = advances(d, l.hi if d == 'up' else l.lo, tip)
    revoked = any(advances(d, tip, p.stop_val) for p in after[1:])
    brk = segment_break('main', d, chunk, after)
    print(f"  split ({s}->{e}, d={d:4s}, tip={tip}): valid={v_chunk}, gap={gap}, ov={ov}, advL={adv_l}, revoked={revoked}, brk={brk}")
    if not (v_chunk and gap and ov and adv_l and (not revoked) and brk is None):
        all_ok = False
print(f"ALL {len(splits)} splits simultaneously pending case-2 on grid 0..3? {all_ok}")

print("\n=== 2. TEST ITEM 3: What if adjacent tips MUST be strictly contracting (strictly inside previous tips, i.e. no tie)? ===")
# Wait: why did [0, 1, 0, 3, 2, 3] repeat forever?
# Because tip_0 = 3, tip_1 = 0, tip_2 = 3 (= tip_0!), tip_3 = 0 (= tip_1!).
# Notice TWO things:
#   (1) It hits tip_0 = 3 again (tie, NOT strict) AND the second feature sequence has ties (0->1 and 0->3 share lo=0 so inclusion merges them!).
#   (2) What if ALL vertices (or tips) are pairwise distinct (no ties), OR we require strictly contracting case-2 pending chain:
#       each new candidate tip_k is STRICTLY between the previous two tips (or never equals previous tips),
#       OR what if we check the single-candidate case-2 observer when there are NO ties (all vertex prices distinct)?
# Let's test BOTH!
# First: with strictly distinct prices (no repeated vertex price in the whole chain), how long can a pending case-2 chain be on 0..M?
# Wait: if all vertices are pairwise distinct, the WHOLE chain has at most M+1 vertices! That's trivial!
# What if ONLY the candidate tips (or turning points) are distinct, OR what if we check the "feature-sequence / no-gap-fill" condition?
# WAIT A SECOND! Look at verts_cycle again:
#   At split 3 (up, tip=3, l=[0,1], f=[2,3]):
#     Pen 3: 3->2, Pen 4: 2->3, Pen 5: 3->0.
#     WAIT: Pen 5 (3->0) CLOSED THE GAP [1, 2] between l=[0,1] and f=[2,3]!!
#     Let's check: in `observe_break_main`:
#     sameSide stack u starts as [[2,3]].
#     Pen 5 (3->0, range [0,3]): hasInclusion([2,3], [0,3]) is TRUE!
#     mergePair .up [2,3] [0,3] = [max(2,0), max(3,3)] = [2, 3]!!
#     Then Pen 7 (1->0, range [0,1]): no inclusion with [2,3], strictly down! So `turned` becomes TRUE at Pen 7!
#     Meanwhile second stack v (up pens, mergePair .down):
#     Pen 4: [2,3] -> v = [[2,3]]
#     Pen 6: 0->1 ([0,1]) -> no inclusion with [2,3], v = [[2,3], [0,1]]
#     Pen 8: 0->3 ([0,3]) -> hasInclusion([0,1], [0,3]) is TRUE! mergePair .down = [min(0,0), min(1,3)] = [0,1]!
#     So v STAYS [[2,3], [0,1]] FOREVER! It NEVER gets a 3rd element!
#
# WHOA!! What if we DO NOT allow equal endpoints (strict inequality between non-revoking subsequent pens and previous tips,
# i.e. every pen after tip_k stays strictly inside (tip_{k-1}, tip_k) or wait: why did Chanlun M13 card say:
# "离散价格格上第二种情况的未决链长度有界; M13 卡片的反例栏另要稠密序上未决链的反例"?)
#
# THINK! In a dense order Q, you can build an infinite nested case-2 chain where:
#   0 -> 1/4 -> 1/8 -> 1  (tip_0 = 1, last feature = [1/8, 1/4])
#   Now from 1 down, gap requires f1.lo > 1/4!
#   WAIT: Earlier we noticed: if s1 = [600, 800], f2 = [200, 400], t2 = [400, 700], then Stage 0's second feature seq
#   was [800, 900], [30, 50], [40, 70] which FORMED A BOTTOM FRACTAL and CONFIRMED Stage 0!
#   Let's check if ANY strictly contracting (all tips strictly nested: l_0 < l_2 < ... < h_3 < h_1) chain
#   of length >= 3 exists in Q without confirming Stage 0!!

print("\n=== 2b. Check strictly nested case-2 chain in Q (high-precision integer grid 0..10000) ===")
# Try to construct depth 2, 3, 4, 5 where NO tip is ever tied (strictly between prior tips)!
# Wait: for Stage 0 (up, tip0 = H0), Stage 1 (down, tip1 = L1), Stage 2 (up, tip2 = H2 < H0):
# For Stage 0 NOT to confirm by secondFractal:
#   Stage 0's `second` stack (up pens after i_1, merged with .down) MUST NOT form a bottom fractal!
#   Wait: Stage 1 has up pens s1 = [a1, b1] (inside (L1, H0)).
#   Stage 2 has f2 = [L1, c2] (up pen!) and t2 = [d2, H2] (up pen!).
#   For [a1, b1], [L1, c2], [d2, H2] NOT to form a bottom fractal in `second` stack:
#     Either [L1, c2] and [d2, H2] have inclusion (impossible if L1 < d2 and c2 < H2, UNLESS d2 <= L1 which violates strict nesting, OR H2 <= c2 which violates upward segment 3 pens? Wait: in an upward 3-pen segment f2=[L1,c2], s2=[d2,c2], t2=[d2,H2], we need L1 < d2 < c2 < H2 if no ties and forward! Wait: if d2 < L1, then s2 broke L1 which REVOKES tip1 = L1!!
#     WAIT A SECOND!! STOP EVERYTHING AND CHECK THAT ALGEBRA!!
#
# Let's check that algebra right now!!
# Suppose Stage 0 (up) ends at tip0 = H0, and Stage 1 (down, starting at i_1) ends at tip1 = L1 < H0.
# Suppose Stage 1 is a valid 3-pen (or odd-pen) downward segment:
#   Its last feature (before i_2) is an UP pen u1 = [lo1, hi1] (or merged up pens).
#   Because it's a valid downward segment ending at L1 with gap at i_2:
#     advances(.down, lo1, L1) => L1 < lo1.
#   And at i_2, f2 = [L1, c2] is an UP pen with GAP to u1 = [lo1, hi1]:
#     c2 < lo1! (So L1 < c2 < lo1 < hi1, hence u1.strictDown f2 is AUTOMATICALLY TRUE!)
#   Now Stage 2 (up, starting at i_2) has at least 3 pens: f2 = L1 -> c2, s2 = c2 -> d2, t2 = d2 -> H2.
#   To NOT revoke tip1 = L1: s2's stop d2 must satisfy L1 <= d2!
#   If NO TIES (strictly L1 < d2):
#     Wait: for Stage 2 to advance upward (`advances .up L1 H2`? No, t2 is upward so d2 < H2; what about c2 vs H2?):
#     Can H2 <= c2?!
#     YES!! Stage 2's 3-pen segment only requires:
#       L1 < c2, d2 < c2, d2 < H2, overlaps([L1, c2], [d2, c2], [d2, H2]), AND L1 < H2!
#     IT DOES NOT REQUIRE c2 < H2!!
#     If L1 < d2 < H2 <= c2, then f2 = [L1, c2] CONTAINS t2 = [d2, H2]!!
#     Let's check `mergePair .down [L1, c2] [d2, H2]`:
#       min(L1, d2) = L1, min(c2, H2) = H2 => merged = [L1, H2]!!
#     SO `v` (second stack) ONLY HAS TWO ELEMENTS: u1 = [lo1, hi1] and [L1, H2]!!
#     NO BOTTOM FRACTAL!!
#   AND THEN from H2 down (Stage 3):
#     Stage 2's last feature is s2 = [d2, c2]!
#     Wait: at i_3 = tip2 = H2, we need `advances .up s2.hi H2`, i.e., c2 < H2!!
#     BOOM!!
#     LOOK AT THAT LINE IN Segment.lean:189-190:
#       `let leftTip := if d = .up then l.range.hi else l.range.lo`
#       `if !advances d leftTip tip then none`
#     FOR STAGE 2 TO EVEN ENTER `segmentBreak` AT i_3 (tip2 = H2), WE MUST HAVE:
#       `c2 < H2`!! (Because s2 = [d2, c2] is Stage 2's feature, so l.range.hi >= c2, hence H2 > l.range.hi >= c2!!)
#     SO WE ARE FORCED TO HAVE:
#       1) L1 < c2 < lo1 < hi1 (from gap at i_2)
#       2) L1 <= d2 (from not revoking tip1 = L1)
#       3) c2 < H2 (from `advances .up leftTip tip2` at i_3!)
#     NOW LOOK AT THE THREE UP PENS IN STAGE 0'S `second` STACK:
#       u1 = [lo1, hi1],  f2 = [L1, c2],  t2 = [d2, H2]
#     Compare u1 and f2: L1 < c2 < lo1 < hi1 => f2 is STRICTLY DOWN from u1!
#     Compare f2 and t2:
#       - Hi: c2 < H2 (STRICTLY UP!)
#       - Lo: L1 <= d2!
#         * If L1 < d2 (NO TIE): f2.strictUp t2 is TRUE => (u1, f2, t2) IS A BOTTOM FRACTAL!
#           So Stage 0's `counter` becomes TRUE!!
#           Wait: what about Stage 0's `turned`?
#           Stage 0's `sameSide` stack has f1 = [y1, H0], t1 = [L1, ...], s2 = [d2, c2].
#           Since c2 < lo1 <= y1 (wait: f1 = [y1, H0] has y1 > ...; s2 has hi = c2 < lo1 <= hi1 <= H0, and lo = d2 >= L1)!
#           So f1.strictDown s2 (or t1) => `turned` IS ALSO TRUE!
#           SO STAGE 0 CONFIRMS IMMEDIATELY AT t2!!
#         * ONLY IF L1 = d2 (TIE!) does f2 = [L1, c2] and t2 = [L1, H2] have inclusion!

print("Let's verify this algebra with a targeted search for STRICT (no tie) nested case-2 chains!")
import random
for strict_no_tie in [True, False]:
    max_d = 0
    best_ex = None
    rng = random.Random(999)
    for _ in range(30000):
        L = rng.randint(9, 18)
        verts = [rng.randint(0, 100)]
        up = True
        for _i in range(L):
            if up:
                nxt = rng.randint(verts[-1] + 1, 105)
            else:
                nxt = rng.randint(-5, verts[-1] - 1)
            verts.append(nxt)
            up = not up
        if strict_no_tie and len(set(verts)) != len(verts):
            # make strictly distinct by tiny perturbation
            continue
        pens = pens_from_vertices(verts)
        # Check nested depth
        n = len(pens)
        memo = {}
        def dfs(s):
            if s in memo: return memo[s]
            bd, bp = 0, []
            if s >= n: return (0, [])
            d = pens[s].dir
            for e in range(s + 3, n, 2):
                chunk = pens[s:e]
                after = pens[e:]
                if not valid_seg_chunk(chunk) or len(after) < 3: continue
                std = std_feature_seq(d, feature_seq(d, chunk))
                if not std: continue
                l = std[-1]
                f = after[0]
                if f.dir == d or not overlaps_list(f.range, [after[1].range, after[2].range]): continue
                tip = f.start_val
                if not advances(d, l.hi if d == 'up' else l.lo, tip): continue
                if not has_feature_gap(l, f.range): continue
                if any(advances(d, tip, p.stop_val) for p in after[1:]): continue
                if observe_break_main(d, 'secondFractal', tip, f.stop_val, [f.range], [], False, False, after[1:]) is not None: continue
                sd, sp = dfs(e)
                if 1 + sd > bd:
                    bd, bp = 1 + sd, [e] + sp
            memo[s] = (bd, bp)
            return (bd, bp)
        d, p = dfs(0)
        if d > max_d:
            max_d = d
            best_ex = (verts, p)
    print(f"  strict_no_tie={strict_no_tie}: max_depth={max_d}, ex={best_ex}")

print("\n=== 3. TEST ITEM 3 ALTERNATIVE: Pending chain in Chanlun's RECURSIVE case-2 vs observeBreakMain ===")
# Wait: WHY did our earlier run on grid 0..4 find depth=3?!
# Look at line 15 of explore_fm33.log:
#   grid 0..4: max_nested_case2_depth=3, path=[9, 12, 15], verts=[0, 3, 0, 3, 1, 4, 0, 1, 0, 4, 3, 4, 0, 1, 0, 3, 2]
# Let's print the details of that depth=3 example!
v3 = [0, 3, 0, 3, 1, 4, 0, 1, 0, 4, 3, 4, 0, 1, 0, 3, 2]
p3 = pens_from_vertices(v3)
print("Analyzing grid 0..4 depth=3 example:", v3)
for s, e in [(0, 9), (9, 12), (12, 15)]:
    d = p3[s].dir
    chunk = p3[s:e]
    after = p3[e:]
    std = std_feature_seq(d, feature_seq(d, chunk))
    print(f"  ({s}->{e}, d={d}): std_last={std[-1]}, after[0]={after[0].range}, tip={after[0].start_val}, len(after)={len(after)}")
    print(f"    after pens: {[(p.start_val, p.stop_val) for p in after]}")

print("\n=== 4. TEST ITEM 4a: Same-direction start (start=0 vs start=6) on pat=[3,7,3,4,0,5,3] ===")
pat = [3, 7, 3, 4, 0, 5, 3]
verts_4a = [pat[0]] + pat[1:] * 6
pens_4a = pens_from_vertices(verts_4a)
t0 = segment_trace_main(pens_4a, 0)
t6 = segment_trace_main(pens_4a, 6)
print("  pat (period 6):", pat)
print("  start=0:", t0)
print("  start=6:", t6)
print("  start=1:", segment_trace_main(pens_4a, 1))
# Can we find an even simpler period-6 pattern (smaller max price, e.g. 0..4 or 0..5)?
found_small = None
for maxp in [3, 4, 5, 6]:
    rng = random.Random(77)
    for _ in range(5000):
        p = [rng.randint(0, maxp)]
        up = True
        ok = True
        for k in range(5):
            if up:
                if p[-1] >= maxp: ok = False; break
                p.append(rng.randint(p[-1]+1, maxp))
            else:
                if p[-1] <= 0: ok = False; break
                p.append(rng.randint(0, p[-1]-1))
            up = not up
        if not ok or p[-1] <= p[0]: continue
        p.append(p[0])
        vv = [p[0]] + p[1:] * 6
        pp = pens_from_vertices(vv)
        c0 = [s for s in segment_trace_main(pp, 0) if s[2] is not None]
        c6 = [s for s in segment_trace_main(pp, 6) if s[2] is not None]
        if len(c0) >= 4 and len(c6) >= 4 and set(s[1] for s in c0).isdisjoint(set(s[1] for s in c6)):
            found_small = (maxp, p, c0, c6)
            break
    if found_small:
        print(f"  SMALLEST period-6 disjoint same-dir starts: maxp={found_small[0]}, pat={found_small[1]}")
        print(f"    c0={found_small[2]}")
        print(f"    c6={found_small[3]}")
        break

print("\n=== 5. TEST ITEM 4b & 6: Two CONFIRMED segments not connected after standardizeSegment, and confirmed seg with internal strict extreme ===")
# Test 079 top extended: [9, 5, 8, 4, 12, 5, 9, 7, 11, 4, 6, 1] + extend to confirm 3rd seg
v79_ext = [9, 5, 8, 4, 12, 5, 9, 7, 11, 4, 6, 1, 5, 2, 7]
p79 = pens_from_vertices(v79_ext)
tr79 = segment_trace_main(p79, 0)
print("  v79_ext trace:", tr79)
for s0, e0, eb in tr79:
    sl = p79[s0:e0]
    lo = min(x.range.lo for x in sl)
    hi = max(x.range.hi for x in sl)
    d = sl[0].dir
    entry = sl[0].start_val
    ex = sl[-1].stop_val
    std = (lo, hi) if d == 'up' else (hi, lo)
    print(f"    seg [{s0},{e0}) d={d:4s} endedBy={eb} entry={entry} exit={ex} range=[{lo},{hi}] std={std}")

# Also test SegmentStandardizationCase extended: [0, 15, 10, 16, 12, 14, 11, 20, 6] + extend
v_std_ext = [0, 15, 10, 16, 12, 14, 11, 20, 6, 10, 7, 12]
p_se = pens_from_vertices(v_std_ext)
tr_se = segment_trace_main(p_se, 0)
print("  v_std_ext trace:", tr_se)
for s0, e0, eb in tr_se:
    sl = p_se[s0:e0]
    lo = min(x.range.lo for x in sl)
    hi = max(x.range.hi for x in sl)
    d = sl[0].dir
    entry = sl[0].start_val
    ex = sl[-1].stop_val
    std = (lo, hi) if d == 'up' else (hi, lo)
    print(f"    seg [{s0},{e0}) d={d:4s} endedBy={eb} entry={entry} exit={ex} range=[{lo},{hi}] std={std}")
