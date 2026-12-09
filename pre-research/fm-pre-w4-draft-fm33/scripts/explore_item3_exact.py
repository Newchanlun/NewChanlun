#!/usr/bin/env python3
"""
Exact verification of FM-33 Item 3 (both mechanisms), Item 4b/6 (confirmed non-polyline),
and Item 5b / 7 details.
"""
import sys
sys.path.insert(0, "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm33/scripts")
from explore_fm33 import (
    Pen, Bar, pens_from_vertices, std_feature_seq, feature_seq,
    has_feature_gap, advances, overlaps_list, observe_break_main,
    segment_break, valid_seg_chunk, segment_trace_main,
    flip, push_feature, recent_feature_turn, strict_down, strict_up, has_inclusion
)

print("=== PART A: Mechanism 1 - Standardized second-feature stack length while pending in Case 2 ===")
# For a pending case-2 candidate (d='up', tip=M, no pen > tip, secondTurn=False):
# Each element in stack v is an upward pen Bar(lo, hi) with 0 <= lo < hi <= M.
# Wait: what is the max length of a list of Bars v = [b_0, ..., b_{k-1}] with:
#   1) 0 <= b_i.lo < b_i.hi <= M (strictly positive width, as produced by geometric pens)
#   2) inclusion-free: for all i, strict_up(b_i, b_{i+1}) or strict_down(b_i, b_{i+1})
#   3) no bottom fractal: never strict_down(b_i, b_{i+1}) and strict_up(b_{i+1}, b_{i+2})
# Compute exact DP max length for M = 1..8!
def max_no_bottom_chain(M: int, allow_zero_width: bool = False):
    bars = [Bar(lo, hi) for lo in range(M + 1) for hi in range(lo if allow_zero_width else lo + 1, M + 1)]
    # A chain with no bottom fractal is: strictly up for some steps, then strictly down for some steps.
    # Let up_len[b] = longest strictly-up chain ending at b
    # Let down_len[b] = longest unimodal (up then down) chain ending at b
    up_len = {}
    up_prev = {}
    for b in sorted(bars, key=lambda x: (x.lo, x.hi)):
        best = 1
        prev = None
        for a in bars:
            if strict_up(a, b) and up_len[a] + 1 > best:
                best = up_len[a] + 1
                prev = a
        up_len[b] = best
        up_prev[b] = prev
    down_len = dict(up_len)
    down_prev = {b: (up_prev[b], 'up') for b in bars}
    for b in sorted(bars, key=lambda x: (-x.lo, -x.hi)):
        for a in bars:
            if strict_down(a, b) and down_len[a] + 1 > down_len[b]:
                down_len[b] = down_len[a] + 1
                down_prev[b] = (a, 'down')
    best_b = max(bars, key=lambda b: down_len[b])
    return down_len[best_b], best_b

for M in range(1, 9):
    l_strict, _ = max_no_bottom_chain(M, allow_zero_width=False)
    l_zero, _ = max_no_bottom_chain(M, allow_zero_width=True)
    print(f"  Grid 0..{M} ({M+1} prices): max |v| (lo<hi) = {l_strict} (formula 2M-1={2*M-1}), max |v| (lo<=hi) = {l_zero} (formula 2M+1={2*M+1})")

# Verify that this bound is ACTUALLY ACHIEVABLE by real alternating pens entering observeBreakMain .up .secondFractal!
print("\n--- Testing actual achievability in observeBreakMain .up .secondFractal on grid 0..M ---")
for M in [3, 4, 5, 6]:
    # Before: up segment 0 -> 1 -> 0 -> M (so last feature is [0,1], tip=M).
    # Need gap at M: f = M -> y with y > 1.
    # Wait: if f = M -> M-1 (lo=M-1 >= 2 when M>=3), gap with [0,1] holds!
    # Then we want up pens in second stack v:
    #   Can we achieve rising then falling?
    #   Note: after f = M -> M-1, next pen s (up) must have s.stop <= M (not revoke tip=M)!
    #   So s = M-1 -> M (bar [M-1, M], ALREADY at top hi=M!).
    #   Wait: can we start lower and go UP first, THEN DOWN?
    #   YES! f = M -> 2 (gap with [0,1] since 1 < 2!), then:
    #     s1 = 2 -> 3  (bar [2, 3])
    #     t1 = 3 -> 2? No, to make next up pen [3, 4], we need t1 = 3 -> 3 (impossible!).
    #     WAIT A SECOND!!
    #     To go from up pen [a, b] to NEXT up pen [c, d] with strict_up (a < c and b < d) via a DOWN pen b -> c:
    #     We need c < b! So a < c < b < d, which requires b - a >= 2 (width >= 2)!!
    #     WHOA!! Look at that:
    #     For two consecutive UP pens separated by a DOWN pen to be strict_up:
    #       u1 = [a, b], down pen = b -> c (so c < b), u2 = [c, d].
    #       For strict_up(u1, u2): a < c < b < d!
    #     Similarly for strict_down(u1, u2):
    #       u1 = [a, b], down pen = b -> c, u2 = [c, d].
    #       We need c < a and d < b, and since u2 is up, c < d!
    #       Just pick c = a - 1, d = b - 1! As long as a - 1 >= 0 and d = b - 1 > c = a - 1 (i.e. b > a), THAT WORKS WITH WIDTH 1!!
    #     Let's check BOTH:
    #     In grid 0..M:
    #       Pure strict_down chain starting at [M-1, M]:
    #         f = M -> M-1, u1 = M-1 -> M ([M-1, M]), down to M-2, u2 = M-2 -> M-1 ([M-2, M-1]), ..., u_M = 0 -> 1 ([0, 1])!
    #         Length of v = M!!
    #         Wait: let's check `segmentBreak .main` on that chain!
    verts = [0, 1, 0, M] # before (3 pens), feature=[0,1], tip=M
    # Now add: f = M -> M-1, u1 = M-1 -> M, d1 = M -> M-2, u2 = M-2 -> M-1, ..., d_{M-1} = 2 -> 0, u_M = 0 -> 1
    # Wait: after f = M -> M-1, u1 = M-1 -> M, d1 = M -> M-2: overlaps([M-1, M], [[M-1, M], [M-2, M]]) is TRUE!
    verts_after = [M - 1, M]
    for k in range(M - 2, -1, -1):
        verts_after.extend([k, k + 1])
    full_v = verts + verts_after
    pens = pens_from_vertices(full_v)
    # Check segmentBreak and stack v!
    brk = segment_break('main', 'up', pens[:3], pens[3:])
    # Compute stack v directly
    v = []
    for p in pens[4:]:
        if p.dir == 'up':
            v = push_feature('down', p.range, v)
    revoked = any(advances('up', M, p.stop_val) for p in pens[4:])
    print(f"  M={M}: pure-down chain len(v)={len(v)}, brk={brk}, revoked={revoked}, verts={full_v}")

    # Now test unimodal (up then down) with real alternating pens!
    # Start f = M -> 2 (needs M >= 4 so 2 < M-1? Wait: [2, 4] needs 2 -> 4 -> 3 -> 5 ...):
    # Can we beat M? Let's do DP over REAL alternating pens (state = current pen's stop price and current bar in v)!
    # State after an UP pen u = (lo, hi): we are at vertex hi. Next we go DOWN to c < hi, then UP to d > c (d <= M).
    # New bar is (c, d).
    # For no inclusion and no bottom fractal:
    #   phase 0 (rising): need lo < c < hi < d <= M  (requires c in [lo+1 .. hi-1], d in [hi+1 .. M])
    #   phase 1 (falling): need c < lo and c < d < hi (and c >= 0)
    # Also first up pen u0 = (y, d0) where y = f.stop >= 2 (for gap with [0,1]) and y < d0 <= M.
    memo = {}
    def best_real(lo, hi, phase):
        key = (lo, hi, phase)
        if key in memo: return memo[key]
        best = (1, [(lo, hi)])
        if phase == 0:
            # stay rising
            for c in range(lo + 1, hi):
                for d in range(hi + 1, M + 1):
                    l, ch = best_real(c, d, 0)
                    if 1 + l > best[0]:
                        best = (1 + l, [(lo, hi)] + ch)
        # transition to falling (or stay falling)
        for c in range(0, lo):
            for d in range(c + 1, hi):
                l, ch = best_real(c, d, 1)
                if 1 + l > best[0]:
                    best = (1 + l, [(lo, hi)] + ch)
        memo[key] = best
        return best

    best_overall = (0, [])
    for y in range(2, M):
        for d0 in range(y + 1, M + 1):
            l, ch = best_real(y, d0, 0)
            if l > best_overall[0]:
                best_overall = (l, ch)
    print(f"  M={M}: real-pen unimodal (with gap y>=2) max |v| = {best_overall[0]}, chain = {best_overall[1]}")

print("\n=== PART B: Mechanism 2 - Can nested Case-2 pending chain EVER reach depth >= 3 with after.length >= 3? ===")
# Test if we can construct depth 3 even allowing arbitrary rational-like integers (0..1000) and ties!
# Recall: depth 3 means i_1 < i_2 < i_3, with:
#   seg 0 (up): 0..i_1, tip0 = H0, gap with f1
#   seg 1 (down): i_1..i_2, tip1 = L1, gap with f2
#   seg 2 (up): i_2..i_3, tip2 = H2, gap with f3, and after i_3 has >= 3 pens (f3, s3, t3)!
#   AND at i_1, i_2, i_3, ALL THREE have observeBreakMain = None and NO subsequent pen revokes tip0, tip1, tip2!
# Wait: earlier our algebra showed that if seg 2 has 3 pens f2=[L1, c2], s2=[d2, c2], t2=[d2, H2]:
#   - Gap at i_2 => c2 < u1.lo (where u1 is seg 1's last feature, an UP pen in i_1's second stack).
#   - Advances at i_3 => H2 > c2 (since s2 = [d2, c2] is seg 2's feature, so leftTip >= c2).
#   - Not revoking i_1 => d2 >= L1.
#   - If d2 > L1, then (u1, f2, t2) is a bottom fractal in i_1's second stack!
#   - WHAT IF d2 == L1 (TIE)? Then f2=[L1, c2] and t2=[L1, H2] MERGE under `.down` into [L1, c2]!
#     Wait: if seg 2 has [L1, c2], [L1, c2], [L1, H2] (i.e. L1 -> c2 -> L1 -> H2):
#     Then at i_3 (tip2 = H2), f3 = H2 -> y3 (gap with [L1, c2] means y3 > c2!),
#     then s3 = y3 -> z3 (UP pen! [y3, z3] with y3 > c2 and z3 <= H2!).
#     NOW LOOK AT s3 = [y3, z3] in i_1's second stack `v`!!
#     Before s3, `v` has [u1, [L1, c2]]!
#     Now s3 = [y3, z3] arrives!
#     Compare [L1, c2] and [y3, z3]:
#       L1 < c2 < y3 < z3!!
#     SO [L1, c2].strictUp [y3, z3] IS AUTOMATICALLY TRUE!!
#     SO (u1, [L1, c2], s3) FORMS A BOTTOM FRACTAL AT s3!!
#     AND WHAT ABOUT `turned` AT i_1?!
#     At i_1 (up, tip0 = H0), f1 = [y1, H0].
#     Does s2 = [L1, c2] have strictDown from f1 = [y1, H0]?
#     c2 < u1.lo <= H0 (since u1 is an up pen after i_1, its hi <= H0, so lo < H0),
#     and L1 < y1 (since seg 1 advances down from H0 to L1 and f1 is [y1, H0], wait: could y1 <= L1?
#     NO! If y1 <= L1, then f1 already reached <= L1, and since s1 is up from y1, u1.lo >= y1? Wait: if seg 1 has 3 pens
#     H0 -> y1 -> z1 -> L1, then u1 = [y1, z1], and advances(.down, y1, L1) => L1 < y1!).
#     THEREFORE: L1 < y1 AND c2 < y1 < H0 => f1 = [y1, H0] strictly dominates s2 = [L1, c2] => `turned` IS TRUE!!
#     THEREFORE: AT s3 (the 2nd pen of after_3), BOTH `turned` AND `counter` AT i_1 ARE GUARANTEED TRUE!!
#     SO i_1 MUST CONFIRM AT OR BEFORE s3!!
#
# MIND BLOWN!! Let's check if seg 1 could have > 3 pens or seg 2 could have > 3 pens and somehow avoid confirming i_1!
# Let's test with a targeted search allowing longer segments (5 or 7 pens) AND ties!
print("Testing if depth 3 is EVER possible with after_3.length >= 3 (including longer segs and ties)...")
import random
found_d3 = None
rng = random.Random(2026)
for trial in range(40000):
    # Generate a random chain of length 12..18 with values in 0..8
    L = rng.randint(12, 18)
    verts = [rng.randint(0, 8)]
    up = True
    ok = True
    for _ in range(L):
        if up:
            if verts[-1] >= 8: ok = False; break
            verts.append(rng.randint(verts[-1]+1, 8))
        else:
            if verts[-1] <= 0: ok = False; break
            verts.append(rng.randint(0, verts[-1]-1))
        up = not up
    if not ok: continue
    pens = pens_from_vertices(verts)
    n = len(pens)
    # Quick check: find all valid pending case-2 edges (s, e) with e <= n-3
    edges = {}
    for s in range(0, n - 5):
        d = pens[s].dir
        for e in range(s + 3, n - 2, 2):
            chunk = pens[s:e]
            after = pens[e:]
            if not valid_seg_chunk(chunk): continue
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
            edges.setdefault(s, []).append(e)
    # Check depth 3 from 0
    for e1 in edges.get(0, []):
        for e2 in edges.get(e1, []):
            for e3 in edges.get(e2, []):
                found_d3 = (verts, [e1, e2, e3])
                break
            if found_d3: break
        if found_d3: break
    if found_d3: break
print(f"  Random search (40k) for depth 3 with after_3 >= 3: found={found_d3}")

print("\n=== PART C: Item 4b & 6 - Find shortest CONFIRMED non-polyline and internal-extreme witness ===")
# Take v79_top: [9, 5, 8, 4, 12, 5, 9, 7, 11, 4, 6, 1] -> trace is [(0,3,noGap), (3,8,noGap), (8,11,None)]
# Wait: at pen 8..10: 11 -> 4 -> 6 -> 1 (down seg). To confirm it with noGap:
#   next 3 pens from 1: 1 -> 5 (overlaps [4,6]!), 5 -> 2, 2 -> 7 (breaks 5!)
# Why didn't v79_ext = [9, 5, 8, 4, 12, 5, 9, 7, 11, 4, 6, 1, 5, 2, 7] confirm [8, 11)?
# Let's inspect!
v79_ext = [9, 5, 8, 4, 12, 5, 9, 7, 11, 4, 6, 1, 5, 2, 7]
p79 = pens_from_vertices(v79_ext)
print("  v79_ext pens:", [(i, p.dir, p.start_val, p.stop_val) for i, p in enumerate(p79)])
print("  segmentBreak at 11:", segment_break('main', 'down', p79[8:11], p79[11:]))
# Wait: in walkMain, when [3,8) was confirmed at pen 7..8:
#   3->8 is 4->12->5->9->7->11! Its confirmation pen was pen 7 (7->11)? No!
#   Let's check what work list walkMain has after confirming [3,8)!
#   After [3,8), next pen is 8: 11->4, 9: 4->6, 10: 6->1, 11: 1->5, 12: 5->2, 13: 2->7!
#   OH! Look at pen 6 (9->7), pen 7 (7->11), pen 8 (11->4):
#   At [3,8), the confirmation pen of [3,8) was pen 10 (6->1)?! Let's check!
for k in range(8, len(p79)+1):
    print(f"    prefix {k}: {segment_trace_main(p79[:k], 0)}")

# Try extending further so seg 3 is confirmed!
v79_ext2 = [9, 5, 8, 4, 12, 5, 9, 7, 11, 4, 6, 1, 5, 2, 7, 3, 8]
p79_2 = pens_from_vertices(v79_ext2)
tr2 = segment_trace_main(p79_2, 0)
print("  v79_ext2 trace:", tr2)
for s0, e0, eb in tr2:
    sl = p79_2[s0:e0]
    lo = min(x.range.lo for x in sl); hi = max(x.range.hi for x in sl)
    d = sl[0].dir
    std = (lo, hi) if d == 'up' else (hi, lo)
    print(f"    [{s0},{e0}) {d:4s} {str(eb):8s} entry={sl[0].start_val} exit={sl[-1].stop_val} range=[{lo},{hi}] std={std}")

# Also try v_std_ext2 (from SegmentStandardizationCase):
v_se2 = [0, 15, 10, 16, 12, 14, 11, 20, 6, 10, 7, 12, 8, 14]
p_se2 = pens_from_vertices(v_se2)
tr_se2 = segment_trace_main(p_se2, 0)
print("  v_se2 trace:", tr_se2)
for s0, e0, eb in tr_se2:
    sl = p_se2[s0:e0]
    lo = min(x.range.lo for x in sl); hi = max(x.range.hi for x in sl)
    d = sl[0].dir
    std = (lo, hi) if d == 'up' else (hi, lo)
    print(f"    [{s0},{e0}) {d:4s} {str(eb):8s} entry={sl[0].start_val} exit={sl[-1].stop_val} range=[{lo},{hi}] std={std}")
