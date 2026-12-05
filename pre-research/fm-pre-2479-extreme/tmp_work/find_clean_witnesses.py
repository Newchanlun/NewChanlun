#!/usr/bin/env python3
"""Find clean minimal witnesses for Part A (all 24 classes under 3 rules) and Part B (upper stage shapes)."""

import random
import sys
sys.path.insert(0, "/Volumes/AgentStorage/fm/tmp/fm-pre-2479-extreme/tmp_work")
from find_rule_classes import (
    poly_segs, can_seed, carry9_next, nocap_next, classify_pts, run_blocks_rule, flip
)

def is_strict_unique_for_ends(pts):
    """For non-bothEnds start/end extrema, verify no interior vertex ties with that end."""
    H, L = max(pts), min(pts)
    mid = pts[1:-1]
    hs, he = (pts[0] == H), (pts[-1] == H)
    ls, le = (pts[0] == L), (pts[-1] == L)
    if hs ^ he:
        if H in mid:
            return False
    if ls ^ le:
        if L in mid:
            return False
    return True

def coarsen_pts(pts, blks):
    out = []
    for a, b in blks:
        sub = pts[a:b+1]
        d = 'up' if sub[1] > sub[0] else 'down'
        out.append((d, min(sub), max(sub)))
    return out

def is_alternating(ys):
    return all(ys[i][0] != ys[i+1][0] for i in range(len(ys) - 1))

def is_seam_monotone(ys):
    """Exact DP test for existential SeamMonotone on integer intervals."""
    if not ys:
        return True
    # Track achievable interval [cur_lo, cur_hi] for p_i
    cur_lo, cur_hi = ys[0][1], ys[0][2]
    for d, lo, hi in ys:
        # Need p_i in [cur_lo, cur_hi] ∩ [lo, hi], then p_{i+1} in [lo, hi] with monotone constraint
        a = max(cur_lo, lo)
        b = min(cur_hi, hi)
        if a > b:
            return False
        if d == 'up':
            # p_{i+1} >= p_i, so p_{i+1} can be anywhere in [a, hi]
            cur_lo, cur_hi = a, hi
        else:
            # p_{i+1} <= p_i, so p_{i+1} can be anywhere in [lo, b]
            cur_lo, cur_hi = lo, b
    return True

def is_joined(ys):
    for i in range(len(ys) - 1):
        e1 = ys[i][2] if ys[i][0] == 'up' else ys[i][1]
        s2 = ys[i+1][1] if ys[i+1][0] == 'up' else ys[i+1][2]
        if e1 != s2:
            return False
    return True

# 1. Search strict-unique witnesses for C9 and NC (preferring shared witnesses!)
rng = random.Random(247901)
best_c9 = {}
best_nc = {}
best_both = {}

for trial in range(250000):
    n = rng.randint(4, 10)
    val_max = rng.choice([3, 4, 5, 6, 7, 8])
    pts = [rng.randint(0, val_max)]
    d = rng.choice(['up', 'down'])
    ok = True
    for _ in range(n):
        cands = list(range(pts[-1] + 1, val_max + 1)) if d == 'up' else list(range(0, pts[-1]))
        if not cands:
            ok = False; break
        pts.append(rng.choice(cands))
        d = flip(d)
    if not ok:
        continue
    b_c9 = run_blocks_rule(pts, carry9_next)
    b_nc = run_blocks_rule(pts, nocap_next)
    if b_c9 and len(b_c9) == 1:
        a, b = b_c9[0]
        sub = pts[a:b+1]
        if is_strict_unique_for_ends(sub):
            cls = classify_pts(sub)
            score = (len(pts), max(pts))
            if cls not in best_c9 or score < best_c9[cls][0]:
                best_c9[cls] = (score, list(pts), (a, b))
    if b_nc and len(b_nc) == 1:
        a, b = b_nc[0]
        sub = pts[a:b+1]
        if is_strict_unique_for_ends(sub):
            cls = classify_pts(sub)
            score = (len(pts), max(pts))
            if cls not in best_nc or score < best_nc[cls][0]:
                best_nc[cls] = (score, list(pts), (a, b))
            if b_c9 == b_nc:
                if cls not in best_both or score < best_both[cls][0]:
                    best_both[cls] = (score, list(pts), (a, b))

print(f"Strict-unique 1-block canonical towers: C9={len(best_c9)}/24, NC={len(best_nc)}/24, Shared={len(best_both)}/24")
for cls in sorted(set(best_c9) | set(best_nc)):
    sh = best_both.get(cls)
    c9 = best_c9.get(cls)
    nc = best_nc.get(cls)
    if sh:
        print(f"  BOTH {cls}: pts={sh[1]} blk={sh[2]}")
    else:
        print(f"  C9   {cls}: {c9[1] if c9 else None} blk={c9[2] if c9 else None}")
        print(f"  NC   {cls}: {nc[1] if nc else None} blk={nc[2] if nc else None}")

# 2. Construct and test Part B.1: All-odd canonical tower breaking SeamMonotone!
# Need 3 odd blocks: s0 (up, hi <= 2), s1 (down, odd len 5, reversed: starts <= 2, ends >= 5), s2 (up, lo >= 4)
# Let's search!
print("\n=== Searching Part B.1: All-odd canonical tower breaking SeamMonotone ===")
found_odd_break_sm = None
for _ in range(100000):
    # Block 0: up in [0..2], len 3 or 5
    # Better: build 3 blocks directly by random walk with drift!
    # Or construct explicitly:
    pass

# Explicit construction for C9 & NC all-odd 3 blocks:
# Block 0 (len 5, up, in [0..3], seed=0, core=[1,2], seg4 breaks up to 3, seg5 drops to 0 ->Wait seg5 is in Block 1!)
# Wait: for noCap, seg[cut] MUST be `back` (staying strictly outside core of block 0)!
# Let's check! Block 0 (up): [0, 2, 1, 2, 1, 3] (5 segs: [0,2]↑,[1,2]↓,[1,2]↑,[1,2]↓,[1,3]↑, core=[1,2])
# Next seg5 (down, starts at 3, must stay > 2 so back=[2.5, 3] -> double all coords!)
# Double coords: Block 0: [0, 4, 2, 4, 2, 6], core=[2,4], seg4=[2,6]↑ leaves up!
# Block 1 starts at seg5 (down): 6 -> 5 (leavesUp core [2,4] since 5 > 4!), then 5 -> 12 -> 8 -> 10 -> 12?
# Wait: block 1 is DOWN, starts at 6, goes 6 -> 5 (seg5 ↓), 5 -> 12 (seg6 ↑), 12 -> 8 (seg7 ↓) -> seg5=[5,6], seg6=[5,12], seg7=[8,12] -> fails to seed [5,6,7]!
# Then seed = 6: seg6=[5,12]↑, seg7=[8,12]↓, seg8=[8,10]↑ -> core=[8,10]!
# seg9=[7,10]↓ (overlaps [8,10], leaves down to 7 < 8!) -> wait that's 5 segs (seg5..seg9)!
# Wait: we need s0.hi < s2.lo! Here s0.hi = 6, so we just need s2.lo >= 7!
# Let's shift core of Block 1 UP so that leaving DOWN still stays >= 7!
# Block 0: [0, 4, 2, 4, 2, 6] (s0 = up [0, 6], len 5)
# Block 1 (5 segs: seg5..seg9):
#   seg5: 6 -> 5 (down, leavesUp [2,4] since 5 > 4!)
#   seg6: 5 -> 14 (up)
#   seg7: 14 -> 10 (down) -> [5,6],[5,14],[10,14] doesn't seed!
#   seg8: 10 -> 12 (up) -> seed at seg6: [5,14],[10,14],[10,12] -> core = [10, 12]!
#   seg9: 12 -> 8 (down, overlaps [10,12] and leaves down to 8 < 10!)
# Block 2 starts at seg10 (up, must leaveDown [10,12] so hi < 10, AND lo > 6 = s0.hi!):
#   seg10: 8 -> 9 (up, leavesDown [10,12] since 9 < 10!)
#   Wait: if Block 2 is [8, 9, 7, 9, 7, 10]? No, stay <= 9 except last? Stay in [7, 10]!
#   seg10: 8 -> 9, seg11: 9 -> 7, seg12: 7 -> 8 (core=[8,8]!), seg13: 8 -> 7, seg14: 7 -> 10 (leaves up > 8!), seg15: 10 -> 9 (leavesUp [8,8]!)
#   All of Block 2 is in [7, 10], so s2.lo = 7 > 6 = s0.hi!!
pts_sm = [0, 4, 2, 4, 2, 6,  5, 14, 10, 12, 8,  9, 7, 8, 7, 10,  9]
for name, fn in [("carryNine default", carry9_next), ("noCap", nocap_next)]:
    blks = run_blocks_rule(pts_sm, fn)
    ys = coarsen_pts(pts_sm, blks) if blks else []
    print(f"  {name}: blks={blks}, lens={[b-a for a,b in blks]}, ys={ys}, alt={is_alternating(ys)}, sm={is_seam_monotone(ys)}, joined={is_joined(ys)}")

# Check if we can make Block 0 length 3 for carryNine (3, 5, 3)!
pts_sm_c9 = [0, 4, 2, 6,  5, 14, 10, 12, 8,  9, 7, 10,  9]
blks_c9 = run_blocks_rule(pts_sm_c9, carry9_next)
ys_c9 = coarsen_pts(pts_sm_c9, blks_c9) if blks_c9 else []
print(f"  carryNine short: pts={pts_sm_c9}, blks={blks_c9}, lens={[b-a for a,b in blks_c9]}, ys={ys_c9}, alt={is_alternating(ys_c9)}, sm={is_seam_monotone(ys_c9)}, joined={is_joined(ys_c9)}")

# 3. Search shortest canonical towers with even block breaking Alternating, SeamMonotone, Joined!
print("\n=== Searching Part B.2: Shortest even-block canonical witnesses ===")
best_b2_c9 = None
best_b2_nc = None
best_b2_sm_c9 = None
best_b2_sm_nc = None
for trial in range(250000):
    n = rng.randint(7, 14)
    val_max = rng.choice([4, 5, 6, 8])
    pts = [rng.randint(0, val_max)]
    d = rng.choice(['up', 'down'])
    ok = True
    for _ in range(n):
        cands = list(range(pts[-1] + 1, val_max + 1)) if d == 'up' else list(range(0, pts[-1]))
        if not cands:
            ok = False; break
        pts.append(rng.choice(cands))
        d = flip(d)
    if not ok:
        continue
    for label, fn, slot_alt, slot_sm in [("C9", carry9_next, 0, 1), ("NC", nocap_next, 2, 3)]:
        blks = run_blocks_rule(pts, fn)
        if not blks or len(blks) < 2 or len(blks) > 3:
            continue
        ys = coarsen_pts(pts, blks)
        # ensure top level can't seed (if len==2 always canonical; if len==3 check not can_seed)
        if len(ys) == 3 and can_seed(ys, 0):
            continue
        alt = is_alternating(ys)
        sm = is_seam_monotone(ys)
        jn = is_joined(ys)
        score = (len(pts), max(pts))
        if (not alt) and (not jn):
            if label == "C9" and (best_b2_c9 is None or score < best_b2_c9[0]):
                best_b2_c9 = (score, list(pts), blks, ys, alt, sm, jn)
            if label == "NC" and (best_b2_nc is None or score < best_b2_nc[0]):
                best_b2_nc = (score, list(pts), blks, ys, alt, sm, jn)
        if (not alt) and (not sm) and (not jn):
            if label == "C9" and (best_b2_sm_c9 is None or score < best_b2_sm_c9[0]):
                best_b2_sm_c9 = (score, list(pts), blks, ys, alt, sm, jn)
            if label == "NC" and (best_b2_sm_nc is None or score < best_b2_sm_nc[0]):
                best_b2_sm_nc = (score, list(pts), blks, ys, alt, sm, jn)

for name, item in [("C9 ¬Alt∧¬Joined", best_b2_c9), ("NC ¬Alt∧¬Joined", best_b2_nc),
                   ("C9 ¬Alt∧¬SM∧¬Joined", best_b2_sm_c9), ("NC ¬Alt∧¬SM∧¬Joined", best_b2_sm_nc)]:
    print(f"  {name}: {item}")
