#!/usr/bin/env python3
"""Explore reachability of all 24 block fine classes under carryNineRule default,
noCapRule, and sameLevelRule 0 on canonical towers (strictly non-degenerate Zigzag base)."""

import random

def poly_segs(pts):
    segs = []
    for i in range(len(pts) - 1):
        a, b = pts[i], pts[i + 1]
        assert a != b
        d = 'up' if b > a else 'down'
        if segs:
            assert segs[-1][0] != d
        segs.append((d, min(a, b), max(a, b)))
    return segs

def overlaps(a, b):
    return max(a[0], b[0]) <= min(a[1], b[1])

def seed_bounds(a, b, c):
    return (max(a[1], b[1], c[1]), min(a[2], b[2], c[2]))

def can_seed(segs, i):
    if i + 3 > len(segs):
        return False
    lo, hi = seed_bounds(segs[i], segs[i + 1], segs[i + 2])
    return lo <= hi

def window(segs, i, j):
    if j > len(segs) or j < i + 3:
        return None
    lo, hi = seed_bounds(segs[i], segs[i + 1], segs[i + 2])
    if lo > hi:
        return None
    for k in range(i + 3, j):
        if not overlaps((lo, hi), (segs[k][1], segs[k][2])):
            return None
    return (i, j, (lo, hi))

def ext_run(segs, start):
    if start + 3 > len(segs):
        return 0
    lo, hi = seed_bounds(segs[start], segs[start + 1], segs[start + 2])
    if lo > hi:
        return 0
    k = start + 3
    while k < len(segs) and overlaps((lo, hi), (segs[k][1], segs[k][2])):
        k += 1
    return k - start

def first_seed_from(segs, start):
    for n in range(start, len(segs) - 2):
        if can_seed(segs, n):
            return n
    return None

def z_zone(segs, z):
    start, stop, core = z
    d0 = segs[start][0]
    lo, hi = core
    for k in range(start, stop):
        if segs[k][0] == d0:
            lo = min(lo, segs[k][1])
            hi = max(hi, segs[k][2])
    return (core, (lo, hi))

def expands_with(segs, z1, z2):
    c1, h1 = z_zone(segs, z1)
    c2, h2 = z_zone(segs, z2)
    # expansionUp: c1.hi < c2.lo and h2.lo <= h1.hi
    # expansionDown: c2.hi < c1.lo and h1.lo <= h2.hi
    return (c1[1] < c2[0] and h2[0] <= h1[1]) or (c2[1] < c1[0] and h1[0] <= h2[1])

def leaves_up(core, seg):
    return core[1] < seg[1]

def leaves_down(core, seg):
    return seg[2] < core[0]

def third_shape_at(segs, z, d, k):
    start, stop, core = z
    if k + 1 >= len(segs):
        return False
    leave, back = segs[k], segs[k + 1]
    if d == 'up':
        pos_ok = (k + 1 == stop) or (k == stop and leaves_up(core, leave))
        ev_ok = (core[1] < leave[2]) and (back[0] == 'down') and leaves_up(core, back)
        return pos_ok and ev_ok
    else:
        pos_ok = (k + 1 == stop) or (k == stop and leaves_down(core, leave))
        ev_ok = (leave[1] < core[0]) and (back[0] == 'up') and leaves_down(core, back)
        return pos_ok and ev_ok

def first_shape_index(segs, z, d):
    _, stop, _ = z
    for k in [stop - 1, stop]:
        if third_shape_at(segs, z, d, k):
            return k
    return None

def third_at(segs, z, d, k):
    start, _, _ = z
    return (start + 3 <= k) and (first_shape_index(segs, z, d) == k)

def departure_index(segs, z, d):
    _, stop, _ = z
    for k in [stop - 1, stop]:
        if third_at(segs, z, d, k):
            return k
    return None

def has_expansion_after(segs, z, k):
    n = first_seed_from(segs, k + 1)
    if n is None:
        return False
    er = ext_run(segs, n)
    for extra in range(max(0, er - 2)):
        z2 = window(segs, n, n + 3 + extra)
        if z2 is not None and expands_with(segs, z, z2):
            return True
    return False

def flip(d):
    return 'down' if d == 'up' else 'up'

def first_break_or_expand(segs, seed, req_third=False):
    er = ext_run(segs, seed)
    z = window(segs, seed, seed + er)
    if z is None:
        return None
    start, stop, core = z
    if stop >= len(segs):
        return None
    if overlaps(core, (segs[stop][1], segs[stop][2])):
        return None
    for k in range(stop - 1, len(segs) - 1):
        leave, back = segs[k], segs[k + 1]
        side = flip(back[0])
        if side == 'up':
            crosses = core[1] < leave[2]
            gap = leaves_up(core, leave)
        else:
            crosses = leave[1] < core[0]
            gap = leaves_down(core, leave)
        third = third_at(segs, z, side, k)
        cut_end = k if gap else k + 1
        if third:
            return (cut_end, has_expansion_after(segs, z, k))
        elif (not req_third) and k <= stop and start + 3 <= k and crosses and has_expansion_after(segs, z, k):
            return (cut_end, True)
    return None

def first_online_break_or_expand(segs, seed, req_third=False):
    for t in range(len(segs) + 1):
        res = first_break_or_expand(segs[:t], seed, req_third)
        if res is not None:
            return res
    return None

def nocap_next(segs, i):
    seed = first_seed_from(segs, i)
    if seed is None:
        return None
    res = first_online_break_or_expand(segs, seed, False)
    return None if res is None else res[0]

def nine_at(segs, i):
    if window(segs, i, i + 9) is None:
        return False
    def hull(a, b):
        return (min(s[1] for s in segs[a:b]), max(s[2] for s in segs[a:b]))
    h1, h2, h3 = hull(i, i + 3), hull(i + 3, i + 6), hull(i + 6, i + 9)
    return max(h1[0], h2[0], h3[0]) <= min(h1[1], h2[1], h3[1])

def early_timing_pullback(segs, seed, j):
    sub = segs[:j]
    for extra in range(7):
        z = window(sub, seed, seed + 3 + extra)
        if z is None:
            continue
        k = departure_index(sub, z, 'up')
        if k is None:
            k = departure_index(sub, z, 'down')
        if k is None:
            continue
        n = first_seed_from(sub, k + 1)
        if n is None:
            continue
        nxt = window(sub, n, j)
        if nxt is not None and (j - n) <= 9 and expands_with(sub, z, nxt):
            return True
    return False

def block_ext_within(bound, blk):
    for s in range(len(blk)):
        if ext_run(blk, s) > bound:
            return False
    return True

def carry9_class(segs, i, j):
    seed = first_seed_from(segs, i)
    if seed is None or j > len(segs) or j < seed + 3:
        return None
    cap = seed + 9
    if cap <= j and window(segs, seed, cap) is not None:
        if j != cap:
            return None
        elif nine_at(segs, seed):
            return 1
        else:
            return 0
    elif early_timing_pullback(segs, seed, j) and block_ext_within(9, segs[i:j]):
        return 1
    elif cap <= j:
        return None
    else:
        z = window(segs, seed, j)
        if z is not None and j < len(segs) and not overlaps(z[2], (segs[j][1], segs[j][2])):
            return 0
        return None

def carry9_next(segs, i):
    cands = []
    for j in range(i + 1, len(segs) + 1):
        c = carry9_class(segs, i, j)
        if c is not None:
            cands.append((j, c))
    if not cands:
        return None
    # carryScore: first c==1 gets 2, later c==1 gets 1, c==0 gets 0
    seen1 = False
    scored = []
    for j, c in cands:
        if c == 1:
            sc = 1 if seen1 else 2
            seen1 = True
        else:
            sc = 0
        scored.append((j, sc))
    mx = max(sc for _, sc in scored)
    best = [j for j, sc in scored if sc == mx]
    if len(best) != 1:
        return ('ambig', best)
    return best[0]

def classify_pts(pts):
    # pts has len n+1
    n = len(pts) - 1
    parity = 'odd' if n % 2 == 1 else 'even'
    d0 = 'up' if pts[1] > pts[0] else 'down'
    H, L = max(pts), min(pts)
    def loc(val):
        s, e = (pts[0] == val), (pts[-1] == val)
        if s and e: return 'bothEnds'
        if s: return 'start'
        if e: return 'end'
        return 'interior'
    hi_loc, lo_loc = loc(H), loc(L)
    if pts[0] == pts[-1]:
        net_rel = 'flat'
    elif (d0 == 'up' and pts[0] < pts[-1]) or (d0 == 'down' and pts[0] > pts[-1]):
        net_rel = 'aligned'
    else:
        net_rel = 'reversed'
    return (parity, d0, hi_loc, lo_loc, net_rel)

def run_blocks_rule(pts, next_fn):
    segs = poly_segs(pts)
    marks = [0]
    while True:
        nxt = next_fn(segs, marks[-1])
        if nxt is None:
            break
        if isinstance(nxt, tuple): # ambiguous
            return None
        marks.append(nxt)
    if len(marks) < 2:
        return []
    # For single-level canonical tower (depth 1 has < 3 blocks, or check blocks <= 2 so top can't form a block)
    return [(marks[k], marks[k+1]) for k in range(len(marks) - 1)]

# Random search for all 24 classes under carry9 and nocap (with 1-block or 2-block canonical towers!)
rng = random.Random(2479)
found_c9 = {}
found_nc = {}

# Also systematically test small lengths + random
for trial in range(120000):
    n = rng.randint(4, 14)
    val_max = rng.choice([3, 4, 5, 6, 8])
    pts = [rng.randint(0, val_max)]
    d = rng.choice(['up', 'down'])
    ok = True
    for _ in range(n):
        if d == 'up':
            cands = [v for v in range(pts[-1] + 1, val_max + 1)]
        else:
            cands = [v for v in range(0, pts[-1])]
        if not cands:
            ok = False
            break
        pts.append(rng.choice(cands))
        d = flip(d)
    if not ok:
        continue
    # Check carry9
    blks = run_blocks_rule(pts, carry9_next)
    if blks and len(blks) <= 2: # <= 2 upper segs guarantees top level cannot seed -> canonical!
        for a, b in blks:
            cls = classify_pts(pts[a:b+1])
            if cls not in found_c9 or len(pts) < len(found_c9[cls][0]):
                found_c9[cls] = (list(pts), (a, b), blks)
    # Check nocap
    blks = run_blocks_rule(pts, nocap_next)
    if blks and len(blks) <= 2:
        for a, b in blks:
            cls = classify_pts(pts[a:b+1])
            if cls not in found_nc or len(pts) < len(found_nc[cls][0]):
                found_nc[cls] = (list(pts), (a, b), blks)

print(f"carryNineRule default reached: {len(found_c9)} / 24")
for k in sorted(found_c9):
    pts, ab, blks = found_c9[k]
    print(f"  C9 {k}: pts={pts} blk={ab} all_blks={blks}")

print(f"\nnoCapRule reached: {len(found_nc)} / 24")
for k in sorted(found_nc):
    pts, ab, blks = found_nc[k]
    print(f"  NC {k}: pts={pts} blk={ab} all_blks={blks}")
