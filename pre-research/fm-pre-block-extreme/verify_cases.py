from itertools import product

def make_segs(pts):
    # pts = [p0, p1, ..., pn], strictly alternating
    segs = []
    for i in range(len(pts)-1):
        a, b = pts[i], pts[i+1]
        if a == b: return None
        d = 'up' if b > a else 'down'
        if segs and segs[-1][0] == d: return None
        segs.append((d, min(a,b), max(a,b)))
    return segs

def has_seed(segs):
    for k in range(len(segs)-2):
        lo = max(segs[k][1], segs[k+1][1], segs[k+2][1])
        hi = min(segs[k][2], segs[k+1][2], segs[k+2][2])
        if lo <= hi:
            return True
    return False

def classify_pos(pts, val):
    at_start = (pts[0] == val)
    at_end = (pts[-1] == val)
    at_mid = any(p == val for p in pts[1:-1])
    # Strict disjoint classification:
    # 'start': reached at start (and not end; note tie with mid possible or strict unique)
    return (at_start, at_end, at_mid)

# Search for strict unique-extremum witnesses (no ties between start/end/mid) for all 36 combos!
found_strict = {}
found_allow_tie = {}

for length in [3, 4, 5, 6]:
    parity = 'odd' if length % 2 == 1 else 'even'
    vals = range(0, 7) if length <= 4 else range(0, 6)
    # To keep fast, dfs alternating chains
    def dfs(pts):
        if len(pts) == length + 1:
            segs = make_segs(pts)
            if not segs or not has_seed(segs):
                return
            d0 = segs[0][0]
            H, L = max(pts), min(pts)
            # strict unique: H attained ONLY at start, ONLY at end, or ONLY in interior
            h_s, h_e, h_m = (pts[0]==H), (pts[-1]==H), any(p==H for p in pts[1:-1])
            l_s, l_e, l_m = (pts[0]==L), (pts[-1]==L), any(p==L for p in pts[1:-1])
            h_cat_strict = 'start' if (h_s and not h_e and not h_m) else ('end' if (h_e and not h_s and not h_m) else ('mid' if (h_m and not h_s and not h_e) else None))
            l_cat_strict = 'start' if (l_s and not l_e and not l_m) else ('end' if (l_e and not l_s and not l_m) else ('mid' if (l_m and not l_s and not l_e) else None))
            if h_cat_strict and l_cat_strict:
                key = (h_cat_strict, l_cat_strict, parity, d0)
                if key not in found_strict:
                    found_strict[key] = list(pts)
            # Also check tie between start & end!
            if (h_s and h_e) or (l_s and l_e):
                tkey = (h_s, h_e, l_s, l_e, parity, d0)
                if tkey not in found_allow_tie:
                    found_allow_tie[tkey] = list(pts)
            return
        last = pts[-1]
        if len(pts) == 1:
            cands = [v for v in vals if v != last]
        else:
            prev_up = pts[-1] > pts[-2]
            cands = [v for v in vals if (v < last if prev_up else v > last)]
        for v in cands:
            pts.append(v)
            dfs(pts)
            pts.pop()
    for v0 in vals:
        dfs([v0])

print(f"Found strict unique-extremum witnesses: {len(found_strict)} / 36")
for parity in ['odd', 'even']:
    for d0 in ['up', 'down']:
        for h_pos in ['start', 'end', 'mid']:
            for l_pos in ['start', 'end', 'mid']:
                key = (h_pos, l_pos, parity, d0)
                if key in found_strict:
                    pts = found_strict[key]
                    segs = make_segs(pts)
                    print(f"  POSSIBLE  {key}: pts={pts} (n={len(segs)}, H={max(pts)}, L={min(pts)})")
                else:
                    print(f"  IMPOSSIBLE {key}")

print("\n=== Start-End tie cases (only possible for even blocks) ===")
for k, v in sorted(found_allow_tie.items()):
    print(f"  (h_s,h_e,l_s,l_e,parity,d0)={k}: pts={v}")
