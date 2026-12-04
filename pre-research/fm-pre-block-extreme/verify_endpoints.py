# Verify endpoint ordering (p0 vs pn) for all 14 possible block extremum patterns
# under strictly alternating, joined, seeded blocks of length 3, 4, 5, 6.

def make_segs(pts):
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

# Check for each of the 14 keys: can p0 < pn, p0 == pn, p0 > pn occur?
stats = {}

for length in [3, 4, 5, 6]:
    parity = 'odd' if length % 2 == 1 else 'even'
    vals = range(0, 6) if length <= 5 else range(0, 5)
    def dfs(pts):
        if len(pts) == length + 1:
            segs = make_segs(pts)
            if not segs or not has_seed(segs): return
            d0 = segs[0][0]
            H, L = max(pts), min(pts)
            h_s, h_e, h_m = (pts[0]==H), (pts[-1]==H), any(p==H for p in pts[1:-1])
            l_s, l_e, l_m = (pts[0]==L), (pts[-1]==L), any(p==L for p in pts[1:-1])
            # strict location: attained at start (not end), at end (not start), or strictly interior (neither start nor end)
            # Note: allow tie with interior for start/end or keep strict? Let's use strict (unique side) first.
            hc = 'start' if (h_s and not h_e and not h_m) else ('end' if (h_e and not h_s and not h_m) else ('mid' if (h_m and not h_s and not h_e) else None))
            lc = 'start' if (l_s and not l_e and not l_m) else ('end' if (l_e and not l_s and not l_m) else ('mid' if (l_m and not l_s and not l_e) else None))
            if not hc or not lc: return
            key = (hc, lc, parity, d0)
            rel = '<' if pts[0] < pts[-1] else ('=' if pts[0] == pts[-1] else '>')
            d = stats.setdefault(key, {})
            if (length, rel) not in d:
                d[(length, rel)] = list(pts)
            return
        last = pts[-1]
        if len(pts) == 1:
            cands = [v for v in vals if v != last]
        else:
            prev_up = pts[-1] > pts[-2]
            cands = [v for v in vals if (v < last if prev_up else v > last)]
        for v in cands:
            pts.append(v); dfs(pts); pts.pop()
    for v0 in vals:
        dfs([v0])

for key in sorted(stats.keys()):
    print(f"{key}:")
    for (ln, rel), pts in sorted(stats[key].items()):
        # Check DirectedEndpoints satisfaction: up => p0 <= pn, down => pn <= p0
        d0 = key[3]
        ok = (pts[0] <= pts[-1]) if d0 == 'up' else (pts[-1] <= pts[0])
        print(f"   n={ln}, p0 {rel} pn (DirectedEndpoints_ok={ok}): pts={pts}")
