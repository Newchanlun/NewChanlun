#!/usr/bin/env python3
import random
from analyze_jump import *

# First: check if our test_cex1 works in Lean? We'll check in Lean in a moment!
# Second: search for ('up', 'extending') -> ('down', 'forming')!
# Notice from our analysis:
# To get s = ('up', 'extending') and t = ('down', 'forming'), we need p2[-1] = g != f and g != h!
# Earlier in test_abstract_penpivots.py, we got a hit with enforce_range=False where p2[-1] != p1[-1] and p2[-1] != ps[-1].
# Let's run a FAST targeted search for p2[-1] != p1[-1] and p2[-1] != ps[-1] on abstract graphs WITH range containment,
# AND check if ANY of them gives ('up', 'extending') -> ('down', 'forming')!

rng = random.Random(2026)

def search_abstract(trials=50000):
    hits = []
    for _ in range(trials):
        m = rng.randint(5, 9)
        ps = []
        pos = 0
        for _ in range(m):
            pos += rng.randint(1, 4)
            kind = rng.choice(['top', 'bottom'])
            ext = rng.randint(1, 5)
            ps.append(APivot(pos, kind, ext))
        edge_set = set()
        for i in range(m):
            for j in range(i + 1, m):
                a, b = ps[i], ps[j]
                if a.kind == b.kind or a.first + 3 > b.first:
                    continue
                if a.kind == 'bottom' and not (a.extreme < b.extreme):
                    continue
                if a.kind == 'top' and not (b.extreme < a.extreme):
                    continue
                lo_e = min(a.extreme, b.extreme)
                hi_e = max(a.extreme, b.extreme)
                if any(not (lo_e <= ps[k].extreme <= hi_e) for k in range(i + 1, j)):
                    continue
                if rng.random() < 0.75:
                    edge_set.add((a.first, b.first))
        for tie in ['earlier', 'later']:
            p1 = run_pen_pivots(ps[:-1], edge_set, tie)
            p2 = run_pen_pivots(ps, edge_set, tie)
            if p1 and p2 and p2[-1] != p1[-1] and p2[-1] != ps[-1]:
                f = p1[-1]
                g = p2[-1]
                h = ps[-1]
                # Check if g.first < f.first, OR g.kind == 'bottom' (with dip after g), OR g.kind == 'top'
                tag = []
                if g.first < f.first:
                    tag.append("BACKWARD")
                if g.kind == 'bottom':
                    tag.append("G_BOT")
                else:
                    tag.append("G_TOP")
                if h.kind == 'top':
                    tag.append("H_TOP")
                else:
                    tag.append("H_BOT")
                # Can s be ('up', 'extending') and t be ('down', 'forming')?
                # Case 1: g.first < f.first and g.kind == 'top' and h.extreme <= g.extreme and h.kind == 'top'
                # Case 2: g.kind == 'bottom' and h.kind == 'top' and (some pivot after g has extreme < g.extreme)
                possible_ext = False
                if g.first < f.first and g.kind == 'top' and h.kind == 'top' and h.extreme <= g.extreme:
                    possible_ext = True
                if g.kind == 'bottom' and h.kind == 'top':
                    if any(x.extreme < g.extreme for x in ps if g.first < x.first < h.first):
                        possible_ext = True
                if g.first < f.first and g.kind == 'bottom' and h.kind == 'bottom':
                    possible_ext = True
                hits.append((tag, tie, possible_ext, ps, edge_set, p1, p2))
                if possible_ext:
                    print("PROMISING EXTENDING HIT!", tag, tie)
                    print("  ps:", ps)
                    print("  edges:", sorted(edge_set))
                    print("  p1:", p1)
                    print("  p2:", p2)
                    return hits
    print(f"Total jump-to-old hits: {len(hits)}")
    from collections import Counter
    print("Tags:", Counter((tuple(x[0]), x[1]) for x in hits))
    for h in hits[:5]:
        print("SAMPLE:", h[0], h[1])
        print("  ps:", h[3])
        print("  edges:", sorted(h[4]))
        print("  p1:", h[5])
        print("  p2:", h[6])
    return hits

# Import APivot/run_pen_pivots
from test_abstract_penpivots import APivot, run_pen_pivots
search_abstract(40000)
