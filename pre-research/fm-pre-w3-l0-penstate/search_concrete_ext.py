#!/usr/bin/env python3
import random
from analyze_jump import *

# Targeted search for ('up', 'extending') -> ('down', 'forming') or ('down', 'extending') -> ('up', 'forming')
# Key insight from our analysis:
# 1. We know `p1[-1] != p2[-1]` and `p2[-1] != h` happens when `penRepair` rewrites the chain after `h` triggers a rewind/replace/append/prepend.
# 2. It needs equal extremes (so small value domain {0, 1, 2, 3}!), and selective edge blocking (random lowAt/highAt with minRawSpan=3, or disjointFractal=True).
# Let's test 50,000 sequences with value domain {0,1,2,3} and minRawSpan in {1, 2, 3} and wild lowAt/highAt in {0..10}!

rng = random.Random(2596)

def gen_bars(n, max_v, intervals=False):
    bars = []
    for _ in range(n):
        for _ in range(30):
            if intervals:
                lo = rng.randint(0, max_v)
                hi = rng.randint(lo, min(max_v, lo + 2))
            else:
                lo = rng.randint(0, max_v)
                hi = lo
            b = Bar(lo, hi)
            if not bars or not has_inclusion(bars[-1].range, b):
                la = rng.choice([0, 1, 4, 8, 12, 20])
                ha = rng.choice([0, 1, 4, 8, 12, 20])
                bars.append(MergedBar(b, la, ha))
                break
        else:
            break
    return bars

found_forming = 0
found_extending = 0
found_jump_old = 0

for trial in range(12000):
    r = PenRule(
        minMergedSpan=rng.choice([3, 4]),
        minRawSpan=rng.choice([2, 3]),
        requireDisjointFractal=rng.choice([False, True]),
    )
    n = rng.randint(10, 18)
    max_v = rng.choice([2, 3, 4])
    bars = gen_bars(n, max_v, intervals=(trial % 3 == 0))
    if len(bars) < 8:
        continue
    for tie in ('earlier', 'later'):
        for k in range(7, len(bars)):
            pref = bars[:k]
            nxt = bars[:k+1]
            p1 = pen_pivots(r, pref, tie)
            if not p1: continue
            p2 = pen_pivots(r, nxt, tie)
            if not p2: continue
            f, g = p1[-1], p2[-1]
            if g.center != f.center and g.center + 1 != len(pref):
                found_jump_old += 1
                s = pen_online_state(r, pref, tie)
                t = pen_online_state(r, nxt, tie)
                if (s == ('up', 'forming') and t == ('down', 'forming')) or (s == ('down', 'forming') and t == ('up', 'forming')):
                    found_forming += 1
                if (s == ('up', 'extending') and t == ('down', 'forming')) or (s == ('down', 'extending') and t == ('up', 'forming')):
                    found_extending += 1
                    print("!!! FOUND EXTENDING COUNTEREXAMPLE !!!", r, tie, s, "->", t)
                    print("  bars:", [(b.range.lo, b.range.hi, b.lowAt, b.highAt) for b in nxt])
                    print("  p1:", [(x.first, x.kind, x.extreme) for x in p1])
                    print("  p2:", [(x.first, x.kind, x.extreme) for x in p2])
                    raise SystemExit(0)
                if found_jump_old <= 10:
                    print(f"jump_old #{found_jump_old}: r={r} tie={tie} {s}->{t} f=({f.first},{f.kind},{f.extreme}) g=({g.first},{g.kind},{g.extreme})")

print(f"Done: jump_old={found_jump_old}, forming_cex={found_forming}, extending_cex={found_extending}")
