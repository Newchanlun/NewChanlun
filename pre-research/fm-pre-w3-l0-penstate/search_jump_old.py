#!/usr/bin/env python3
import random
from fuzz_penstate import *

# Try to construct a concrete case where g != f and g != h, and check if (s.dir='up', t=('down','forming')) is possible!
rng = random.Random(999)

# Let's test targeted scenarios with requireDisjointFractal=True and wild lowAt/highAt and preferEarlier/preferLater
found_jump_old = []
found_cex = []

for trial in range(15000):
    r = PenRule(
        minMergedSpan=rng.choice([0, 3, 4]),
        minRawSpan=rng.choice([0, 1, 3, 5]),
        requireDisjointFractal=rng.choice([True, False]),
    )
    tie = rng.choice(['earlier', 'later'])
    n = rng.randint(10, 24)
    max_v = rng.choice([4, 5, 6, 8])
    bars = gen_inclusion_free(rng, n, max_v, intervals=True, wild_raw=True)
    if len(bars) < 8:
        continue
    for k in range(5, len(bars)):
        pref = bars[:k]
        nxt = bars[:k+1]
        p1 = pen_pivots(r, pref, tie)
        if not p1:
            continue
        p2 = pen_pivots(r, nxt, tie)
        f = p1[-1]
        g = p2[-1]
        if g.center != f.center and g.center + 1 != len(pref):
            s = pen_online_state(r, pref, tie)
            t = pen_online_state(r, nxt, tie)
            found_jump_old.append((r, tie, s, t, len(pref), f.center, g.center))
            if len(found_jump_old) <= 5:
                print(f"JUMP TO OLD! r={r} tie={tie} s={s} -> t={t} len={len(pref)} f.c={f.center} g.c={g.center}")
                print("  p1:", [(x.first, x.kind, x.extreme) for x in p1])
                print("  p2:", [(x.first, x.kind, x.extreme) for x in p2])
            if (s[0] == 'up' and t == ('down', 'forming')) or (s[0] == 'down' and t == ('up', 'forming')):
                found_cex.append((r, tie, s, t, nxt, p1, p2))
                print("!!! COUNTEREXAMPLE FOUND !!!", r, tie, s, "->", t)
                print("  bars:", [(b.range.lo, b.range.hi, b.lowAt, b.highAt) for b in nxt])
                break
    if found_cex:
        break

print(f"Done. found_jump_old={len(found_jump_old)}, found_cex={len(found_cex)}")
