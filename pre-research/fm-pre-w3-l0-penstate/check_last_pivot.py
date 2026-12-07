#!/usr/bin/env python3
import random
from fuzz_penstate import *

rng = random.Random(12345)
different_non_new = 0
total = 0
examples = []

for trial in range(6000):
    intervals = (trial % 2 == 1)
    wild_raw = (trial % 3 == 2)
    max_v = rng.choice([3, 4, 6, 10])
    n = rng.randint(5, 25)
    bars = gen_inclusion_free(rng, n, max_v, intervals, wild_raw)
    rname, r = rng.choice(rules)
    tie = rng.choice(['earlier', 'later'])
    for k in range(3, len(bars)):
        pref = bars[:k]
        nxt = bars[:k+1]
        p1 = pen_pivots(r, pref, tie)
        if not p1:
            continue
        p2 = pen_pivots(r, nxt, tie)
        total += 1
        f = p1[-1]
        g = p2[-1]
        if g.center != f.center and g.center + 1 != len(pref):
            different_non_new += 1
            s = pen_online_state(r, pref, tie)
            t = pen_online_state(r, nxt, tie)
            if len(examples) < 10:
                examples.append((rname, tie, intervals, wild_raw, s, t, len(pref),
                                 [(x.first, x.kind, x.extreme) for x in p1],
                                 [(x.first, x.kind, x.extreme) for x in p2],
                                 [(b.range.lo, b.range.hi, b.lowAt, b.highAt) for b in nxt]))

print(f"Total transitions: {total}, g != f and g != new: {different_non_new}")
for ex in examples:
    print("EX:", ex[:7])
    print("  p1:", ex[7])
    print("  p2:", ex[8])
    print("  bars:", ex[9])
