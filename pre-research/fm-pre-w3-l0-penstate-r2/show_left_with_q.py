#!/usr/bin/env python3
import random
from probe_invariants import *

def show_left_with_q():
    rules = [
        (3, 0, False), (3, 3, False), (4, 0, False),
        (3, 0, True),  (3, 3, True),  (4, 0, True),
    ]
    rng = random.Random(2026)
    shown = 0
    for trial in range(5000):
        n = rng.randint(15, 50)
        vmax = rng.choice([2, 3, 4])
        raw = [Bar(min(a,b), max(a,b)) for a, b in [(rng.randint(0, vmax), rng.randint(0, vmax)) for _ in range(n)]]
        bs_full = kline_normalize(rng.choice(['up', 'down']), raw)
        if len(bs_full) < 8:
            continue
        bs_prev = bs_full[:-1]
        ap0 = scan_fractals(bs_prev)
        ap1 = scan_fractals(bs_full)
        if len(ap1) == len(ap0):
            continue
        z = ap1[-1]
        if not any(equal_extreme(x, z) for x in ap0):
            continue
        for rule in rules:
            for tie in ['earlier', 'later']:
                _, anc0, tr0 = pen_pivots_trace(rule, bs_prev, tie)
                _, anc1, tr1 = pen_pivots_trace(rule, bs_full, tie)
                if not tr0 or not tr1:
                    continue
                for i in range(1, len(tr1)):
                    if tr1[i][-1] == z and tr1[i-1][-1] == z and len(tr1[i]) >= 3 and len(tr1[i-1]) >= 3:
                        if tr1[i][-2].first < tr1[i-1][-2].first:
                            shown += 1
                            print(f"#{shown} rule={rule} tie={tie} z=({z.center},{z.kind},{z.extreme})")
                            print("  prev_tr:", [[(u.center, u.extreme) for u in t] for t in tr0])
                            print("  curr_tr:", [[(u.center, u.extreme) for u in t] for t in tr1])
                            print("  eq_xs:", [(x.center, x.extreme) for x in ap0 if equal_extreme(x, z)])
                            if shown >= 6:
                                return

if __name__ == '__main__':
    show_left_with_q()
