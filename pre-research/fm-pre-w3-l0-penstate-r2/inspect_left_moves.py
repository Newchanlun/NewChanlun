#!/usr/bin/env python3
import random
from probe_invariants import *

def inspect_left_moves():
    rules = [(3,3,False), (4,0,False), (3,4,False), (3,3,True), (4,0,True), (3,0,True), (3,0,False)]
    rng = random.Random(123)
    shown = 0
    z_entered = 0
    z_left = 0
    no_earlier_eq_violated = 0
    tail_locality_violated = 0
    # Also test: does a global property hold whenever z is tail?
    # Wait: what about: for ALL p in A' with edge(p, z), is there NO x in A with equal_extreme(x, z) and edge(p, x)?
    # Let's check that! (Probably false if p is earlier than x, wait let's check!)
    any_edge_to_eq = 0
    for trial in range(10000):
        n = rng.randint(10, 50)
        vmax = rng.choice([3, 4, 5, 6])
        raw = []
        for _ in range(n):
            a = rng.randint(0, vmax)
            b = rng.randint(0, vmax)
            raw.append(Bar(min(a,b), max(a,b)))
        bs_full = kline_normalize(rng.choice(['up', 'down']), raw)
        if len(bs_full) < 6:
            continue
        bs_prev = bs_full[:-1]
        for rule in rules:
            for tie in ['earlier', 'later']:
                ap0, anc0, tr0 = pen_pivots_trace(rule, bs_prev, tie)
                ap1, anc1, tr1 = pen_pivots_trace(rule, bs_full, tie)
                if not tr0 or not tr1 or len(ap1) == len(ap0):
                    continue
                z = ap1[-1]
                f = tr0[-1][-1]
                g = tr1[-1][-1]
                if g != f and g != z:
                    tail_locality_violated += 1
                    print("TAIL LOCALITY VIOLATED!", rule, tie)
                    print("  raw=", raw)
                    print("  prev=", [u.center for u in tr0[-1]], "curr=", [u.center for u in tr1[-1]], "z=", z.center)
                    return
                edge1 = lambda a, b: valid_pen_pair(rule, bs_full, a, b)
                saw_z = False
                for step_i, xs in enumerate(tr1):
                    if xs[-1] == z:
                        if not saw_z:
                            z_entered += 1
                            saw_z = True
                        prior = xs[-2] if len(xs) >= 2 else None
                        if step_i > 0 and tr1[step_i-1][-1] == z:
                            prev_prior = tr1[step_i-1][-2] if len(tr1[step_i-1]) >= 2 else None
                            if prior is not None and prev_prior is not None and prior.first < prev_prior.first:
                                if shown < 5:
                                    shown += 1
                                    print(f"Left move #{shown}: rule={rule} tie={tie} prev_tr={[[u.center for u in t] for t in tr0]} curr_tr={[[u.center for u in t] for t in tr1]}")
                        if tie == 'earlier':
                            for x in ap0:
                                if equal_extreme(x, z) and (prior is None or edge1(prior, x)):
                                    no_earlier_eq_violated += 1
                                    print("NoEarlierEqualTail(earlier) VIOLATED!", rule, tie, "step=", step_i)
                                    print("  prev_tr:", [[u.center for u in t] for t in tr0])
                                    print("  curr_tr:", [[u.center for u in t] for t in tr1])
                                    print("  z=", z.center, "x=", x.center, "prior=", prior.center if prior else None)
                                    return
                        else:
                            for x in ap0:
                                if equal_extreme(x, z) and (prior is None or edge1(prior, x)):
                                    if any(edge1(x, y) for y in ap0):
                                        no_earlier_eq_violated += 1
                                        print("NoAppendableEqualTail(later) VIOLATED!", rule, tie)
                                        return
                    elif saw_z:
                        z_left += 1
                        print("Z LEFT TAIL!", rule, tie, "prev=", [u.center for u in tr0[-1]], "curr=", [u.center for u in tr1[-1]])
                        return
    print(f"Done 10000 trials: z_entered={z_entered}, z_left={z_left}, no_earlier_eq_violated={no_earlier_eq_violated}, tail_locality_violated={tail_locality_violated}")

if __name__ == '__main__':
    inspect_left_moves()
