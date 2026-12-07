#!/usr/bin/env python3
import random
from probe_invariants import *

def targeted_attack():
    rules = [
        (3, 0, False), (3, 3, False), (4, 0, False), (3, 5, False), (5, 0, False),
        (3, 0, True),  (3, 3, True),  (4, 0, True),  (3, 5, True),  (3, 8, True),
    ]
    rng = random.Random(2026)
    z_entered = 0
    z_left = 0
    tail_viol = 0
    # Check: when z is in tr1[-1] or enters tr1, can there exist ANY p in tr1_step (not just the step's prior) or ANY p in A with edge(p,z) and edge(p,x)?
    exists_any_p_x = 0
    # Specifically check the exact scenario: xs = [..., q, p, z], p moves left to p' (not just at head, also with q != None!)
    left_with_q = 0
    for trial in range(15000):
        mode = trial % 3
        if mode == 0:
            # Small alphabet, narrow & wide bars, long sequence
            n = rng.randint(15, 55)
            vmax = rng.choice([2, 3, 4])
            raw = []
            for _ in range(n):
                a = rng.randint(0, vmax)
                b = rng.randint(0, vmax)
                raw.append(Bar(min(a,b), max(a,b)))
        elif mode == 1:
            # Point bars with occasional wide bars, biased to repeat extremes 0 and 4
            n = rng.randint(15, 50)
            raw = []
            for _ in range(n):
                a = rng.choice([0, 0, 1, 2, 3, 4, 4])
                b = a if rng.random() < 0.6 else rng.choice([0, 1, 2, 3, 4])
                raw.append(Bar(min(a,b), max(a,b)))
        else:
            # Wave-like with equal peaks/troughs
            n = rng.randint(20, 60)
            raw = []
            for _ in range(n):
                a = rng.choice([0, 1, 2, 3, 4, 5])
                b = rng.choice([0, 1, 2, 3, 4, 5])
                raw.append(Bar(min(a,b), max(a,b)))
        bs_full = kline_normalize(rng.choice(['up', 'down']), raw)
        if len(bs_full) < 8:
            continue
        bs_prev = bs_full[:-1]
        ap0 = scan_fractals(bs_prev)
        ap1 = scan_fractals(bs_full)
        if len(ap1) == len(ap0):
            continue
        z = ap1[-1]
        # Quick filter: only interesting if there is an earlier x with equal_extreme(x, z)
        eq_xs = [x for x in ap0 if equal_extreme(x, z)]
        if not eq_xs:
            continue
        for rule in rules:
            for tie in ['earlier', 'later']:
                _, anc0, tr0 = pen_pivots_trace(rule, bs_prev, tie)
                _, anc1, tr1 = pen_pivots_trace(rule, bs_full, tie)
                if not tr0 or not tr1:
                    continue
                f = tr0[-1][-1]
                g = tr1[-1][-1]
                if g != f and g != z:
                    tail_viol += 1
                    print("TAIL VIOL!", rule, tie)
                    print("  raw=", raw)
                    print("  prev=", [u.center for u in tr0[-1]], "curr=", [u.center for u in tr1[-1]], "z=", z.center)
                    return
                saw_z = False
                for i, xs in enumerate(tr1):
                    if xs[-1] == z:
                        if not saw_z:
                            z_entered += 1
                            saw_z = True
                        if i > 0 and tr1[i-1][-1] == z and len(xs) >= 3 and len(tr1[i-1]) >= 3:
                            if xs[-2].first < tr1[i-1][-2].first:
                                left_with_q += 1
                    elif saw_z:
                        z_left += 1
                        print("Z LEFT!", rule, tie)
                        print("  raw=", raw)
                        print("  prev_tr=", [[u.center for u in t] for t in tr0])
                        print("  curr_tr=", [[u.center for u in t] for t in tr1])
                        return
    print(f"Done 15000 trials (with eq_xs): z_entered={z_entered}, z_left={z_left}, left_with_q={left_with_q}, tail_viol={tail_viol}")

if __name__ == '__main__':
    targeted_attack()
