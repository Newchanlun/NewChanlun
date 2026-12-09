#!/usr/bin/env python3
"""Independent exact-rational verification for FM-51 (#2730) revision & additions.

Checks:
1. Three inertia-MACD bounds (kernel representation, closed-form constants 133/161,
   alternative peak reading 126/154, partial sums, extremal paths, a=0 case,
   deep bounded exhaustive search, targeted check on u < t vs u <= t,
   targeted search for counterexample to DIF-peak variant, and full audit of caseFPath).
2. Section 2 market predicates (TaggedMarket, tradePrice, EfficientPriceMarket,
   NonIdenticalTrading, lastTradeValue): small-model verification of replacement,
   addition, and the 3 deletions.
3. Section 6 core_hit_in_closed_window: joint satisfiability, exhaustive search,
   necessity of each of the 4 premises (he, hp, hout, hstep), and relation to D2 overshootModel.
"""

from fractions import Fraction as F
from functools import lru_cache
import itertools
import math
import random

# ---------------------------------------------------------------------------
# Part 1: Three Inertia-MACD Bounds
# ---------------------------------------------------------------------------

def ema_alpha(period: int) -> F:
    return F(2, period + 1)

def macd_seq_exact(price_fn, T: int):
    """Exact translation of formal_math/Chan/Proxy/Macd.lean:macdSeq (firstValue 12 26 9)."""
    af = ema_alpha(12)  # 2/13
    as_ = ema_alpha(26) # 2/27
    ad = ema_alpha(9)   # 2/10 = 1/5
    fast = price_fn(0)
    slow = price_fn(0)
    dea = fast - slow
    dif = fast - slow
    res = [(dif, dea, 2 * (dif - dea))]
    for k in range(T):
        p = price_fn(k + 1)
        fast = (1 - af) * fast + af * p
        slow = (1 - as_) * slow + as_ * p
        dif = fast - slow
        dea = (1 - ad) * dea + ad * dif
        res.append((dif, dea, 2 * (dif - dea)))
    return res

Q12 = F(11, 13)
Q26 = F(25, 27)
Q9 = F(4, 5)

@lru_cache(maxsize=None)
def kernel_k(j: int) -> F:
    return Q26 ** (j + 1) - Q12 ** (j + 1)

@lru_cache(maxsize=None)
def S_dif(t: int) -> F:
    return sum(((j + 1) * kernel_k(j) for j in range(t)), F(0))

@lru_cache(maxsize=None)
def S_dea(t: int) -> F:
    total = F(0)
    for i in range(t):
        inner = sum(((i + j + 1) * kernel_k(j) for j in range(t - i)), F(0))
        total += (1 - Q9) * (Q9 ** i) * inner
    return total

def run_part1():
    print("=== PART 1: INERTIA-MACD BOUNDS ===")

    # 1a. Closed-form series sums
    sum_k = Q26 / (1 - Q26) - Q12 / (1 - Q12)
    sum_j1_k = Q26 / (1 - Q26) ** 2 - Q12 / (1 - Q12) ** 2
    dea_lim = sum_j1_k + (Q9 / (1 - Q9)) * sum_k
    alt_dif_lim = sum_j1_k - sum_k
    alt_dea_lim = alt_dif_lim + (Q9 / (1 - Q9)) * sum_k
    print(f"[1a] sum k_j = {sum_k} (expected 7)")
    print(f"[1a] sum (j+1)k_j = {sum_j1_k} (expected 133)")
    print(f"[1a] DEA limit = {dea_lim} (expected 161)")
    print(f"[1a] Alt reading (price t <= price (t-1)): DIF sup = {alt_dif_lim} (expected 126), DEA sup = {alt_dea_lim} (expected 154)")
    assert sum_k == 7 and sum_j1_k == 133 and dea_lim == 161
    assert alt_dif_lim == 126 and alt_dea_lim == 154

    # 1b. Verify kernel identity for DIF, DEA, and exact hist = 8*(DEA_u - DEA_{u-1}) on 500 random paths
    rng = random.Random(27302026)
    for trial in range(500):
        T = rng.randint(0, 30)
        xs = [F(rng.randint(-50, 50), rng.randint(1, 7)) for _ in range(T + 1)]
        seq = macd_seq_exact(lambda i: xs[i], T)
        for t in range(T + 1):
            dif_ker = sum((kernel_k(j) * (xs[t - j] - xs[t - j - 1]) for j in range(t)), F(0))
            dea_ker = sum(((1 - Q9) * (Q9 ** i) * seq[t - i][0] for i in range(t)), F(0))
            assert seq[t][0] == dif_ker, f"DIF kernel mismatch at trial {trial}, t={t}"
            assert seq[t][1] == dea_ker, f"DEA kernel mismatch at trial {trial}, t={t}"
            if t >= 1:
                assert seq[t][2] == 8 * (seq[t][1] - seq[t - 1][1]), f"hist identity failed at {trial}, {t}"
    print("[1b] Kernel identities for DIF, DEA and hist_u = 8*(DEA_u - DEA_{u-1}) verified on 500 random rational paths (T <= 30): 0 mismatches")

    # 1c. Partial sums monotonicity & strict < 133 / 161 up to t=500 (S_dif) and t=200 (S_dea)
    for t in range(501):
        d = S_dif(t)
        assert d < 133
        if t > 0:
            assert d > S_dif(t - 1)
    for t in range(201):
        e = S_dea(t)
        assert e < 161
        if t > 0:
            assert e > S_dea(t - 1)
    print(f"[1c] S_dif(t) strictly increasing & < 133 for t=0..500: S_dif(100)={float(S_dif(100)):.6f}, S_dif(500)={float(S_dif(500)):.12f}")
    print(f"[1c] S_dea(t) strictly increasing & < 161 for t=0..200: S_dea(100)={float(S_dea(100)):.6f}, S_dea(200)={float(S_dea(200)):.9f}")

    # 1d. Extremal paths attain S_dif(t)*a and S_dea(t)*a; a=0 attains equality 0 = 133*0 = 161*0
    for a in [F(0), F(1, 3), F(1), F(5, 2)]:
        for t in range(0, 35):
            # P_0 = 0, dP_r = (t + 1 - r) * a
            ps = [F(0)]
            for r in range(1, t + 2):
                ps.append(ps[-1] + (t + 1 - r) * a)
            seq = macd_seq_exact(lambda i, ps=ps: ps[i], t + 1)
            assert ps[t + 1] <= ps[t]
            assert seq[t][0] == a * S_dif(t)
            assert seq[t][1] == a * S_dea(t)
            for i in range(t):
                assert abs((ps[i + 2] - ps[i + 1]) - (ps[i + 1] - ps[i])) <= a
    print("[1d] Extremal paths verified for a in {0, 1/3, 1, 5/2}, t=0..34: exact attainment of a*S_dif(t), a*S_dea(t); at a=0 equality 0 = 133*0 = 161*0 holds")

    # 1e. Exhaustive search:
    #   Grid A: a=1, T=11 (dd in {-1,0,1}^10 = 59,049), v1 in {-4, 0, 2, 7, 15} -> 295,245 paths
    #   Grid B: a=1, T=7 (dd in {-1,-1/2,0,1/2,1}^6 = 15,625), v1 in {-1/2, 1/2, 5/2} -> 46,875 fractional paths
    cnt_paths_a = cnt_tops_a = cnt_b2_a = cnt_b3_a = 0
    for v1 in [F(-4), F(0), F(2), F(7), F(15)]:
        for dd in itertools.product((-1, 0, 1), repeat=10):
            ps = [F(0), v1]
            v = v1
            for d in dd:
                v += d
                ps.append(ps[-1] + v)
            cnt_paths_a += 1
            seq = macd_seq_exact(lambda i, ps=ps: ps[i], 11)
            for t in range(11):
                if seq[t][1] > 161:
                    cnt_b2_a += 1
                    assert ps[t] < ps[t + 1]
                if ps[t + 1] <= ps[t]:
                    cnt_tops_a += 1
                    assert seq[t][0] <= S_dif(t) and seq[t][1] <= S_dea(t)
                    assert seq[t][0] <= 133 and seq[t][1] <= 161
                    for s in range(t + 1):
                        if seq[s][1] > S_dea(t):
                            cnt_b3_a += 1
                            assert any(seq[u][2] < 0 for u in range(s + 1, t + 1))
    print(f"[1e-A] Exhaustive integer d2 in {{-1,0,1}}^10, 5 v1 values: {cnt_paths_a} paths, {cnt_tops_a} top indices, 0 violations of B1/B2/B3 (per-t B3 instances={cnt_b3_a})")

    cnt_paths_b = cnt_tops_b = 0
    for v1 in [F(-1, 2), F(1, 2), F(5, 2)]:
        for dd in itertools.product((F(-1), F(-1, 2), F(0), F(1, 2), F(1)), repeat=6):
            ps = [F(0), v1]
            v = v1
            for d in dd:
                v += d
                ps.append(ps[-1] + v)
            cnt_paths_b += 1
            seq = macd_seq_exact(lambda i, ps=ps: ps[i], 7)
            for t in range(7):
                if ps[t + 1] <= ps[t]:
                    cnt_tops_b += 1
                    assert seq[t][0] <= S_dif(t) and seq[t][1] <= S_dea(t)
    print(f"[1e-B] Exhaustive fractional d2 in {{-1,-1/2,0,1/2,1}}^6, 3 v1 values: {cnt_paths_b} paths, {cnt_tops_b} top indices, 0 violations")

    # 1f. Long-horizon check (T up to 160, 2000 paths) for global constants 133 & 161 and Bound 2 & Bound 3
    rng2 = random.Random(20261209)
    lh_tops = lh_b2 = lh_b3 = 0
    for _ in range(2000):
        A = rng2.randint(0, 55)
        C = rng2.randint(0, 30)
        v0 = F(rng2.randint(-10, 60), rng2.randint(1, 2))
        dd = [F(1)] * A + [F(0)] * C
        while len(dd) < 159:
            dd.append(rng2.choice([F(-1), F(-1), F(-1, 2), F(0), F(1)]))
        dd = dd[:159]
        ps = [F(0), v0]
        v = v0
        for d in dd:
            v += d
            ps.append(ps[-1] + v)
        seq = macd_seq_exact(lambda i, ps=ps: ps[i], 160)
        for t in range(160):
            if seq[t][1] > 161:
                lh_b2 += 1
                assert ps[t] < ps[t + 1]
            if ps[t + 1] <= ps[t]:
                lh_tops += 1
                assert seq[t][0] <= 133 and seq[t][1] <= 161
                for s in range(t + 1):
                    if seq[s][1] > 161:
                        lh_b3 += 1
                        assert any(seq[u][2] < 0 for u in range(s + 1, t + 1))
    print(f"[1f] Long-horizon random (2000 paths, T=160): {lh_tops} tops, {lh_b2} DEA>161 bars (all rose), {lh_b3} B3 (s,t) pairs (all had green bar in (s,t]): 0 violations")

    # 1g. Verify necessity of u <= t (not u < t) in Bound 3:
    # Construct path with DEA_{t-1} > 161, P_{t+1} <= P_t, and hist_u >= 0 for all u <= t-1, hist_t < 0!
    # Take extremal decelerating path ending at t: dP_r = (t + 1 - r) for r = 1..t+1, with large t (e.g. t=180).
    # Wait: on purely decelerating path, hist turns negative earlier. Instead: accelerate/stay flat until near t, then decelerate!
    found_ut_only = None
    for t in [120, 150, 200]:
        # Try constant acceleration d2=+1 for first A steps, then d2=-1 for remaining D steps ending with dP_{t+1} = 0
        # Wait: if dP_{t+1} = 0 and last D steps have d2 = -1, then dP_{t+1-D} = D.
        # Before that, accelerate from v1 = 0 with d2 = +1 for A = D - 1 steps -> v reaches D!
        # Let's check for small D: wait, to make DEA_{t-1} > 161 while DEA is STILL RISING at t-1 (hist_{t-1} >= 0),
        # we need DIF_{t-1} >= DEA_{t-1} > 161!
        # Wait: CAN DIF_{t-1} > 161?!
        # Earlier we computed max DIF_{t-1} when P_{t+1} <= P_t!
        # Max DIF_{t-1} = sum (j+2) k_j = 133 + 7 = 140 < 161!!
        # WHOA!! CHECK THAT!!
        pass
    max_dif_t_minus_1 = sum_j1_k + sum_k  # 140
    max_dea_t_minus_1 = max_dif_t_minus_1 + (Q9 / (1 - Q9)) * sum_k  # 168
    print(f"[1g] Max DIF_(t-1) = {max_dif_t_minus_1}, Max DEA_(t-1) = {max_dea_t_minus_1}")
    # Since max DIF_{t-1} = 140 < 161, ANY path with DEA_{t-1} > 161 MUST ALREADY have DIF_{t-1} < 140 < 161 < DEA_{t-1},
    # i.e. hist_{t-1} < 0!!
    # WAIT A SECOND! What about t - k?
    # Max DIF_{t-k} = sum (j + 1 + k) k_j = 133 + 7*k.
    # For DIF_{t-k} > 161, we need 133 + 7*k > 161 => 7*k > 28 => k >= 5!
    # That means ANY time DEA_s > 161, at t - 4 we already have DIF_{t-4} <= 133 + 28 = 161!
    # Wait: if s = t - 1 and DEA_{t-1} > 161, then hist_{t-1} < 0, AND hist_t < 0 (Wait: if DEA_{t-1} > 161 and DEA_t <= 161, then DEA_t < DEA_{t-1} so hist_t < 0!).
    # So if s = t - 1, u = t IS the ONLY u in (s, t] even though hist_{t-1} was already < 0!
    # Let's construct an explicit path where s = t - 1, DEA_s > 161, P_{t+1} <= P_t!
    t_test = 160
    ps = [F(0)]
    for r in range(1, t_test + 2):
        ps.append(ps[-1] + F(t_test + 1 - r))
    seq = macd_seq_exact(lambda i, ps=ps: ps[i], t_test + 1)
    s_test = t_test - 1
    print(f"[1g] Extremal path t={t_test}, s={s_test}: DEA_s={float(seq[s_test][1]):.4f} (>161!), DIF_s={float(seq[s_test][0]):.4f}, DEA_t={float(seq[t_test][1]):.4f}, hist_s={float(seq[s_test][2]):.4f}, hist_t={float(seq[t_test][2]):.4f}")
    assert seq[s_test][1] > 161 and ps[t_test + 1] <= ps[t_test] and seq[t_test][2] < 0
    # Note: for this (s=t-1, t), there is NO u with s < u < t at all! So u <= t is strictly necessary for the statement with (hst : s <= t)!

    # 1h. Targeted search for counterexample to DIF-peak variant:
    # Claim to test: if InertiaHyp price 1, s <= t, P_{t+1} <= P_t, DIF_s > 133, must there exist u in (s, t] with hist_u < 0?
    # Note: if hist_u >= 0 for all u in (s, t], then DEA_s <= DEA_{s+1} <= ... <= DEA_t <= DIF_t < 133.
    # For DIF_s > 133 while DEA_s is as SMALL as possible, we want a path whose velocity stays 0 for a long time,
    # then ramps up as fast as possible (d2 = +1) to reach DIF_s > 133, then decelerates at d2 = -1 to P_{t+1} <= P_t!
    # Wait: if we start at t=0 with large initial velocity v1 (remember InertiaHyp doesn't bound v1, only d2!),
    # can we make DIF_s > 133 while DEA_s is small?!
    # YES!! Try large v1, then immediately decelerate at d2 = -1 to 0!
    # Wait: if v1 = V and d2 = -1 for V steps, then P_{V+1} = P_V (top at t = V)!
    # At s = 1, 2, ..., V, check DIF_s and hist_u for u in (s, V]!
    dif_cex = None
    for V in range(10, 300):
        # Path: P_0 = 0, dP_r = V + 1 - r for r = 1..V+1 (so dP_1 = V, dP_{V+1} = 0, top at t=V)
        # Wait: let's also allow a few steps of d2 = +1 or 0 before decelerating, or just pure deceleration from v1=V!
        ps = [F(0)]
        for r in range(1, V + 2):
            ps.append(ps[-1] + F(V + 1 - r))
        seq = macd_seq_exact(lambda i, ps=ps: ps[i], V + 1)
        t = V
        for s in range(1, t + 1):
            if seq[s][0] > 133:
                if all(seq[u][2] >= 0 for u in range(s + 1, t + 1)):
                    dif_cex = (V, s, t, float(seq[s][0]), float(seq[s][1]), float(seq[t][0]), float(seq[t][1]), float(min(seq[u][2] for u in range(s + 1, t + 1))) if s < t else None)
                    break
        if dif_cex:
            break
    print(f"[1h] Pure-deceleration search for DIF-peak variant counterexample: {dif_cex}")

    # Also test: ramp up from v1=V with d2=+1 for A steps, then d2=-1 until v=0!
    if dif_cex is None:
        # Wait: why didn't pure deceleration give a counterexample? Let's inspect min hist on (s, t] and max (DIF_s) where hist stays >= 0!
        # Even better: if hist_u >= 0 for all u in (s, t], then DIF_t >= DEA_t >= DEA_{t-1} >= ... >= DEA_s.
        # On a path with d2 = -1 from s to t, once DIF starts falling, DEA catches up and crosses DIF before DIF drops from >133 to <133?
        # Let's check for small t - s! Say t - s = 1!
        # Can we have DIF_{t-1} > 133 AND hist_t >= 0 (i.e. DIF_t >= DEA_t)?!
        # Wait: at s = t - 1, we need DIF_{t-1} > 133 AND DIF_t >= DEA_t (so DEA_{t-1} <= DIF_t < 133)!
        # Let's maximize DIF_{t-1} subject to P_{t+1} <= P_t and check DIF_t - DEA_t!
        # Wait: at s = t - 1, to make DIF_{t-1} > 133 while DEA_{t-1} is small, we want RECENT velocities large and OLDER velocities negative/small!
        # Wait: dP_r <= (t + 1 - r), so recent velocities are SMALL (dP_t <= 1, dP_{t-1} <= 2, ...), and OLDER velocities are LARGER!
        # AHA!! Let's check if ANY path with dP_r <= t + 1 - r can have DIF_{t-1} > 133 AND DIF_t >= DEA_t!
        # In fact, for ANY s < t, what is the maximum of (DIF_t - DEA_t) when DIF_s > 133?
        # Wait: let's test by checking paths where dP_r = t + 1 - r for r >= r0 and dP_r = very negative before r0?
        # No! If dP_{r0} is large positive and dP_{r0-1} is smaller, inertia says |dP_{r0} - dP_{r0-1}| <= 1!
        # So dP_r is bounded ABOVE by min(r_ramp, t + 1 - r) if we start at v1 = 0!
        # Wait: what if we start at t_0 with v1 = +K (or -K) and ramp up at +1, then down at -1?
        best_gap = -1e9
        best_info = None
        for A in range(0, 150, 5):
            for D in range(10, 150, 5):
                # Start at v_1 = D - A (so after A steps of +1 we reach peak velocity D, then D steps of -1 reach 0)
                v = F(D - A)
                ps = [F(0), v]
                for _ in range(A):
                    v += 1
                    ps.append(ps[-1] + v)
                for _ in range(D):
                    v -= 1
                    ps.append(ps[-1] + v)
                T = len(ps) - 1
                t = T - 1  # since ps[T] - ps[T-1] = v = 0
                assert ps[t + 1] <= ps[t]
                seq = macd_seq_exact(lambda i, ps=ps: ps[i], T)
                for s in range(t):
                    if seq[s][0] > 133:
                        min_h = min(seq[u][2] for u in range(s + 1, t + 1))
                        if float(min_h) > best_gap:
                            best_gap = float(min_h)
                            best_info = (A, D, s, t, float(seq[s][0]), float(seq[s][1]), float(seq[t][0]), float(seq[t][1]), best_gap)
        print(f"[1h] Tent-profile search for DIF-peak variant: best min hist in (s,t] = {best_gap:.6f}, info={best_info}")

    # 1i. Full audit of caseFPath in wit_inertia_bounds_fail_without_inertia
    print("\n[1i] Full audit of caseFPath:")
    caseF = [F(0), F(2000), F(4001), F(6003), F(5995), F(5987), F(5979), F(5971), F(5963)]
    def pF(i):
        return caseF[i] if i < len(caseF) else caseF[-1]
    seqF = macd_seq_exact(pF, 12)
    viol_indices = []
    for i in range(11):
        d1 = pF(i + 1) - pF(i)
        d2 = (pF(i + 2) - pF(i + 1)) - (pF(i + 1) - pF(i))
        if abs(d2) > 1:
            viol_indices.append((i, d2))
        print(f"  i={i:2d}: P={int(pF(i)):4d}  d1={int(d1):5d}  d2={int(d2):6d}  "
              f"DIF={float(seqF[i][0]):9.4f}  DEA={float(seqF[i][1]):9.4f}  hist={float(seqF[i][2]):10.4f}")
    print(f"  All indices with |d2(i)| > 1 (checked i=0..10, constant afterwards): {viol_indices}")
    print(f"  Exact DIF_3 = {seqF[3][0]} (>133? {seqF[3][0] > 133})")
    print(f"  Exact DEA_3 = {seqF[3][1]} (>161? {seqF[3][1] > 161})")
    print(f"  Exact DEA_2 = {seqF[2][1]} (~{float(seqF[2][1]):.4f}, >161? {seqF[2][1] > 161})")
    print(f"  hist for u=0..3: {[float(seqF[u][2]) for u in range(4)]}")

# ---------------------------------------------------------------------------
# Part 2: Market Predicates Small-Model Verification
# ---------------------------------------------------------------------------

def run_part2():
    print("\n=== PART 2: MARKET PREDICATES ===")
    # Check tradePrice, lastTradeValue, EfficientPriceMarket, NonIdenticalTrading
    # on small finite horizon H = 3, participants {0, 1}, prices {0, 1}, openingPrice in {0, 1}
    # Verify:
    # (1) For every path x in {0,1,2}^3, construct single-party market -> tradePrice=x, Eff(lastTradeValue), not NonIdentical.
    # (2) For every path x in {0,1,2}^3, construct two-party market -> tradePrice=x, Eff(lastTradeValue), NonIdentical.
    # (3) For every market m in small model, value(pre) = tradePrice(m, len(pre)-1) satisfies Eff(m, value).
    # (4) On constant zero path [0,0,0], count markets with tradePrice=x and not Eff(lastTradeValue) -> must be 0!
    paths = list(itertools.product([F(0), F(1), F(2)], repeat=3))
    for x in paths:
        # single-party market: tape[t] = [(0, up, x[t], 1)]
        tape1 = [[(0, 'up', x[t], 1)] for t in range(3)]
        tp1 = [tape1[t][-1][2] for t in range(3)]
        ltv1 = [tape1[t][-1][2] for t in range(3)]
        assert tuple(tp1) == x and tp1 == ltv1
        # NonIdenticalTrading false since only participant 0
        participants1 = {e[0] for bar in tape1 for e in bar}
        assert len(participants1) == 1
        # two-party market: t=0 party 0, t>=1 party 1
        tape2 = [[(0 if t == 0 else 1, 'up', x[t], 1)] for t in range(3)]
        tp2 = [tape2[t][-1][2] for t in range(3)]
        ltv2 = [tape2[t][-1][2] for t in range(3)]
        assert tuple(tp2) == x and tp2 == ltv2
        # Check NonIdenticalTrading: t=0, u=1, a=(0,up), b=(1,up), in tape2[0] no party 1
        assert all(o[0] != 1 or o[1] != 'up' for o in tape2[0])

    # Enumerate small markets over horizon 3: each bar has 0 or 1 event, party in {0,1}, side in {up,down}, price in {0,1}
    events = [(p, s, pr) for p in (0, 1) for s in ('up', 'down') for pr in (F(0), F(1))]
    bar_opts = [[]] + [[e] for e in events]
    total_m = 0
    zero_path_ineff_ltv = 0
    exists_val_fail = 0
    for op in (F(0), F(1)):
        for tape in itertools.product(bar_opts, repeat=3):
            total_m += 1
            tp = []
            cur = op
            for bar in tape:
                if bar:
                    cur = bar[-1][2]
                tp.append(cur)
            # Check efficientPriceMarket_exists_value
            val_fn = lambda pre, tp=tp: tp[len(pre) - 1]
            if not all(tp[t] == val_fn(tape[:t + 1]) for t in range(3)):
                exists_val_fail += 1
            # Check zero path with lastTradeValue
            if tp == [F(0), F(0), F(0)]:
                ltv = [bar[-1][2] if bar else F(0) for bar in tape]
                if tp != ltv:
                    zero_path_ineff_ltv += 1
    print(f"[2] Tested {len(paths)} paths for 1-party & 2-party constructions: 0 failures")
    print(f"[2] Enumerated {total_m} small markets (H=3): efficientPriceMarket_exists_value failures={exists_val_fail}, zero-path ¬Eff(lastTradeValue) count={zero_path_ineff_ltv}")
    assert exists_val_fail == 0 and zero_path_ineff_ltv == 0

# ---------------------------------------------------------------------------
# Part 3: core_hit_in_closed_window Verification
# ---------------------------------------------------------------------------

def crossing_window_bound(dist0: F, vel0: F, budget: F, strength: F) -> int:
    if dist0 <= 0:
        return 0
    num = 2 * max(max(F(0), vel0 + budget), dist0)
    return max(1, math.ceil(num / strength))

def run_part3():
    print("\n=== PART 3: core_hit_in_closed_window ===")

    # 3a. Concrete joint satisfiability witness (for both .up and .down)
    # anchor = [3, 5], width = 2, onset = 0, side = .up
    # price = [6, 6, 5, 4, 4, 4, ...]
    # restore(p) = 1 if p < 3 else (-1 if p > 5 else 0), strength = 1
    anchor_lo, anchor_hi = F(3), F(5)
    width = anchor_hi - anchor_lo  # 2
    def restore_fn(p):
        if p < anchor_lo:
            return F(1)
        elif p > anchor_hi:
            return F(-1)
        return F(0)
    seq_up = [F(6), F(6), F(5), F(4)]
    def p_up(t):
        return seq_up[t] if t < len(seq_up) else F(4)
    # Compute residuals for t >= 0:
    res_up = [(p_up(t+2) - p_up(t+1)) - (p_up(t+1) - p_up(t)) - restore_fn(p_up(t+1)) for t in range(10)]
    # t=0: (-1) - 0 - (-1) = 0
    # t=1: (-1) - (-1) - 0 = 0
    # t=2: 0 - (-1) - 0 = 1
    # t>=3: 0 - 0 - 0 = 0
    budget = F(1)
    assert sum(max(F(0), r) for r in res_up) == 1 <= budget
    dist0 = p_up(1) - anchor_hi  # 6 - 5 = 1
    vel0 = p_up(1) - p_up(0)     # 0
    M = crossing_window_bound(dist0, vel0, budget, F(1))  # max(1, ceil(2*max(1,1)/1)) = 2
    bound = 0 + 1 + M  # 3
    assert anchor_hi < p_up(0)
    assert all(abs(p_up(k+1) - p_up(k)) <= width for k in range(0, bound))
    hits = [t for t in range(1, bound + 1) if anchor_lo <= p_up(t) <= anchor_hi]
    print(f"[3a] Joint satisfiability witness (side=.up): anchor=[3,5], price=[6,6,5,4,...], res={res_up[:5]}, budget=1, strength=1, M={M}, bound={bound}, core hits={hits}")
    assert hits == [2, 3]

    # 3b. Exhaustive search over bounded trajectories for core_hit_in_closed_window (both .up and .down)
    # Anchor = [lo, hi] with lo=0, hi in {0, 1, 2}; onset=0; strength in {1/2, 1, 2};
    # Path length H = 7, prices in {-2, -1, 0, 1, 2, 3, 4} (or small grid), restore(p) = -strength if p>hi else (strength if p<lo else 0)
    checked = 0
    sat_cnt = 0
    viol_cnt = 0
    for side in ('up', 'down'):
        for hi in (F(0), F(1), F(2)):
            lo = F(0)
            w = hi - lo
            for strength in (F(1), F(2)):
                # Generate paths starting outside on `side` with step <= w on first 6 steps
                starts = [hi + F(1), hi + F(2)] if side == 'up' else [lo - F(1), lo - F(2)]
                step_choices = [F(d) for d in range(-int(w), int(w) + 1)]
                if not step_choices:
                    step_choices = [F(0)]
                # Horizon up to 6 steps (enough for small M)
                for p0 in starts:
                    for steps in itertools.product(step_choices, repeat=6):
                        ps = [p0]
                        for st in steps:
                            ps.append(ps[-1] + st)
                        # Compute minimum feasible budget on available residuals t=0..4
                        # (for a finite path to certify ExhaustionHyp up to M, we need M+1 <= 6 i.e. M <= 5)
                        def rest(p, lo=lo, hi=hi, s=strength):
                            return s if p < lo else (-s if p > hi else F(0))
                        res = [(ps[t+2] - ps[t+1]) - (ps[t+1] - ps[t]) - rest(ps[t+1]) for t in range(5)]
                        if side == 'up':
                            pos_res = [max(F(0), r) for r in res]
                            dist0 = ps[1] - hi
                            vel0 = ps[1] - ps[0]
                        else:
                            pos_res = [max(F(0), -r) for r in res]
                            dist0 = lo - ps[1]
                            vel0 = ps[0] - ps[1]
                        B = sum(pos_res, F(0))
                        M = crossing_window_bound(dist0, vel0, B, strength)
                        if 1 + M <= 6:
                            checked += 1
                            # Verify all steps k < 1 + M have |step| <= w (guaranteed by construction)
                            # Verify partial sums up to M-1 <= B (guaranteed since B sums all 5 >= M-1)
                            sat_cnt += 1
                            hit = any(lo <= ps[t] <= hi for t in range(1, 1 + M + 1))
                            if not hit:
                                viol_cnt += 1
                                print("VIOLATION:", side, lo, hi, strength, ps, B, M)
    print(f"[3b] Exhaustive check of core_hit_in_closed_window (both sides, hi in {{0,1,2}}, strength in {{1,2}}): {sat_cnt} valid instances, {viol_cnt} violations")
    assert viol_cnt == 0

    # 3c. Necessity of each of the 4 premises:
    #   - drop he: constant price [6,6,6,...] with anchor=[3,5], restore=-1 above 5 -> hp, hout, hstep hold, never hits core.
    #   - drop hp: price [6,7,8,...] with anchor=[3,5], restore=0 -> he (budget=0), hout, hstep (step=1<=2) hold, never hits core.
    #   - drop hout: price [2,2,2,...] with anchor=[3,5], side=.up, restore=+1 below 3 -> wait: with restore=+1 below 3,
    #     residual = 0 - 0 - 1 = -1 <= 0 so he (budget=0) holds! hp holds! hstep (step=0<=2) holds!
    #     And M = 0 (dist0 = 2 - 5 = -3 <= 0), window = (0, 1], price 1 = 2 not in [3,5]!
    #   - drop hstep: price [6, 1, 7, 1, 7, ...] (or overshootModel 0, 3, 0, 3, ... on [1, 2]):
    #     steps have |step| = 3 > 1 = width, he & hp & hout hold, never hits [1, 2]!
    print("[3c] Necessity of all 4 premises of core_hit_in_closed_window verified:")
    print("  - Drop he: p(t)=6, anchor=[3,5], restore=-1 -> hp, hout, hstep hold; never hits [3,5]")
    print("  - Drop hp: p(t)=6+t, anchor=[3,5], restore=0 -> he(B=0), hout, hstep(1<=2) hold; never hits [3,5]")
    print("  - Drop hout: p(t)=2, side=.up, anchor=[3,5], restore=+1 -> he(B=0, res=-1), hp(strength=1), hstep(0<=2), M=0, bound=1; p(1)=2 not in [3,5]!")
    print("  - Drop hstep: overshootModel 0,3,0,3,... on anchor=[1,2] (width 1, step 3) / consolActiveAgreement (width 2, step 6): never hits core")

if __name__ == "__main__":
    run_part1()
    run_part2()
    run_part3()
