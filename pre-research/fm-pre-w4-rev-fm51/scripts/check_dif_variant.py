#!/usr/bin/env python3
"""Check whether the DIF-peak variant (DIF_s > 133*a, s <= t, P_{t+1} <= P_t => exists u in (s,t], hist_u < 0)
has a counterexample via exact LP (if scipy available) or greedy ascent."""

from fractions import Fraction as F
import math

Q12 = 11 / 13
Q26 = 25 / 27
Q9 = 4 / 5

def k_float(j):
    return Q26 ** (j + 1) - Q12 ** (j + 1)

def macd_exact(vs):
    """Given velocities vs = [dP_1, ..., dP_T], compute exact (dif, dea, hist) for t = 0..T."""
    af, as_, ad = F(2, 13), F(2, 27), F(1, 5)
    p = F(0)
    fast = slow = dea = F(0)
    out = [(F(0), F(0), F(0))]
    for v in vs:
        p += v
        fast = (1 - af) * fast + af * p
        slow = (1 - as_) * slow + as_ * p
        dif = fast - slow
        dea = (1 - ad) * dea + ad * dif
        out.append((dif, dea, 2 * (dif - dea)))
    return out

try:
    from scipy.optimize import linprog
    HAS_SCIPY = True
except ImportError:
    HAS_SCIPY = False

print("HAS_SCIPY =", HAS_SCIPY)

if HAS_SCIPY:
    # Variables: v_0, ..., v_{t-1} representing dP_1, ..., dP_t (with dP_{t+1} <= 0, so v_{t-1} <= 1)
    # Constraints:
    #   v_{t-1} <= 1
    #   -1 <= v_{r+1} - v_r <= 1 for r = 0..t-2
    #   DIF_s >= 133 + eps
    #   hist_u >= 0 for u = s+1..t  (i.e. DIF_u - DEA_{u-1} >= 0)
    # Objective: maximize min (DIF_s - 133) -> maximize DIF_s subject to hist_u >= 0!
    best = None
    for t in [40, 80, 120, 160]:
        # Precompute linear weights of DIF_u and DEA_u in terms of v_0..v_{t-1}
        dif_w = [[0.0] * t for _ in range(t + 1)]
        dea_w = [[0.0] * t for _ in range(t + 1)]
        for u in range(1, t + 1):
            for j in range(u):
                dif_w[u][u - 1 - j] = k_float(j)
            for r in range(t):
                dea_w[u][r] = Q9 * dea_w[u - 1][r] + (1 - Q9) * dif_w[u][r]
        for gap in [1, 2, 3, 5, 10, 20]:
            s = t - gap
            if s < 1:
                continue
            A_ub = []
            b_ub = []
            # v_{t-1} <= 1
            row = [0.0] * t; row[t - 1] = 1.0
            A_ub.append(row); b_ub.append(1.0)
            # |v_{r+1} - v_r| <= 1
            for r in range(t - 1):
                r1 = [0.0] * t; r1[r + 1] = 1.0; r1[r] = -1.0
                A_ub.append(r1); b_ub.append(1.0)
                r2 = [0.0] * t; r2[r + 1] = -1.0; r2[r] = 1.0
                A_ub.append(r2); b_ub.append(1.0)
            # hist_u >= 0 <=> DEA_{u-1} - DIF_u <= 0 for u = s+1..t
            for u in range(s + 1, t + 1):
                row = [dea_w[u - 1][r] - dif_w[u][r] for r in range(t)]
                A_ub.append(row); b_ub.append(0.0)
            # Maximize DIF_s <=> minimize -DIF_s
            c = [-dif_w[s][r] for r in range(t)]
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=(None, None), method="highs")
            if res.success:
                val = -res.fun
                if best is None or val > best[0]:
                    best = (val, t, s, res.x)
    print(f"LP max DIF_s subject to hist_u >= 0 on (s, t]: {best[0]:.6f} at t={best[1]}, s={best[2]}")
    if best[0] > 133.0:
        print("COUNTEREXAMPLE CANDIDATE FOUND! Checking exact rationals...")
        t, s, x = best[1], best[2], best[3]
        # Round carefully or project to exact rationals satisfying |v_{r+1}-v_r| <= 1 and v_{t-1} <= 1
        vs = [F(round(v * 1000), 1000) for v in x]
        # Enforce exact inertia from right to left
        vs[t - 1] = min(vs[t - 1], F(1))
        for r in range(t - 2, -1, -1):
            if vs[r] - vs[r + 1] > 1:
                vs[r] = vs[r + 1] + 1
            elif vs[r + 1] - vs[r] > 1:
                vs[r] = vs[r + 1] - 1
        vs.append(F(0))  # dP_{t+1} = 0
        seq = macd_exact(vs)
        print(f"Exact DIF_s = {float(seq[s][0]):.6f} (>133? {seq[s][0] > 133})")
        print(f"Exact DEA_s = {float(seq[s][1]):.6f}")
        print(f"Exact min hist on (s, t] = {float(min(seq[u][2] for u in range(s + 1, t + 1))):.6f}")
        print(f"All hist >= 0 on (s, t]? {all(seq[u][2] >= 0 for u in range(s + 1, t + 1))}")
        print(f"Exact inertia holds? {all(abs(vs[r+1] - vs[r]) <= 1 for r in range(len(vs)-1))}")
else:
    # Pure Python simple test: for t=120, s=119, what is max DIF_{t-1} if we set v_r negative for old r and max for recent r?
    # To make DIF_t >= DEA_{t-1} while DIF_{t-1} > 133:
    # Wait: DIF_t - DEA_{t-1} = sum_r (dif_w[t][r] - dea_w[t-1][r]) v_r.
    # For recent r (near t), dif_w[t][r] > dea_w[t-1][r], while for older r, dif_w[t][r] < dea_w[t-1][r]!
    # So pick a cutoff R: for r >= R set v_r = t - r (max allowed by top at t), and for r < R decrease v_r by -1 per step going backwards!
    best_dif = -1e9
    best_cex = None
    for t in [50, 80, 120, 160]:
        for R in range(0, t):
            vs = [F(0)] * (t + 1)
            for r in range(R, t):
                vs[r] = F(t - r)
            for r in range(R - 1, -1, -1):
                vs[r] = vs[r + 1] - F(1)
            vs[t] = F(0)
            seq = macd_exact(vs)
            for s in range(1, t):
                if all(seq[u][2] >= 0 for u in range(s + 1, t + 1)):
                    if float(seq[s][0]) > best_dif:
                        best_dif = float(seq[s][0])
                        best_cex = (t, R, s, seq[s][0], seq[s][1], seq[t][0], seq[t][1], min(seq[u][2] for u in range(s + 1, t + 1)))
    print(f"Pure-Python cutoff search: best DIF_s with all hist>=0 on (s,t] = {best_dif:.6f}")
    if best_cex:
        t, R, s, difs, deas, dift, deat, minh = best_cex
        print(f"  t={t}, R={R}, s={s}: DIF_s={float(difs):.6f} (>133? {difs > 133}), DEA_s={float(deas):.6f}, DIF_t={float(dift):.6f}, DEA_t={float(deat):.6f}, min_hist={float(minh):.6f}")
