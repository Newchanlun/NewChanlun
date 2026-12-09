#!/usr/bin/env python3
"""Independent exact-rational verification of Chan.Proxy.macdSeq and proxy_fine_macd_ne_coarse_macd."""

from fractions import Fraction


def ema_alpha(period: int) -> Fraction:
    return Fraction(2, period + 1)


def ema_init(alpha: Fraction, seed_kind: str, seed_val: Fraction, x0: Fraction) -> Fraction:
    if seed_kind == "firstValue":
        return x0
    if seed_kind == "atZero":
        return seed_val
    if seed_kind == "priorState":
        return (1 - alpha) * seed_val + alpha * x0
    raise ValueError(f"unknown seed_kind: {seed_kind}")


def macd_seq(fast: int, slow: int, sig: int,
             f_seed: tuple[str, Fraction],
             s_seed: tuple[str, Fraction],
             d_seed: tuple[str, Fraction],
             price_fn, t: int) -> tuple[Fraction, Fraction, Fraction]:
    af = ema_alpha(fast)
    as_ = ema_alpha(slow)
    ad = ema_alpha(sig)
    f = ema_init(af, f_seed[0], f_seed[1], price_fn(0))
    s = ema_init(as_, s_seed[0], s_seed[1], price_fn(0))
    d = ema_init(ad, d_seed[0], d_seed[1], f - s)
    for k in range(t):
        pk = price_fn(k + 1)
        f = (1 - af) * f + af * pk
        s = (1 - as_) * s + as_ * pk
        d = (1 - ad) * d + ad * (f - s)
    dif = f - s
    hist = 2 * (dif - d)
    return (dif, d, hist)


def fine_zero(_t: int) -> Fraction:
    return Fraction(0)


def fine_lead_pulse(k: int):
    def fn(t: int) -> Fraction:
        return Fraction(1) if t < k - 1 else Fraction(0)
    return fn


def fine_second_bar_pulse(k: int):
    """Pulse on t = k (first bar of second coarse bar), which is > 0 for all k >= 2."""
    def fn(t: int) -> Fraction:
        return Fraction(1) if (k <= t < 2 * k - 1) else Fraction(0)
    return fn


def coarse_close(k: int, price_fn):
    def fn(m: int) -> Fraction:
        return price_fn(k * m + (k - 1))
    return fn


def main():
    print("=== 1. Verify boundary cases k = 0 and k = 1 for proxy_fine_macd_ne_coarse_macd ===")
    for k in [0, 1]:
        # Test q = p on arbitrary non-trivial price sequence
        prices = [Fraction(3), Fraction(-5), Fraction(7), Fraction(2), Fraction(11), Fraction(0)]
        pfn = lambda t, ps=prices: ps[t] if t < len(ps) else Fraction(0)
        cc = coarse_close(k, pfn)
        all_eq = True
        for m in range(6):
            lhs = macd_seq(1, 2, 2, ("firstValue", Fraction(0)), ("firstValue", Fraction(0)), ("firstValue", Fraction(0)), pfn, k * m + max(0, k - 1))
            rhs = macd_seq(1, 2, 2, ("firstValue", Fraction(0)), ("firstValue", Fraction(0)), ("firstValue", Fraction(0)), cc, m)
            if lhs != rhs:
                all_eq = False
        print(f"  k={k}: taking q=p, lhs==rhs on sample price for m=0..5 -> {all_eq} (counterexample to negation!)")

    print("\n=== 2. Small-model check of proxy_fine_macd_ne_coarse_macd (firstValue seeding) ===")
    # Check k in 2..10, 1 <= fast < slow <= 15, sig in 1..6:
    # Since coarseClose k fineZero == coarseClose k (fineLeadPulse k), separation of macdSeq at m=0 (t=k-1)
    # rules out ANY q : MacdParams!
    total = 0
    fails = 0
    dif_eq_zero_fails = 0
    for k in range(2, 11):
        for fast in range(1, 16):
            for slow in range(fast + 1, 16):
                for sig in range(1, 7):
                    total += 1
                    pt0 = macd_seq(fast, slow, sig, ("firstValue", Fraction(0)), ("firstValue", Fraction(0)), ("firstValue", Fraction(0)), fine_zero, k - 1)
                    pt1 = macd_seq(fast, slow, sig, ("firstValue", Fraction(0)), ("firstValue", Fraction(0)), ("firstValue", Fraction(0)), fine_lead_pulse(k), k - 1)
                    if pt0 == pt1:
                        fails += 1
                    if pt0[0] != 0 or pt1[0] >= 0:
                        dif_eq_zero_fails += 1
    print(f"  firstValue grid (k=2..10, 1<=fast<slow<=15, sig=1..6): total={total}, fails={fails}, dif_formula_fails={dif_eq_zero_fails}")

    print("\n=== 3. Verify E7: seeding sensitivity on (fineZero, fineLeadPulse k) at t = k - 1 ===")
    # Grid matching cex-REPORT E7: k = 2..5, 1 <= fast < slow <= 10, sig = 1..5 (4 * 45 * 5 = 900)
    for seed_kind in ["atZero", "priorState"]:
        for seed_val in [Fraction(0), Fraction(1), Fraction(5)]:
            tot = 0
            non_sep_pt = []
            non_sep_dif = []
            for k in range(2, 6):
                for fast in range(1, 11):
                    for slow in range(fast + 1, 11):
                        for sig in range(1, 6):
                            tot += 1
                            sd = (seed_kind, seed_val)
                            pt0 = macd_seq(fast, slow, sig, sd, sd, sd, fine_zero, k - 1)
                            pt1 = macd_seq(fast, slow, sig, sd, sd, sd, fine_lead_pulse(k), k - 1)
                            if pt0 == pt1:
                                non_sep_pt.append((k, fast, slow, sig))
                            if pt0[0] == pt1[0]:
                                non_sep_dif.append((k, fast, slow, sig))
            extra_pt = [x for x in non_sep_pt if x[0] > 2]
            extra_dif = [x for x in non_sep_dif if x[0] > 2]
            print(f"  {seed_kind}({seed_val}): total={tot}, MacdPoint non-sep={len(non_sep_pt)} (k>2: {extra_pt}), dif non-sep={len(non_sep_dif)} (k>2: {extra_dif})")

    print("\n=== 4. Check what happens at m=1 (t = 2*k - 1) with fine_second_bar_pulse(k) for ALL seeds ===")
    # On fine_second_bar_pulse(k), price is 0 on 0..k-1 and 2k-1..inf, and 1 on k..2k-2.
    # For all k >= 2, coarseClose k matches fineZero everywhere (even at m=0 and m=1)!
    # Because the pulse happens at t >= k >= 2 > 0, it is ALWAYS read regardless of seed at t=0!
    # Wait: what about linear cancellation of dif/dea/hist on fine_second_bar_pulse? Let's test!
    for seed_kind in ["firstValue", "atZero", "priorState"]:
        tot = 0
        non_sep_pt = []
        non_sep_dif = []
        for k in range(2, 8):
            for fast in range(1, 15):
                for slow in range(fast + 1, 15):
                    for sig in range(1, 6):
                        tot += 1
                        sd = (seed_kind, Fraction(7))
                        pt0 = macd_seq(fast, slow, sig, sd, sd, sd, fine_zero, 2 * k - 1)
                        pt1 = macd_seq(fast, slow, sig, sd, sd, sd, fine_second_bar_pulse(k), 2 * k - 1)
                        if pt0 == pt1:
                            non_sep_pt.append((k, fast, slow, sig))
                        if pt0[0] == pt1[0]:
                            non_sep_dif.append((k, fast, slow, sig))
        print(f"  second_bar_pulse {seed_kind}(7): total={tot}, MacdPoint non-sep={len(non_sep_pt)} {non_sep_pt[:5]}, dif non-sep={len(non_sep_dif)} {non_sep_dif[:5]}")

    print("\n=== 5. Check single-step pulse at t = 2*k - 2 (just before 2nd coarse close, t >= 2) ===")
    # Wait: if price(2k - 2) = 1 and all other prices = 0:
    # coarseClose k is identically 0!
    # Wait: at t = 2k - 1, delta_f = (1 - af) * af, delta_s = (1 - as) * as -> CAN cancel at (2, 5)!
    # What if we test BOTH m=1 with pulse at 2k-2 AND m=2 with pulse at 2k-2?
    # Better yet: if pulse is 1 on t = 1..2k-2? Wait, that changes coarseClose at m=0 (t=k-1).
    # What if pulse is 1 on t = k..2k-2? At t = 2k-1:
    # delta_f = (1 - af) * (1 - (1 - af)^(k - 1))
    # delta_s = (1 - as) * (1 - (1 - as)^(k - 1))
    # Check if delta_f == delta_s can happen!
    print("  Checking delta_f = (1-af)*(1-(1-af)^(k-1)) vs delta_s on k=2..10, fast<slow<=30:")
    cancellations = []
    for k in range(2, 11):
        for fast in range(1, 31):
            af = ema_alpha(fast)
            df = (1 - af) * (1 - (1 - af) ** (k - 1))
            for slow in range(fast + 1, 31):
                as_ = ema_alpha(slow)
                ds = (1 - as_) * (1 - (1 - as_) ** (k - 1))
                if df == ds:
                    cancellations.append((k, fast, slow))
    print(f"  Exact dif cancellations for second_bar_pulse: {cancellations}")


if __name__ == "__main__":
    main()
