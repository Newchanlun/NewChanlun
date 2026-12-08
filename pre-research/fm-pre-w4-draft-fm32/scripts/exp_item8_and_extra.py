#!/usr/bin/env python3
"""Experiments for FM-32 item 8 (round 1), item 2 conditional prefix stability, item 5 minimality, item 7 settled readouts."""
import random
from pen_sim import (
    Bar, MergedBar, PenRule, OLD_RULE, NEW_RULE, SIX_RULE,
    kline_normalize, is_inclusion_free, scan_local_fractals,
    valid_pen_pair, pen_pivots, parse_pens, all_valid_pen_decomps,
    mk_point_bars, mk_raw_points,
)

def has_same_kind_tie(fs):
    seen = set()
    for f in fs:
        key = (f.kind, f.extreme)
        if key in seen:
            return True
        seen.add(key)
    return False

def adj_spans_ok(r: PenRule, fs):
    for i in range(len(fs) - 1):
        a, b = fs[i], fs[i + 1]
        if a.kind == b.kind:
            return False
        if not (a.first + 3 <= b.first and a.center + r.minMergedSpan <= b.center
                and a.extremeAt + 1 + r.minRawSpan <= b.extremeAt):
            return False
    return True

def test_item8_round1():
    print("=== ITEM 8 ROUND 1: Testing conditional declarative uniqueness candidates ===")
    rng = random.Random(2026)
    # Use point bars (and fixed-width bars) with up to 15 price levels to avoid artificial ties
    results = {
        "U1a_notie_sameHead": None,
        "U1b_notie_sameHeadLast": None,
        "U1c_notie_sameHeadKind": None,
        "U1d_adjSpansOk": None,
        "U1e_notie_adjSpansOk": None,
    }
    for trial in range(15000):
        L = rng.randint(8, 22)
        if trial % 2 == 0:
            vals = [rng.randint(0, 20) for _ in range(L)]
            raw = mk_raw_points(vals)
        else:
            vals = [rng.randint(0, 20) for _ in range(L)]
            raw = [Bar(v, v + 3) for v in vals]
        ms = kline_normalize("up", raw)
        fs = scan_local_fractals(ms)
        if len(fs) < 3 or len(fs) > 10:
            continue
        for rule_name, rule in [("old", OLD_RULE), ("new", NEW_RULE), ("disj-old", PenRule(4, 0, True))]:
            decomps = all_valid_pen_decomps(rule, ms)
            if len(decomps) <= 1:
                continue
            notie = not has_same_kind_tie(fs)
            sp_ok = adj_spans_ok(rule, fs)
            # Check pairs of distinct decomps
            for i in range(len(decomps)):
                for j in range(i + 1, len(decomps)):
                    d1, d2 = decomps[i], decomps[j]
                    same_head = (d1[0] == d2[0])
                    same_last = (d1[-1] == d2[-1])
                    same_hkind = (d1[0].kind == d2[0].kind)
                    info = (rule_name, [ (b.range.lo, b.range.hi) for b in ms ],
                            [f.center for f in d1], [f.center for f in d2],
                            [(f.kind[0], f.center, f.extreme) for f in fs])
                    if notie and same_head and results["U1a_notie_sameHead"] is None:
                        results["U1a_notie_sameHead"] = info
                    if notie and same_head and same_last and results["U1b_notie_sameHeadLast"] is None:
                        results["U1b_notie_sameHeadLast"] = info
                    if notie and same_hkind and results["U1c_notie_sameHeadKind"] is None:
                        results["U1c_notie_sameHeadKind"] = info
                    if sp_ok and results["U1d_adjSpansOk"] is None:
                        results["U1d_adjSpansOk"] = info
                    if notie and sp_ok and results["U1e_notie_adjSpansOk"] is None:
                        results["U1e_notie_adjSpansOk"] = info
        if all(v is not None for v in results.values()):
            break
    for k, v in results.items():
        if v is None:
            print(f"  {k}: NO COUNTEREXAMPLE in 15000 trials")
        else:
            rname, bars_desc, c1, c2, fdesc = v
            print(f"  {k}: COUNTEREXAMPLE ({rname}) len={len(bars_desc)} c1={c1} c2={c2}")
            print(f"     fractals={fdesc}")
            print(f"     bars={bars_desc}")

def test_item8_targeted_U1d():
    # Targeted search specifically generating histories where adjacent fractals satisfy spans!
    print("\n=== ITEM 8 ROUND 1b: Targeted search on adjSpansOk (span >= 4 between every adjacent fractal) ===")
    rng = random.Random(999)
    found_u1d = None
    found_u1e = None
    for trial in range(15000):
        # Generate 4 to 7 pivots spaced by 4 or 5 bars with monotone ramps between them!
        n_piv = rng.randint(4, 7)
        # Ensure alternating top/bottom
        pivs = []
        cur = rng.randint(5, 15)
        d = 1  # start with bottom at index 1 -> wait: left > mid < right
        vals = [cur + 2, cur]
        # Next pivots alternating
        for k in range(1, n_piv):
            step = rng.randint(4, 5)
            if k % 2 == 1:
                # go up to a top strictly above cur by at least step
                nxt = cur + rng.randint(step, step + 10)
            else:
                # go down to a bottom strictly below cur by at least step
                nxt = cur - rng.randint(step, step + 10)
            # strict monotone ramp of length step from cur to nxt
            # pick step-1 strictly intermediate points
            lo, hi = min(cur, nxt), max(cur, nxt)
            mids = sorted(rng.sample(range(lo + 1, hi), step - 1))
            if nxt < cur:
                mids.reverse()
            vals.extend(mids)
            vals.append(nxt)
            cur = nxt
        # final wing
        if (n_piv - 1) % 2 == 1:
            vals.append(cur - 2)
        else:
            vals.append(cur + 2)
        ms = mk_point_bars(vals)
        fs = scan_local_fractals(ms)
        if not adj_spans_ok(OLD_RULE, fs):
            continue
        decomps = all_valid_pen_decomps(OLD_RULE, ms)
        if len(decomps) > 1:
            notie = not has_same_kind_tie(fs)
            if found_u1d is None:
                found_u1d = (vals, [[f.center for f in d] for d in decomps], [(f.kind[0], f.center, f.extreme) for f in fs], notie)
            if notie and found_u1e is None:
                found_u1e = (vals, [[f.center for f in d] for d in decomps], [(f.kind[0], f.center, f.extreme) for f in fs])
                break
    print("  Targeted U1d (adjSpansOk) counterexample:", found_u1d is not None)
    if found_u1d:
        print("   ", found_u1d)
    print("  Targeted U1e (notie + adjSpansOk) counterexample:", found_u1e is not None)
    if found_u1e:
        print("   ", found_u1e)

def test_item5_extra():
    print("\n=== ITEM 5 EXTRA: six > new? minimal old vs new ===")
    rng = random.Random(77)
    bars6 = [Bar(lo, hi) for lo in range(6) for hi in range(lo, 6)]
    six_gt_new = None
    best_old_gt_new = None
    for _ in range(10000):
        raw = [rng.choice(bars6) for _ in range(rng.randint(8, 22))]
        ms = kline_normalize("up", raw)
        po = parse_pens(OLD_RULE, ms)
        pn = parse_pens(NEW_RULE, ms)
        ps = parse_pens(SIX_RULE, ms)
        if len(ps) > len(pn) and six_gt_new is None:
            six_gt_new = (raw, ms, len(ps), len(pn))
        if len(po) > len(pn):
            if best_old_gt_new is None or len(raw) < len(best_old_gt_new[0]):
                best_old_gt_new = (raw, ms, len(po), len(pn))
    print("  six > new found?", six_gt_new is not None)
    if six_gt_new:
        print("    six>new raw len:", len(six_gt_new[0]), "merged:", len(six_gt_new[1]), "six/new:", six_gt_new[2], six_gt_new[3])
    print("  best old > new found?", best_old_gt_new is not None)
    if best_old_gt_new:
        raw, ms, lo, ln = best_old_gt_new
        print("    old>new raw len:", len(raw), "merged:", len(ms), "old/new:", lo, ln)
        print("    raw:", [(b.lo, b.hi) for b in raw])

def test_item2_conditional_prefix():
    print("\n=== ITEM 2: Testing conditional prefix stability ===")
    # Check: if h ++ tail is InclusionFree and (scanLocalFractals (h ++ tail)).IsChain (ValidPenPair r (h ++ tail)),
    # then parsePens r h tie <+: parsePens r (h ++ tail) tie?
    # Also check: what if h has pens, and tail stays strictly within [min_extreme, max_extreme]?
    # Wait: even if tail stays strictly within [lo, hi], can tail change parsePens.dropLast?
    # Let's test with random search!
    rng = random.Random(314)
    bars6 = [Bar(lo, hi) for lo in range(6) for hi in range(lo, 6)]
    rewrote_within_bounds = None
    for _ in range(5000):
        vals = [rng.randint(0, 6) for _ in range(rng.randint(12, 22))]
        ms = kline_normalize("up", mk_raw_points(vals))
        if len(ms) < 10:
            continue
        for cut in range(8, len(ms) - 1):
            pref = ms[:cut]
            p1 = parse_pens(OLD_RULE, pref, "earlier")
            if len(p1) < 2:
                continue
            lo = min(b.range.lo for b in pref)
            hi = max(b.range.hi for b in pref)
            if all(lo <= b.range.lo and b.range.hi <= hi for b in ms[cut:]):
                p2 = parse_pens(OLD_RULE, ms, "earlier")
                k1 = [(a.center, b.center) for a, b in p1[:-1]]
                k2 = [(a.center, b.center) for a, b in p2]
                if k2[:len(k1)] != k1:
                    rewrote_within_bounds = (vals, cut, [(a.center, b.center) for a, b in p1], k2)
                    break
        if rewrote_within_bounds:
            break
    print("  Rewrite dropLast even when tail stays within [min, max] of pref (preferEarlier):",
          rewrote_within_bounds is not None)
    if rewrote_within_bounds:
        print("   ", rewrote_within_bounds)

if __name__ == "__main__":
    test_item8_round1()
    test_item8_targeted_U1d()
    test_item5_extra()
    test_item2_conditional_prefix()
