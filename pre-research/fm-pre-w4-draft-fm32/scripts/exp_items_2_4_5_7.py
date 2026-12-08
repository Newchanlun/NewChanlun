#!/usr/bin/env python3
"""Experiments for FM-32 items 2, 4, 5, 6, 7."""
from itertools import product
from pen_sim import (
    Bar, MergedBar, PenRule, OLD_RULE, NEW_RULE, SIX_RULE,
    kline_normalize, is_inclusion_free, scan_local_fractals,
    valid_pen_pair, pen_pivots, parse_pens, mk_point_bars, mk_raw_points,
)

def test_item2_and_7_erasure():
    print("=== ITEM 2 & 7: Arbitrary-depth pen erasure with 4 prices {0,1,2,3} ===")
    for name, rule in [
        ("oldPenRule", OLD_RULE),
        ("newPenRule", NEW_RULE),
        ("sixBarPenRule", SIX_RULE),
        ("disjoint(new)", PenRule(3, 3, True)),
        ("disjoint(old)", PenRule(4, 0, True)),
        ("disjoint(six)", PenRule(3, 4, True)),
    ]:
        # Build k-step oscillation using 4 prices: 0, 1, 2, 3
        # Wait: for sixBarPenRule (minRawSpan=4, so extremeAt diff >= 5), use half-wave period 5:
        # [2, 1, 2, 1, 2, 1] has center diff 1 -> wait we need clean zigzag of period 5:
        # Actually with 4 prices {0,1,2,3} we can't make a strictly monotone 5-bar wave unless
        # we use bars with width OR oscillate {1,2} at period 1!
        # Wait: let's test oscillating [2, 1, 2, 1, ..., 2, 1] (only 2 prices 1 and 2!)
        for m in [2, 4, 6]:
            # Construct L bars alternating 2, 1, 2, 1, ...
            # Wait: for disjoint(old/new/six), [2,1,2] has range [1,2] and [1,2,1] has range [1,2], NOT strictUp!
            # For disjointFractalPenRule, bottom range.hi < top range.hi AND bottom range.lo < top range.lo:
            # e.g. bottom [2,1,2] (range [1,2]) vs top [3,4,3] (range [3,4]) -> needs 6 prices {0,1,2,3,4,5}!
            # Let's test BOTH 4-price (non-disjoint) and 6-price (works for ALL rules including disjoint!).
            pass

    # Test 4-price alternating for non-disjoint rules:
    # Wave: [2, 1, 2, 1, ...] has fractals at 1(B,1), 2(T,2), 3(B,1), 4(T,2), ...
    # For oldPenRule (mergedSpan>=4, rawSpan>=0), 1->6 (span 5) is valid!
    # For sixBarPenRule (mergedSpan>=3, rawSpan>=4 -> diff>=5), 1->6 (diff 5) is valid!
    for name, rule in [("old", OLD_RULE), ("new", NEW_RULE), ("six", SIX_RULE)]:
        for tie in ["earlier", "later"]:
            # 20 bars of alternating 2, 1 -> gives multiple pens
            pref_vals = [2 if i % 2 == 0 else 1 for i in range(20)]
            # Append [3, 0, 1] -> wait last of pref_vals (i=19) is 1; then 3 (i=20, top), 0 (i=21, bottom), 1 (i=22)
            full_vals = pref_vals + [3, 0, 1]
            pref_raw = mk_raw_points(pref_vals)
            full_raw = mk_raw_points(full_vals)
            m_pref = kline_normalize("up", pref_raw)
            m_full = kline_normalize("up", full_raw)
            p_pref = parse_pens(rule, m_pref, tie)
            p_full = parse_pens(rule, m_full, tie)
            print(f"4-price {name:4s} {tie:7s}: len(m_pref)={len(m_pref)} pens_pref={len(p_pref)} "
                  f"first_pen_end={p_pref[0][1].center if p_pref else None} -> pens_full={len(p_full)} "
                  f"pivots_full={[f.center for f in pen_pivots(rule, m_full, tie)]}")

    # Now test 6-price construction that works for ALL rules INCLUDING requireDisjointFractal=True!
    # Use wave of 6 prices {0, 1, 2, 3, 4, 5}:
    # bottom at 1: [2, 1, 2], middle ramp 3, top at 4: [3, 4, 3], middle ramp 2, bottom at 1: [2, 1, 2]...
    # Wait: period 6: [2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 4, 3, 2, 1, 2, 3, 4, 3, 2, 1, 2]
    # Center diff between 1 (bottom) and 4 (top) is 3! Wait for oldPenRule we need center diff >= 4,
    # and for sixBarPenRule we need raw diff >= 5!
    # With intervals (non-point bars!) we can get ANY length monotone ramp with ONLY 6 prices or with integers!
    # Wait: with point bars of 4 prices, even for disjoint=True, let's check:
    # With 6 prices {0,1,2,3,4,5}, can we have center diff >= 5?
    # What about [2, 1, 2, 2.5? no, integer intervals!]
    # Use bars [lo, hi] with lo, hi in {0, 1, 2, 3, 4, 5} (only 6 distinct prices!):
    #Wait: strictUp chain of length 5 in Bar(Fin 6):
    # [1,1] < [1,2]? NO, strictUp needs lo < lo' AND hi < hi'!
    # Actually with [1,2], [2,3], [3,4] we get length 3; with Bar(Nat) we have unbounded prices anyway,
    # OR with 6 prices {0,1,2,3,4,5}, wait: [2,1,2, 3,4,3, 2,1,2, 3,4,3, ...] has:
    # bottom at 1 (range [1,2]), top at 4 (range [3,4]), bottom at 7 (range [1,2]), top at 10 (range [3,4])...
    # Distance 1->10 is 9 (>= 4 and >= 5)! And range [1,2] strictUp [3,4]!
    print("\n--- 6-price construction for ALL rules (including requireDisjointFractal=True) ---")
    unit = [2, 1, 2, 3, 4, 3]
    pref_vals = unit * 4 + [2]  # length 25, ends at 2
    full_vals = pref_vals + [5, 0, 1]  # 25:5 (top), 26:0 (bottom), 27:1
    for name, rule in [
        ("old", OLD_RULE),
        ("new", NEW_RULE),
        ("six", SIX_RULE),
        ("disj-old", PenRule(4, 0, True)),
        ("disj-new", PenRule(3, 3, True)),
        ("disj-six", PenRule(3, 4, True)),
    ]:
        for tie in ["earlier", "later"]:
            m_pref = kline_normalize("up", mk_raw_points(pref_vals))
            m_full = kline_normalize("up", mk_raw_points(full_vals))
            p_pref = parse_pens(rule, m_pref, tie)
            p_full = parse_pens(rule, m_full, tie)
            print(f"6-price {name:8s} {tie:7s}: pens_pref={len(p_pref)} (dropLast={len(p_pref[:-1])}) "
                  f"-> pens_full={len(p_full)} pivots_full={[f.center for f in pen_pivots(rule, m_full, tie)]}")

def test_2_and_3_prices():
    print("\n=== Checking Fin 2 and Fin 3 for prefix erasure / unbounded delay ===")
    # On Fin 2: only Bars are [0,0], [0,1], [1,1].
    # Only strictUp pair is [0,0] < [1,1]!
    # So ANY inclusion-free sequence of length >= 2 MUST alternate [0,0] and [1,1]!
    # Wait: let's check if ANY alternating sequence on Fin 2 can rewrite a pen!
    for rule_name, rule in [("old", OLD_RULE), ("new", NEW_RULE), ("six", SIX_RULE)]:
        for tie in ["earlier", "later"]:
            # Try prefixes of alternating 0, 1, 0, 1, ...
            seq = [i % 2 for i in range(25)]
            prev_pens = None
            rewrites = []
            for n in range(1, 26):
                ms = mk_point_bars(seq[:n])
                ps = [(a.center, b.center) for a, b in parse_pens(rule, ms, tie)]
                if prev_pens is not None and len(prev_pens) > 0:
                    if not (len(ps) >= len(prev_pens) and ps[:len(prev_pens)] == prev_pens):
                        rewrites.append((n, prev_pens, ps))
                prev_pens = ps
            print(f"Fin2 {rule_name:4s} {tie:7s}: total_rewrites={len(rewrites)}, sample={rewrites[:3]}")

    # Check Fin 3: prices {0, 1, 2}! Can a completed pen be erased or rewritten with 3 prices?
    print("\n--- Testing Fin 3 (prices {0,1,2}) ---")
    # Wait: in Fin 3, can we have a pen with bottom=1, top=2, and then erase it with bottom=0?
    # To make bottom=1, wings must be 2: [2, 1, 2]. To make top=2, wings must be 1: [1, 2, 1].
    # If we oscillate [2, 1, 2, 1, ..., 2, 1], then append [0, 1]?
    # Wait: if we append 0 right after 2, top=2 -> bottom=0 is distance 1 (fails span),
    # BUT earlier top=2 -> bottom=0 has envelope [0, 2], which DOES include all intermediate 1s and 2s!
    # So earlier top=2 CAN connect to bottom=0! That replaces the LAST bottom, not the first pen!
    # What if we test systematically on Fin 3 with BFS/random search?
    import random
    rng = random.Random(42)
    bars3 = [Bar(lo, hi) for lo in range(3) for hi in range(lo, 3)]
    for rule_name, rule in [("old", OLD_RULE), ("new", NEW_RULE)]:
        for tie in ["earlier", "later"]:
            found_dropLast_rewrite = None
            found_pen0_rewrite = None
            for _ in range(3000):
                L = rng.randint(8, 22)
                raw = [rng.choice(bars3) for _ in range(L)]
                ms = kline_normalize("up", raw)
                # compare prefix vs full
                for cut in range(5, len(ms)):
                    p1 = [(a.center, b.center) for a, b in parse_pens(rule, ms[:cut], tie)]
                    p2 = [(a.center, b.center) for a, b in parse_pens(rule, ms, tie)]
                    if len(p1) >= 2:
                        if p2[:len(p1)-1] != p1[:-1]:
                            found_dropLast_rewrite = (ms[:cut], ms, p1, p2)
                            break
                    if len(p1) >= 1 and (len(p2) == 0 or p2[0] != p1[0]):
                        if found_pen0_rewrite is None:
                            found_pen0_rewrite = (ms[:cut], ms, p1, p2)
                if found_dropLast_rewrite:
                    break
            print(f"Fin3 {rule_name:4s} {tie:7s}: pen0_rewrite={found_pen0_rewrite is not None}, "
                  f"dropLast_rewrite={found_dropLast_rewrite is not None}")
            if found_dropLast_rewrite:
                _, _, p1, p2 = found_dropLast_rewrite
                print(f"   sample dropLast rewrite: {p1} -> {p2}")

def test_item4_fractal_edge():
    print("\n=== ITEM 4: fractalEdge necessity and insufficiency ===")
    # Check 1: When requireDisjointFractal = False, is crossing fractalEdge even necessary?
    # Test r10BadBars-like minimal example: [10, 0, 2, 3, 4, 5, 4] (bottom at 1: left=10, mid=0, right=2 -> edge=10; top at 5: mid=5 -> extreme=5 < 10!)
    vals = [10, 0, 2, 3, 4, 5, 4]
    ms = kline_normalize("up", mk_raw_points(vals))
    fs = scan_local_fractals(ms)
    print("vals=", vals, "fractals=", [(f.kind, f.center, f.extreme, f.edge) for f in fs])
    for name, rule in [("old", OLD_RULE), ("new", NEW_RULE), ("six", SIX_RULE),
                       ("disj-old", PenRule(4, 0, True)), ("disj-new", PenRule(3, 3, True))]:
        ok = valid_pen_pair(rule, ms, fs[0], fs[1])
        pens = parse_pens(rule, ms)
        print(f"  {name:8s}: valid_pen_pair={ok}, pens={len(pens)}, edge(a)={fs[0].edge}, extreme(b)={fs[1].extreme}")

    # Also test sixBarPenRule with [10, 0, 2, 3, 4, 5, 6, 5] (center 1 -> 6, diff 5 >= 5)
    vals6 = [10, 0, 2, 3, 4, 5, 6, 5]
    ms6 = kline_normalize("up", mk_raw_points(vals6))
    fs6 = scan_local_fractals(ms6)
    print("vals6=", vals6, "sixBar valid=", valid_pen_pair(SIX_RULE, ms6, fs6[0], fs6[1]),
          "edge(a)=", fs6[0].edge, "extreme(b)=", fs6[1].extreme)

    # Check 2: Standing strictly above fractalEdge (for bottom) does NOT guarantee forming a pen (even with disjoint=True)!
    # Bottom at 1: [2, 0, 1] -> edge = 2. Next bars stand strictly above 2: [3, 4, 5], or then fall below 0: [3, 4, -1]?
    # Wait: even [2, 0, 1, 3, 4, 5, 6] has bars strictly above edge=2 forever, zero pens!
    # And [2, 0, 1, 3, 4, -1, 0] has bars strictly above edge=2 AND then breaks bottom 0 (and has a top at 4!),
    # check if center 1 -> center 4 (diff 3) fails oldPenRule & sixBarPenRule & even newPenRule if distance < 3:
    # [2, 0, 1, 3, -1, 0]: bottom at 1 (edge=2), bar 3 = 3 > 2 (strictly above edge!), top at 3 (diff 2 < 3!), then bar 4 = -1 < 0!
    vals_fail = [2, 0, 1, 3, -1, 0]
    ms_fail = kline_normalize("up", mk_raw_points(vals_fail))
    for name, rule in [("old", OLD_RULE), ("new", NEW_RULE), ("six", SIX_RULE), ("disj-new", PenRule(3, 3, True))]:
        print(f"  stand-above-then-break {name:8s}: pens={len(parse_pens(rule, ms_fail))}")

def test_item5_rule_separation():
    print("\n=== ITEM 5: Pairwise separation of oldPenRule, newPenRule, sixBarPenRule & minimal old vs new ===")
    # 1. new vs old (and new vs six): raw length 7 -> merged length 6
    # Can raw length <= 6 EVER separate oldPenRule and newPenRule (on klineNormalize output)?
    # Let's check exhaustively on small bars of length 6!
    print("Checking if raw length 6 can separate old vs new on klineNormalize...")
    # Any raw bar of length 6 has indices 0..5. For any two fractals a, b in klineNormalize(raw):
    # a.left has source.last >= 0 => a.middle.source.first >= 1 => a.extremeAt >= 1.
    # b.right has source.first >= b.middle.source.last + 1 >= b.extremeAt + 1.
    # Since b.right.source.first <= raw.length - 1 = 5, b.extremeAt <= 4!
    # Therefore b.extremeAt - a.extremeAt <= 3 < 4 = 1 + newPenRule.minRawSpan!
    # And b.center - a.center <= 3 < 4 = oldPenRule.minMergedSpan!
    # So on ANY raw sequence of length <= 6, BOTH oldPenRule and newPenRule (and sixBarPenRule) produce 0 pens!
    # Wait: what about arbitrary MergedBar lists (not from klineNormalize)? On length 6 merged bars:
    # center 1 and center 4 (diff 3): oldPenRule needs diff 4 (0 pens), newPenRule needs diff 3 & raw diff 4 ->
    # if bar 2 or 3 has rawCount >= 2 (e.g. from raw length 7), newPenRule gives 1 pen while oldPenRule gives 0!
    # Let's verify all 6 pairwise ordered separations (A accepts, B rejects) on klineNormalize outputs!
    cases = [
        # (new=1, old=0, six=0): raw len 7, merged len 6, extremeAt (1, 5), diff = 4
        ("raw7_new1_old0_six0", [Bar(x, x) for x in [2, 0, 2, 2, 3, 5, 4]]),
        # (old=1, new=1, six=0): raw len 7, merged len 7, extremeAt (1, 5), center (1, 5)
        ("raw7_old1_new1_six0", [Bar(x, x) for x in [2, 0, 1, 2, 3, 4, 3]]),
        # (six=1, new=1, old=0): raw len 8, merged len 6, extremeAt (1, 6), center (1, 4)
        # Need 2 inclusions between center 1 and center 4! E.g. [2, 0, 2, 2, 2, 3, 5, 4]
        ("raw8_six1_new1_old0", [Bar(x, x) for x in [2, 0, 2, 2, 2, 3, 5, 4]]),
    ]
    for cname, raw in cases:
        ms = kline_normalize("up", raw)
        p_old = len(parse_pens(OLD_RULE, ms))
        p_new = len(parse_pens(NEW_RULE, ms))
        p_six = len(parse_pens(SIX_RULE, ms))
        fs = scan_local_fractals(ms)
        print(f"  {cname:22s}: raw={len(raw)} merged={len(ms)} centers={[f.center for f in fs]} "
              f"extAt={[f.extremeAt for f in fs]} -> old={p_old}, new={p_new}, six={p_six}")

    # Check: can parsePens(OLD) != parsePens(NEW) where old > new or old accepts something new doesn't on klineNormalize?
    # Wait: on klineNormalize, ValidPenPair(old) ALWAYS implies ValidPenPair(new)!
    # BUT can parsePens(OLD) have MORE pens than parsePens(NEW)? Let's search!
    import random
    rng = random.Random(123)
    bars5 = [Bar(lo, hi) for lo in range(5) for hi in range(lo, 5)]
    old_gt_new = None
    for _ in range(5000):
        raw = [rng.choice(bars5) for _ in range(rng.randint(10, 25))]
        ms = kline_normalize("up", raw)
        po = parse_pens(OLD_RULE, ms)
        pn = parse_pens(NEW_RULE, ms)
        if len(po) > len(pn):
            old_gt_new = (raw, ms, len(po), len(pn))
            break
    print(f"  Random search (5000 raw): old_pens > new_pens found? {old_gt_new is not None}")
    if old_gt_new:
        _, ms, lo, ln = old_gt_new
        print(f"    len(ms)={len(ms)}, old={lo}, new={ln}")

if __name__ == "__main__":
    test_item2_and_7_erasure()
    test_2_and_3_prices()
    test_item4_fractal_edge()
    test_item5_rule_separation()
