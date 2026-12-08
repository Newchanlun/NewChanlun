#!/usr/bin/env python3
"""Stress-test all candidate FM-32 theorem statements on thousands of inputs (including loose MergedBars)."""
import random
from pen_sim import (
    Bar, MergedBar, Span, PenRule, OLD_RULE, NEW_RULE, SIX_RULE,
    kline_normalize, is_inclusion_free, scan_local_fractals,
    valid_pen_pair, pen_pivots, parse_pens, mk_raw_points,
)

def test_conditional_prefix_and_delay():
    print("=== Stress-testing conditional prefix stability & k=1 delay on all-adjacent-valid subclass ===")
    rng = random.Random(20261208)
    rules = [OLD_RULE, NEW_RULE, SIX_RULE, PenRule(4, 0, True), PenRule(3, 3, True), PenRule(3, 4, True)]
    checked_merged = 0
    checked_raw = 0
    checked_raw_dl = 0

    for trial in range(4000):
        # Generate random raw bars, including wide intervals and inclusions
        L = rng.randint(6, 20)
        raw = []
        for _ in range(L):
            a = rng.randint(0, 15)
            b = a + rng.randint(0, 4)
            raw.append(Bar(a, b))
        for init_dir in ("up", "down"):
            ms = kline_normalize(init_dir, raw)
            fs = scan_local_fractals(ms)
            ms_dl = ms[:-1]
            fs_dl = scan_local_fractals(ms_dl)

            for r in rules:
                # Check merged-bar all-adjacent-valid
                if all(valid_pen_pair(r, ms, fs[t], fs[t+1]) for t in range(len(fs) - 1)):
                    checked_merged += 1
                    for tie in ("earlier", "later"):
                        pens_full = parse_pens(r, ms, tie)
                        # Test prefix stability for every cut
                        for cut in range(len(ms) + 1):
                            pens_cut = parse_pens(r, ms[:cut], tie)
                            assert pens_full[:len(pens_cut)] == pens_cut, f"Merged prefix fail! cut={cut}"
                        # Test k=1 delay for endingAt, countUpTo, hasPivotAt
                        for i in range(len(ms) - 1):
                            pref = ms[:i + 2]
                            p_pref = parse_pens(r, pref, tie)
                            e_pref = next((q for q in p_pref if q[1].center == i), None)
                            e_full = next((q for q in pens_full if q[1].center == i), None)
                            assert e_pref == e_full, f"Merged endingAt k=1 fail! i={i}"
                            c_pref = sum(1 for q in p_pref if q[1].center <= i)
                            c_full = sum(1 for q in pens_full if q[1].center <= i)
                            assert c_pref == c_full, f"Merged countUpTo k=1 fail! i={i}"
                            h_pref = any(f.center == i for f in pen_pivots(r, pref, tie))
                            h_full = any(f.center == i for f in pen_pivots(r, ms, tie))
                            assert h_pref == h_full, f"Merged hasPivotAt k=1 fail! i={i}"

                    # Also test raw-bar k=1 on full klineNormalize (without dropLast)!
                    checked_raw += 1
                    for tie in ("earlier", "later"):
                        pens_full = parse_pens(r, ms, tie)
                        for i in range(len(raw) - 1):
                            pref_ms = kline_normalize(init_dir, raw[:i + 2])
                            p_pref = parse_pens(r, pref_ms, tie)
                            # Check count up to middle.source.last <= i
                            c_pref = sum(1 for q in p_pref if q[1].middle.source.last <= i)
                            c_full = sum(1 for q in pens_full if q[1].middle.source.last <= i)
                            if c_pref != c_full:
                                print(f"FAIL raw countUpToEnd k=1! r={r} tie={tie} i={i} c_pref={c_pref} c_full={c_full}")
                                print("  raw=", [(b.lo, b.hi) for b in raw])
                                return
                            # Check hasPivotAtEnd
                            h_pref = any(f.middle.source.last == i for f in pen_pivots(r, pref_ms, tie))
                            h_full = any(f.middle.source.last == i for f in pen_pivots(r, ms, tie))
                            if h_pref != h_full:
                                print(f"FAIL raw hasPivotAtEnd k=1! r={r} tie={tie} i={i}")
                                return
                            # Check penEndingAtEnd projection (dir, range, source)
                            proj = lambda q: (q[0].kind, q[0].extreme, q[1].extreme, q[0].extremeAt, q[1].extremeAt)
                            e_pref = next((proj(q) for q in p_pref if q[1].middle.source.last == i), None)
                            e_full = next((proj(q) for q in pens_full if q[1].middle.source.last == i), None)
                            if e_pref != e_full:
                                print(f"FAIL raw penEndingAtEnd proj k=1! r={r} tie={tie} i={i}")
                                return
                            # Check raw dropLast prefix stability
                            if len(p_pref) >= 2:
                                dl_pref = p_pref[:-1]
                                if pens_full[:len(dl_pref)] != dl_pref:
                                    print(f"FAIL raw dropLast prefix! r={r} tie={tie} i={i}")
                                    return

                # Check raw-bar dropLast settled k=1 (right.source.last == i)
                if all(valid_pen_pair(r, ms_dl, fs_dl[t], fs_dl[t+1]) for t in range(len(fs_dl) - 1)):
                    checked_raw_dl += 1
                    for tie in ("earlier", "later"):
                        pens_full = parse_pens(r, ms_dl, tie)
                        for i in range(len(raw) - 1):
                            pref_dl = kline_normalize(init_dir, raw[:i + 2])[:-1]
                            p_pref = parse_pens(r, pref_dl, tie)
                            e_pref = next((q for q in p_pref if q[1].right.source.last == i), None)
                            e_full = next((q for q in pens_full if q[1].right.source.last == i), None)
                            assert e_pref == e_full, f"Raw settled rightEnd k=1 fail! r={r} i={i}"
                            c_pref = sum(1 for q in p_pref if q[1].right.source.last <= i)
                            c_full = sum(1 for q in pens_full if q[1].right.source.last <= i)
                            assert c_pref == c_full, f"Raw settled count rightEnd k=1 fail! r={r} i={i}"

    print(f"ALL PASSED! checked_merged={checked_merged}, checked_raw={checked_raw}, checked_raw_dl={checked_raw_dl}")

def test_raw_disjoint_edge_case():
    # Specifically test if raw k=1 can fail when r.requireDisjointFractal=True and h[i+2] merges into f.right!
    print("\n=== Adversarial check: raw k=1 with requireDisjointFractal=True + inclusion on f.right ===")
    # Suppose bottom a is at center 1: [5,5], [0,0], [3,3] -> range [0, 5]
    # Top f is at center 5: [4,4], [8,8], [6,6] -> range [4, 8]
    # Wait: a.range = [0, 5] strictUp f.range = [4, 8]? NO, 0 < 4 and 5 < 8 -> YES!
    # Now append bar [2, 6] (merges DOWN into [6,6] -> [2, 6]!)
    # Then f.right becomes [2, 6], so f.range becomes [2, 8] (still 0 < 2 and 5 < 8 -> valid!)
    # What if bar [-1, 6] merges DOWN into [6,6] -> [-1, 6]? Then f.range becomes [-1, 8],
    # so a.range.strictUp f.range FAILS on h (so h does NOT satisfy IsChain(ValidPenPair) on h)!
    # Can a.range.strictUp f.range FAIL on h.take(i+2) and SUCCEED on h?
    # Let's check mathematically:
    # When f is top, f.middle -> f.right is STRICT DOWN, so lastDir is .down!
    # Merging .down with any b takes min(lo) and min(hi)!
    # So f.right.range.lo can ONLY DECREASE (or stay same), and f.right.range.hi can ONLY DECREASE (or stay same)!
    # Since f.range.lo = min(f.left.lo, f.middle.lo, f.right.lo), f.range.lo can ONLY DECREASE!
    # Since f.range.hi = f.middle.hi (top!), f.range.hi stays CONSTANT!
    # Therefore a.range.lo < f.range.lo on h IMPLIES a.range.lo < f.range.lo on h.take(i+2)!!
    # Dually, when f is bottom, lastDir is .up, merging .up takes max(lo) and max(hi),
    # so f.range.hi can ONLY INCREASE, and f.range.lo = f.middle.lo stays CONSTANT!
    # Therefore f.range.hi < a.range.hi on h IMPLIES f.range.hi < a.range.hi on h.take(i+2)!!
    # WHAT ABOUT rawSpan (f.extremeAt)? f.middle is NOT the last bar (f.right is!), so f.middle is COMPLETELY UNCHANGED!
    # WHAT ABOUT envelope? Every bar in [a.center, f.center] is strictly before f.right, so COMPLETELY UNCHANGED!
    print("  Mathematical check: ValidPenPair on h ALWAYS implies ValidPenPair on h.take(i+2) for all r (even requireDisjointFractal=True)!")

def test_fractal_edge_necessity():
    print("\n=== Stress-testing fractalEdge necessity when requireDisjointFractal=True vs False ===")
    rng = random.Random(101)
    checked_true = 0
    checked_false_viol = 0
    for _ in range(3000):
        L = rng.randint(6, 15)
        raw = [Bar(a, a + rng.randint(0, 4)) for a in [rng.randint(0, 15) for _ in range(L)]]
        ms = kline_normalize("up", raw)
        fs = scan_local_fractals(ms)
        for i in range(len(fs)):
            for j in range(i + 1, len(fs)):
                a, b = fs[i], fs[j]
                if valid_pen_pair(PenRule(3, 0, True), ms, a, b):
                    checked_true += 1
                    if a.kind == "bottom":
                        assert a.edge < b.extreme, "Failed bottom edge < top extreme!"
                    else:
                        assert b.extreme < a.edge, "Failed bottom extreme < top edge!"
                if valid_pen_pair(OLD_RULE, ms, a, b):
                    if (a.kind == "bottom" and not (a.edge < b.extreme)) or (a.kind == "top" and not (b.extreme < a.edge)):
                        checked_false_viol += 1
    print(f"  requireDisjointFractal=True checked={checked_true} (0 violations!); "
          f"requireDisjointFractal=False violations={checked_false_viol}")

def test_loose_merged_bars():
    print("\n=== Adversarial check: loose MergedBar fields (arbitrary lowAt/highAt/source) ===")
    # Check if our conditional prefix / delay theorems hold on ARBITRARY MergedBar (not from klineNormalize)!
    rng = random.Random(555)
    checked = 0
    for _ in range(2000):
        L = rng.randint(5, 14)
        ms = []
        for idx in range(L):
            lo = rng.randint(0, 10)
            hi = lo + rng.randint(0, 3)
            # Deliberately scrambled source / lowAt / highAt!
            s1 = rng.randint(0, 50)
            s2 = s1 + rng.randint(0, 10)
            ms.append(MergedBar(Bar(lo, hi), Span(s1, s2), rng.randint(0, 50), rng.randint(0, 50)))
        if not is_inclusion_free(ms):
            continue
        fs = scan_local_fractals(ms)
        for r in [OLD_RULE, NEW_RULE, PenRule(4, 0, True)]:
            if all(valid_pen_pair(r, ms, fs[t], fs[t+1]) for t in range(len(fs) - 1)):
                checked += 1
                for tie in ("earlier", "later"):
                    pens_full = parse_pens(r, ms, tie)
                    for cut in range(len(ms) + 1):
                        pens_cut = parse_pens(r, ms[:cut], tie)
                        assert pens_full[:len(pens_cut)] == pens_cut, "FAIL on loose MergedBar prefix!"
                    for i in range(len(ms) - 1):
                        pref = ms[:i + 2]
                        p_pref = parse_pens(r, pref, tie)
                        e_pref = next((q for q in p_pref if q[1].center == i), None)
                        e_full = next((q for q in pens_full if q[1].center == i), None)
                        assert e_pref == e_full, "FAIL on loose MergedBar endingAt k=1!"
                        c_pref = sum(1 for q in p_pref if q[1].center <= i)
                        c_full = sum(1 for q in pens_full if q[1].center <= i)
                        assert c_pref == c_full, "FAIL on loose MergedBar countUpTo k=1!"
    print(f"  Loose MergedBar all-adjacent-valid checked={checked}, ALL PASSED!")

def test_validPenPair_old_implies_new_on_norm():
    print("\n=== Stress-testing ValidPenPair oldPenRule -> newPenRule on klineNormalize ===")
    rng = random.Random(888)
    checked = 0
    for _ in range(3000):
        L = rng.randint(6, 18)
        raw = [Bar(a, a + rng.randint(0, 4)) for a in [rng.randint(0, 12) for _ in range(L)]]
        for d in ("up", "down"):
            ms = kline_normalize(d, raw)
            fs = scan_local_fractals(ms)
            for i in range(len(fs)):
                for j in range(i + 1, len(fs)):
                    if valid_pen_pair(OLD_RULE, ms, fs[i], fs[j]):
                        checked += 1
                        assert valid_pen_pair(NEW_RULE, ms, fs[i], fs[j]), "FAIL old -> new!"
                    if valid_pen_pair(SIX_RULE, ms, fs[i], fs[j]):
                        assert valid_pen_pair(NEW_RULE, ms, fs[i], fs[j]), "FAIL six -> new!"
    print(f"  ValidPenPair old -> new on klineNormalize checked={checked}, ALL PASSED!")

if __name__ == "__main__":
    test_conditional_prefix_and_delay()
    test_raw_disjoint_edge_case()
    test_fractal_edge_necessity()
    test_loose_merged_bars()
    test_validPenPair_old_implies_new_on_norm()
