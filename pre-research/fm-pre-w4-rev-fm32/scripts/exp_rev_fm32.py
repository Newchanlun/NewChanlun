#!/usr/bin/env python3
"""Independent verification of FM-32 appended statements and witnesses."""

import itertools
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from pen_model import (
    Bar,
    MergedBar,
    NEW_PEN_RULE,
    OLD_PEN_RULE,
    PenRule,
    SIX_BAR_PEN_RULE,
    SIX_RULES,
    disjoint_rule,
    is_inclusion_free,
    kline_normalize,
    merged_has_pivot_at,
    merged_settled_pen_ending_at,
    mk_merged_points,
    mk_raw_points,
    parse_pens,
    pen_pivots,
    raw_has_pivot_at_end,
    raw_settled_pen_ending_at_end,
    scan_local_fractals,
    valid_pen_decomp,
    valid_pen_pair,
)

LOG_DIR = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm32/logs")
LOG_DIR.mkdir(parents=True, exist_ok=True)


def log_and_print(buf, msg):
    print(msg, flush=True)
    buf.append(msg)


def exp_a_refute_original(buf):
    """Test original exact-k appended statements on small models and wave family."""
    log_and_print(buf, "=== EXP A: Checking ORIGINAL exact-k statements ===")
    # 1. Exhaustive check over ALL inclusion-free point sequences of length <= 11 with values in 0..4
    # for k = 0, 1, 2, 3, 4 under oldPenRule, newPenRule, sixBarPenRule, ⟨0,0,false⟩.
    # Actually we only need to check the prefix condition: can (fm32MergedSettledPenEndingAt r tie pref i).isSome
    # EVER hold when pref.length = i + k + 1 and k <= max(3, r.min_merged_span)?
    test_rules = [
        ("zero_false", PenRule(0, 0, False)),
        ("zero_true", PenRule(0, 0, True)),
        ("old", OLD_PEN_RULE),
        ("new", NEW_PEN_RULE),
        ("six", SIX_BAR_PEN_RULE),
        ("disj_old", disjoint_rule(OLD_PEN_RULE)),
        ("disj_new", disjoint_rule(NEW_PEN_RULE)),
        ("disj_six", disjoint_rule(SIX_BAR_PEN_RULE)),
        ("m10_r0", PenRule(10, 0, False)),
        ("m0_r10", PenRule(0, 10, False)),
        ("m50_r50_t", PenRule(50, 50, True)),
    ]

    # Exhaustive check on 0..4 inclusion-free merged point sequences up to length 10
    # (count total histories and check smallest k where settledPenEndingAt isSome)
    min_k_seen = {name: None for name, _ in test_rules}
    total_seqs = 0
    prefix_checks = 0
    for L in range(1, 10):
        # Generate all inclusion-free sequences of length L on 0..3
        def gen(cur):
            nonlocal total_seqs, prefix_checks
            if len(cur) == L:
                total_seqs += 1
                mb = mk_merged_points(cur)
                for name, r in test_rules[:8]:
                    for tie in ("preferEarlier", "preferLater"):
                        pens = parse_pens(r, mb, tie)
                        if len(pens) >= 2:
                            for q in pens[:-1]:
                                i = q[1].center
                                k_val = L - 1 - i
                                prefix_checks += 1
                                if min_k_seen[name] is None or k_val < min_k_seen[name]:
                                    min_k_seen[name] = k_val
                return
            last = cur[-1] if cur else None
            for v in range(4):
                if v != last:
                    cur.append(v)
                    gen(cur)
                    cur.pop()

        gen([])
    log_and_print(buf, f"Exhaustive 0..3 inclusion-free len 1..9: seqs={total_seqs}, settled_hits={prefix_checks}")
    for name, r in test_rules[:8]:
        bound = max(3, r.min_merged_span) + 1
        log_and_print(buf, f"  rule={name} (M={r.min_merged_span}, R={r.min_raw_span}, disj={r.require_disjoint_fractal}): theoretical_min_k={bound}, empirical_min_k={min_k_seen[name]}")

    # Also test exact-k on the wave family W=[2,1,2,3,4,3] + tail [5,0,1] for k=0..30
    log_and_print(buf, "Wave family W^N ++ [2] ++ [5,0,1] exact-k coverage for k=0..30:")
    wave = [2, 1, 2, 3, 4, 3]
    for name, r in test_rules[:8]:
        for tie in ("preferEarlier", "preferLater"):
            # Try prefixes W_inf[:c] for c=1..120, record all achievable exact k = c - 1 - i
            w_long = (wave * 25)
            achievable_k = set()
            for c in range(1, 120):
                pref = w_long[:c]
                mb_pref = mk_merged_points(pref)
                pens = parse_pens(r, mb_pref, tie)
                if len(pens) < 2:
                    continue
                # find an erasure tail of len <= 4 on 0..5 keeping inclusion-free
                erased = False
                for tail in ([5, 0, 1], [0, 4], [0, 1], [5, 0, 2], [2, 5, 0, 1]):
                    if pref[-1] == tail[0]:
                        continue
                    full = pref + tail
                    mb_full = mk_merged_points(full)
                    if not is_inclusion_free(mb_full):
                        continue
                    if parse_pens(r, mb_full, tie) == []:
                        erased = True
                        for q in pens[:-1]:
                            i = q[1].center
                            k_val = c - 1 - i
                            if not merged_has_pivot_at(r, tie, mb_full, i):
                                achievable_k.add(k_val)
                        break
            missing = [k for k in range(31) if k not in achievable_k]
            log_and_print(buf, f"  {name:10s} {tie:13s}: missing k in 0..30 = {missing}")


def build_uniform_wave_witness(r: PenRule, tie: str, k: int, prices: int = 6):
    """Construct inclusion-free witness (h_vals, i, d) for replacement signature using W and tail."""
    S = max(3, r.min_merged_span, r.min_raw_span + 1)
    if prices == 6:
        wave = [2, 1, 2, 3, 4, 3]
        pad = [2]
        tail = [5, 0, 1]
        period = 6
    elif prices == 5:
        wave = [2, 1, 2, 3]
        pad = [2]
        tail = [4, 0, 1]
        period = 4
    elif prices == 4:
        if r.require_disjoint_fractal:
            wave = [2, 1, 2, 3]
            pad = [2]
            tail = [0, 3]
            period = 4
        else:
            wave = [2, 1]
            pad = [2]
            tail = [3, 0, 1]
            period = 2
    else:
        raise ValueError(prices)

    # Number of periods needed for one pen is ceil((S + period) / period), so for (2 pens + k buffer):
    # Ensure at least 3 periods * (ceil(S/period) + 2) + ceil(k/period) + 2
    step_periods = (S + period - 1) // period + 1
    # Need at least 2 pens in prefix AND pref_len - 1 - i >= k
    # Even under preferLater, if there are >= 2 + ceil(k / S) + 2 pens, then piv[1] is at least k bars before end!
    n_pens = max(3, (k // max(3, S)) + 4)
    n_periods = n_pens * step_periods + 2
    pref = wave * n_periods + pad
    full = pref + tail
    mb_pref = mk_merged_points(pref)
    mb_full = mk_merged_points(full)
    assert is_inclusion_free(mb_full), f"not inclusion free for prices={prices}"
    pens_pref = parse_pens(r, mb_pref, tie)
    assert len(pens_pref) >= 2, f"too few pens ({len(pens_pref)}) for r={r}, tie={tie}, k={k}"
    # Pick pen 0 (which is in dropLast)
    i = pens_pref[0][1].center
    d = len(pref) - 1 - i
    assert d >= k, f"d={d} < k={k} for r={r}, tie={tie}, n_periods={n_periods}"
    assert i + d < len(full)
    assert full[: i + d + 1] == pref
    # Check ALL conjuncts (merged)
    assert merged_settled_pen_ending_at(r, tie, mb_full[: i + d + 1], i) is not None
    assert merged_has_pivot_at(r, tie, mb_full[: i + d + 1], i) is True
    assert merged_has_pivot_at(r, tie, mb_full, i) is False
    assert parse_pens(r, mb_full, tie) == []
    # Check ALL conjuncts (raw, both policies)
    rb_full = mk_raw_points(full)
    for pol in ("up", "down"):
        assert raw_settled_pen_ending_at_end(pol, r, tie, rb_full[: i + d + 1], i) is not None
        assert raw_has_pivot_at_end(pol, r, tie, rb_full[: i + d + 1], i) is True
        assert raw_has_pivot_at_end(pol, r, tie, rb_full, i) is False
        assert parse_pens(r, kline_normalize(pol, rb_full), tie) == []
    return len(full), i, d, len(pens_pref)


def exp_b_verify_replacement_and_large_rules(buf):
    log_and_print(buf, "\n=== EXP B: Replacement signature across standard, grid, and LARGE rules ===")
    # 1. Six standard rules x 2 ties x k=0..30 (merged + raw x 2 policies)
    cnt = 0
    for r in SIX_RULES:
        for tie in ("preferEarlier", "preferLater"):
            for k in range(31):
                build_uniform_wave_witness(r, tie, k, prices=6)
                cnt += 1
    log_and_print(buf, f"Standard 6 rules x 2 ties x k=0..30 (merged + 2 raw policies): {cnt} cases PASSED (0 failures)")

    # 2. Broad grid of rules including degenerate and large minMergedSpan / minRawSpan
    ms_vals = [0, 1, 2, 3, 4, 5, 7, 10, 15, 25, 50, 100]
    rs_vals = [0, 1, 2, 3, 4, 6, 9, 15, 25, 50, 100]
    grid_cnt = 0
    for m in ms_vals:
        for rs in rs_vals:
            for disj in (False, True):
                r = PenRule(m, rs, disj)
                for tie in ("preferEarlier", "preferLater"):
                    build_uniform_wave_witness(r, tie, 10, prices=6)
                    grid_cnt += 1
    log_and_print(buf, f"Grid 12x11x2=264 rules x 2 ties (k=10, up to M=100,R=100): {grid_cnt} cases PASSED (0 failures)")

    # 3. Very large span rules with k=0..30 (selected k: 0, 1, 5, 15, 30, 100)
    large_rules = [
        PenRule(200, 0, False),
        PenRule(200, 0, True),
        PenRule(0, 200, False),
        PenRule(0, 200, True),
        PenRule(200, 200, False),
        PenRule(200, 200, True),
        PenRule(300, 250, True),
        PenRule(250, 300, True),
    ]
    large_cnt = 0
    for r in large_rules:
        for tie in ("preferEarlier", "preferLater"):
            for k in (0, 1, 5, 15, 30, 100):
                nlen, i, d, npens = build_uniform_wave_witness(r, tie, k, prices=6)
                large_cnt += 1
    log_and_print(buf, f"Very large rules (up to M=300,R=300) x 2 ties x 6 k-values: {large_cnt} cases PASSED (0 failures)")


def exp_c_price_cardinality(buf):
    log_and_print(buf, "\n=== EXP C: Price cardinality sufficiency (6, 5, 4, 3 prices) ===")
    test_rules = SIX_RULES + [
        PenRule(0, 0, False),
        PenRule(0, 0, True),
        PenRule(10, 0, False),
        PenRule(0, 10, True),
        PenRule(30, 30, False),
        PenRule(30, 30, True),
        PenRule(80, 60, True),
    ]
    for prices in (6, 5, 4):
        cnt = 0
        for r in test_rules:
            for tie in ("preferEarlier", "preferLater"):
                for k in (0, 1, 5, 15, 30):
                    build_uniform_wave_witness(r, tie, k, prices=prices)
                    cnt += 1
        log_and_print(buf, f"  {prices} prices: {cnt}/{cnt} rules x ties x k PASSED")

    # Test 3 prices {0, 1, 2} with disjointFractalPenRule oldPenRule and preferEarlier:
    # Check ALL inclusion-free sequences of length up to 14 on {0,1,2}
    # Note: on {0,1,2}, inclusion-free means adjacent values differ, so at most 3 * 2^(L-1) sequences!
    # For L=14 that's 3 * 2^13 = 24576 sequences - very fast!
    r_disj = disjoint_rule(OLD_PEN_RULE)
    erasure_hits_3p = {tie: 0 for tie in ("preferEarlier", "preferLater")}
    pen_seqs_3p = 0
    total_3p = 0
    for L in range(6, 15):
        # generate all inclusion-free seqs on {0,1,2} of length L
        seqs = [[0], [1], [2]]
        for _ in range(L - 1):
            seqs = [s + [v] for s in seqs for v in (0, 1, 2) if v != s[-1]]
        for s in seqs:
            total_3p += 1
            mb = mk_merged_points(s)
            for tie in ("preferEarlier", "preferLater"):
                if parse_pens(r_disj, mb, tie) != []:
                    pen_seqs_3p += 1
                    continue
                # check if any prefix had >= 2 pens (or even >= 1 pen!)
                for c in range(6, L):
                    if len(parse_pens(r_disj, mb[:c], tie)) >= 1:
                        erasure_hits_3p[tie] += 1
                        break
    log_and_print(buf, f"  3 prices (0..2), disj_old, len 6..14: total={total_3p}, non-empty-pen={pen_seqs_3p}, erasure_hits={erasure_hits_3p}")


def exp_d_erasure_witness_audit(buf):
    log_and_print(buf, "\n=== EXP D: Audit fm32_witness_erasure_not_forced_by_validPenDecomp ===")
    wave = [2, 1, 2, 3, 4, 3]
    pref25 = wave * 4 + [2]
    full28 = pref25 + [5, 0, 1]
    mb25 = mk_merged_points(pref25)
    mb28 = mk_merged_points(full28)
    fs25 = scan_local_fractals(mb25)
    fs28 = scan_local_fractals(mb28)
    log_and_print(buf, f"  len(pref25)={len(pref25)}, len(fs25)={len(fs25)}, centers={[(f.center, f.kind, f.extreme) for f in fs25]}")
    log_and_print(buf, f"  len(full28)={len(full28)}, len(fs28)={len(fs28)}, centers={[(f.center, f.kind, f.extreme) for f in fs28]}")
    for r in SIX_RULES:
        for tie in ("preferEarlier", "preferLater"):
            p25 = pen_pivots(r, mb25, tie)
            pens25 = parse_pens(r, mb25, tie)
            p28 = pen_pivots(r, mb28, tie)
            pens28 = parse_pens(r, mb28, tie)
            log_and_print(
                buf,
                f"  rule={r} tie={tie}: pref25 pivots={[f.center for f in p25]} ({len(pens25)} pens), full28 pivots={[f.center for f in p28]} ({len(pens28)} pens)",
            )
    # Enumerate ALL 2^11 sublists of fs28 for all 6 rules
    for r in SIX_RULES:
        valids = []
        for mask in range(1 << len(fs28)):
            sub = [fs28[j] for j in range(len(fs28)) if (mask >> j) & 1]
            if valid_pen_decomp(r, mb28, sub):
                valids.append([f.center for f in sub])
        log_and_print(buf, f"  All ValidPenDecomp on full28 for {r}: {valids}")


def exp_e_optional_edge_witness(buf):
    log_and_print(buf, "\n=== EXP E: Check optional witness [1,0,1,0,2,0] ===")
    seq = [1, 0, 1, 0, 2, 0]
    mb = mk_merged_points(seq)
    fs = scan_local_fractals(mb)
    log_and_print(buf, f"  seq={seq}, inclusion_free={is_inclusion_free(mb)}")
    for idx, f in enumerate(fs):
        edge_val = f.range.lo if f.kind == "top" else f.range.hi
        log_and_print(buf, f"  fs[{idx}]: first={f.first}, center={f.center}, kind={f.kind}, extreme={f.extreme}, range=({f.range.lo},{f.range.hi}), fractalEdge={edge_val}")
    for r in SIX_RULES:
        for tie in ("preferEarlier", "preferLater"):
            pens = parse_pens(r, mb, tie)
            pivs = [f.center for f in pen_pivots(r, mb, tie)]
            log_and_print(buf, f"  rule={r} tie={tie}: pivs={pivs}, pens={len(pens)}")
            assert len(pens) == 0


def main():
    buf = []
    exp_a_refute_original(buf)
    exp_b_verify_replacement_and_large_rules(buf)
    exp_c_price_cardinality(buf)
    exp_d_erasure_witness_audit(buf)
    exp_e_optional_edge_witness(buf)
    (LOG_DIR / "exp_rev_fm32.log").write_text("\n".join(buf) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
