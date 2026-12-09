#!/usr/bin/env python3
"""
Exhaustively test FM-33 Item 7:
1) On valid pen chains (linked + bidirectional geometry), define `traceMainWithConfirmIdx`:
   each confirmed segment carries its global confirmation pen index `confirmGlobalIdx = pos(n + k)`.
   Test whether:
   - confirmGlobalIdx is strictly increasing across confirmed segments;
   - reading confirmed segment at confirmGlobalIdx == i has DelayedCausal k=0 (ZERO counterexamples!);
   - counting confirmed segments with confirmGlobalIdx <= i has DelayedCausal k=0 (ZERO counterexamples!);
2) Check non-main cfg = (anyThreePens, eachTurningPoint) rewrite behavior on valid pen chains.
3) Check pen-level reading by segment end pen `s.penSpan.last` or reading open segment (delay unbounded).
"""
import sys, random
sys.path.insert(0, "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm33/scripts")
from explore_fm33 import (
    Pen, pens_from_vertices, at_time_main, valid_seg_chunk, edit_confirm_once,
    segment_trace_nonmain, gen_alt_chains
)

def trace_main_confirmed_with_cidx(orig, start=0):
    """Returns list of (s0, e0, endedBy, confirmGlobalIdx) for confirmed segments only."""
    remaining = orig[start:]
    pos = lambda v: start + v
    out = []
    rest = remaining
    fuel = len(remaining)
    while fuel > 0:
        fuel -= 1
        win = None
        for pref_len in range(len(rest) + 1):
            w = at_time_main(rest[:pref_len])
            if w is not None:
                win = w
                break
        if win is None:
            break
        n, r, k, head, extra = win
        s0, e0 = pos(0), pos(n)
        cidx = pos(n + k)
        if valid_seg_chunk(orig[s0:e0]):
            out.append((s0, e0, r, cidx))
        tail = [head] + rest[n + 1 + extra:]
        if r == 'noGap':
            qs, h = edit_confirm_once(k - extra, tail)
        else:
            qs, h = tail, 0
        old_pos = pos
        pos = (lambda op, n, extra, k, h: lambda v: op(n + v + (extra if v > 0 else 0) + (h if v > k - extra else 0)))(old_pos, n, extra, k, h)
        rest = qs
    return out

def read_at_cidx(pens, start, i):
    for row in trace_main_confirmed_with_cidx(pens, start):
        if row[3] == i:
            return row
    return None

def count_upto_cidx(pens, start, i):
    return sum(1 for row in trace_main_confirmed_with_cidx(pens, start) if row[3] <= i)

print("=== 1. Testing DelayedCausal k=0 for confirmGlobalIdx on valid pen chains ===")
checked = 0
fail_at = 0
fail_cnt = 0
fail_mono = 0
fail_ex = None

# Exhaustive on grid 0..4, lengths 6..9
for L in range(6, 10):
    for verts in gen_alt_chains(4, L, True):
        pens = pens_from_vertices(verts)
        full = trace_main_confirmed_with_cidx(pens, 0)
        # check strict mono of cidx
        for a, b in zip(full, full[1:]):
            if not (a[3] < b[3]):
                fail_mono += 1
                if fail_ex is None: fail_ex = ('mono', verts, full)
        for i in range(len(pens)):
            checked += 1
            pref = pens[:i+1]
            if read_at_cidx(pref, 0, i) != read_at_cidx(pens, 0, i):
                fail_at += 1
                if fail_ex is None: fail_ex = ('at', verts, i, read_at_cidx(pref, 0, i), read_at_cidx(pens, 0, i))
            if count_upto_cidx(pref, 0, i) != count_upto_cidx(pens, 0, i):
                fail_cnt += 1
                if fail_ex is None: fail_ex = ('cnt', verts, i, count_upto_cidx(pref, 0, i), count_upto_cidx(pens, 0, i))

# Random longer chains up to 24 pens, grid 0..7
rng = random.Random(2026)
for _ in range(8000):
    L = rng.randint(8, 22)
    verts = [rng.randint(0, 7)]
    up = True
    ok = True
    for _j in range(L):
        if up:
            if verts[-1] >= 7: ok = False; break
            verts.append(rng.randint(verts[-1]+1, 7))
        else:
            if verts[-1] <= 0: ok = False; break
            verts.append(rng.randint(0, verts[-1]-1))
        up = not up
    if not ok: continue
    pens = pens_from_vertices(verts)
    full = trace_main_confirmed_with_cidx(pens, 0)
    for a, b in zip(full, full[1:]):
        if not (a[3] < b[3]):
            fail_mono += 1
            if fail_ex is None: fail_ex = ('mono', verts, full)
    # test at all cidx and some random i
    test_is = set(r[3] for r in full) | {min(len(pens)-1, r[3]-1) for r in full if r[3] > 0} | {len(pens)//2}
    for i in test_is:
        checked += 1
        pref = pens[:i+1]
        if read_at_cidx(pref, 0, i) != read_at_cidx(pens, 0, i):
            fail_at += 1
            if fail_ex is None: fail_ex = ('at', verts, i, read_at_cidx(pref, 0, i), read_at_cidx(pens, 0, i))
        if count_upto_cidx(pref, 0, i) != count_upto_cidx(pens, 0, i):
            fail_cnt += 1
            if fail_ex is None: fail_ex = ('cnt', verts, i, count_upto_cidx(pref, 0, i), count_upto_cidx(pens, 0, i))

print(f"  checked_pairs={checked}, fail_mono={fail_mono}, fail_at={fail_at}, fail_cnt={fail_cnt}")
if fail_ex:
    print(f"  FIRST FAILURE: {fail_ex}")

print("\n=== 2. Testing non-main (anyThreePens, eachTurningPoint) confirmed rewrite on valid pen chains ===")
rewrites = 0
ex_rw = None
for _ in range(10000):
    L = rng.randint(8, 16)
    verts = [rng.randint(0, 6)]
    up = True
    ok = True
    for _j in range(L):
        if up:
            if verts[-1] >= 6: ok = False; break
            verts.append(rng.randint(verts[-1]+1, 6))
        else:
            if verts[-1] <= 0: ok = False; break
            verts.append(rng.randint(0, verts[-1]-1))
        up = not up
    if not ok: continue
    pens = pens_from_vertices(verts)
    c_full = [s for s in segment_trace_nonmain('any_each', pens, 0) if s[2] is not None]
    for k in range(6, L):
        c_pref = [s for s in segment_trace_nonmain('any_each', pens[:k], 0) if s[2] is not None]
        if c_full[:len(c_pref)] != c_pref:
            rewrites += 1
            if ex_rw is None or len(verts) < len(ex_rw[0]):
                ex_rw = (verts, k, c_pref, c_full)
print(f"  anyThreePens+eachTurningPoint rewrites={rewrites}, shortest={ex_rw}")
