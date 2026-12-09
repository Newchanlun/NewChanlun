#!/usr/bin/env python3
import sys, random
sys.path.insert(0, "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm33/scripts")
from explore_fm33 import pens_from_vertices, at_time_main, valid_seg_chunk, edit_confirm_once

def trace_cidx(orig, start=0):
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

rng = random.Random(2026)
shown = 0
for _ in range(8000):
    L = rng.randint(8, 22)
    verts = [rng.randint(0, 7)]
    up = True; ok = True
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
    full = trace_cidx(pens, 0)
    for i in range(len(pens)):
        pref = pens[:i+1]
        pf = trace_cidx(pref, 0)
        r1 = [x for x in pf if x[3] == i]
        r2 = [x for x in full if x[3] == i]
        c1 = sum(1 for x in pf if x[3] <= i)
        c2 = sum(1 for x in full if x[3] <= i)
        if r1 != r2 or c1 != c2:
            print(f"L={L} verts={verts} i={i}")
            print(f"  pref({i+1}) trace: {pf}")
            print(f"  full({L})   trace: {full}")
            shown += 1
            if shown >= 5: sys.exit(0)
