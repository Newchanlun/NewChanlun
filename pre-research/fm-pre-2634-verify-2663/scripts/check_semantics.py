#!/usr/bin/env python3
"""Criterion 4: Independent semantic check vs Lean evaluation (sm.py table) on zigzag lengths 4..7."""
import json
import os
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

REPO = Path("/var/tmp/fm-pre-2634-verify-2663/repo")
LOCAL_JSON = REPO / "formal_lab" / "tools" / "smallmodel" / "local.json"
OUT_DIR = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2634-verify-2663")
WORK_DIR = Path("/var/tmp/fm-pre-2634-verify-2663/semantics")
WORK_DIR.mkdir(parents=True, exist_ok=True)


# ---------- Independent pure-Python Model A: directly following Center.lean ----------
class Seg:
    __slots__ = ("dir", "lo", "hi", "entry", "exit")

    def __init__(self, p0, p1):
        assert p0 != p1
        self.entry = p0
        self.exit = p1
        if p0 < p1:
            self.dir = "up"
            self.lo, self.hi = p0, p1
        else:
            self.dir = "down"
            self.lo, self.hi = p1, p0


def build_segs(prices):
    segs = [Seg(prices[k], prices[k + 1]) for k in range(len(prices) - 1)]
    for k in range(len(segs) - 1):
        assert segs[k].dir != segs[k + 1].dir
        assert segs[k].exit == segs[k + 1].entry
    return segs


def overlaps(a_lo, a_hi, b_lo, b_hi):
    return max(a_lo, b_lo) <= min(a_hi, b_hi)


def seed_bounds(a, b, c):
    return max(a.lo, b.lo, c.lo), min(a.hi, b.hi, c.hi)


def window_center(ys, i, j):
    if j > len(ys) or j < i + 3:
        return None
    sub = ys[i:j]
    a, b, c = sub[0], sub[1], sub[2]
    zd, zg = seed_bounds(a, b, c)
    if zd > zg:
        return None
    for s in sub[3:]:
        if not overlaps(zd, zg, s.lo, s.hi):
            return None
    return (i, j, zd, zg, sub)


def ext_run(ys, start):
    if start + 3 > len(ys):
        return 0
    a, b, c = ys[start], ys[start + 1], ys[start + 2]
    zd, zg = seed_bounds(a, b, c)
    if zd > zg:
        return 0
    count = 3
    for s in ys[start + 3 :]:
        if overlaps(zd, zg, s.lo, s.hi):
            count += 1
        else:
            break
    return count


def leaves_up(zg, s):
    return zg < s.lo


def leaves_down(zd, s):
    return s.hi < zd


def third_shape_at(z, d, ys, k):
    z_start, z_stop, zd, zg, cover = z
    if ys[z_start:z_stop] != cover:
        return False
    if k < 0 or k + 1 >= len(ys):
        return False
    leave, back = ys[k], ys[k + 1]
    if d == "up":
        pos_ok = (k + 1 == z_stop) or (k == z_stop and leaves_up(zg, leave))
        ev_ok = (zg < leave.hi) and (back.dir == "down") and leaves_up(zg, back)
        return pos_ok and ev_ok
    else:
        pos_ok = (k + 1 == z_stop) or (k == z_stop and leaves_down(zd, leave))
        ev_ok = (leave.lo < zd) and (back.dir == "up") and leaves_down(zd, back)
        return pos_ok and ev_ok


def departure_index(z, d, ys):
    z_start, z_stop, _, _, _ = z
    cands = [z_stop - 1, z_stop]
    first_shape = None
    for k in cands:
        if third_shape_at(z, d, ys, k):
            first_shape = k
            break
    for k in cands:
        if (z_start + 3 <= k) and (first_shape == k):
            return k
    return None


def eval_model_a(prop_id, segs, i):
    d = "up" if prop_id.endswith("Up+0") else "down"
    if prop_id.startswith("Break3"):
        ys = segs[: i + 4]
        z = window_center(ys, i, i + 3)
    elif prop_id.startswith("Break4"):
        ys = segs[: i + 5]
        z = window_center(ys, i, i + 4)
    elif prop_id.startswith("Break5"):
        ys = segs[: i + 6]
        z = window_center(ys, i, i + 5)
    elif prop_id.startswith("BreakW7"):
        ys = segs[: i + 7]
        z = window_center(ys, i, i + ext_run(ys, i))
    else:
        raise ValueError(prop_id)
    if z is None:
        return False
    return departure_index(z, d, ys) is not None


# ---------- Independent pure-Python Model B: directly from note & prices ----------
def eval_model_b_from_prices(prop_id, prices, i):
    """Direct price-level calculation from the verbal `note` without calling Center helpers."""
    def seg_lohi_dir(k):
        p0, p1 = prices[k], prices[k + 1]
        if p0 < p1:
            return p0, p1, "up"
        return p1, p0, "down"

    d = "up" if prop_id.endswith("Up+0") else "down"

    if prop_id.startswith("Break3"):
        # First 3 segments form a center, and formal 3rd event (leave >= i+3, back >= i+4) within first 4 segments [i, i+4).
        # Impossible: leave >= i+3 needs back >= i+4 which is outside [i, i+4).
        return False

    if prop_id.startswith("Break4") or prop_id.startswith("Break5"):
        m = 4 if prop_id.startswith("Break4") else 5
        if i + m + 1 > len(prices) - 1:
            return False
        s0, s1, s2 = seg_lohi_dir(i), seg_lohi_dir(i + 1), seg_lohi_dir(i + 2)
        zd = max(s0[0], s1[0], s2[0])
        zg = min(s0[1], s1[1], s2[1])
        if zd > zg:
            return False
        for k in range(i + 3, i + m):
            lo, hi, _ = seg_lohi_dir(k)
            if max(zd, lo) > min(zg, hi):
                return False
        leave_lo, leave_hi, _ = seg_lohi_dir(i + m - 1)
        back_lo, back_hi, back_dir = seg_lohi_dir(i + m)
        if d == "up":
            return (zg < leave_hi) and (back_dir == "down") and (zg < back_lo)
        else:
            return (leave_lo < zd) and (back_dir == "up") and (back_hi < zd)

    if prop_id.startswith("BreakW7"):
        if i + 7 > len(prices) - 1:
            return False
        s0, s1, s2 = seg_lohi_dir(i), seg_lohi_dir(i + 1), seg_lohi_dir(i + 2)
        zd = max(s0[0], s1[0], s2[0])
        zg = min(s0[1], s1[1], s2[1])
        if zd > zg:
            return False
        m = 3
        for k in range(i + 3, i + 7):
            lo, hi, _ = seg_lohi_dir(k)
            if max(zd, lo) <= min(zg, hi):
                m += 1
            else:
                break
        if m <= 3 or m >= 7:
            return False
        leave_lo, leave_hi, _ = seg_lohi_dir(i + m - 1)
        back_lo, back_hi, back_dir = seg_lohi_dir(i + m)
        if d == "up":
            return (zg < leave_hi) and (back_dir == "down") and (zg < back_lo)
        else:
            return (leave_lo < zd) and (back_dir == "up") and (back_hi < zd)

    raise ValueError(prop_id)


def run_sm_table(n, new_rows):
    vocab = []
    col_meta = []
    for r in new_rows:
        hi = r["span"][1]
        if hi > n:
            continue
        m = re.fullmatch(r"\s*fun\s+xs\s+i\s*=>\s*decide\s*\((.+)\)\s*", r["lean"], re.S)
        assert m
        prop_body = m[1]
        for i in range(n - hi + 1):
            col_id = f"{r['id']}@{i}"
            lean_expr = (
                f"fun xs => let i := {i}; "
                f"letI : Decidable ({prop_body}) := (by split <;> infer_instance); "
                f"decide ({prop_body})"
            )
            vocab.append({
                "id": col_id,
                "lean": lean_expr,
                "type": "bool",
                "backed_by": r["backed_by"],
                "note": r["note"],
            })
            col_meta.append((r["id"], i, hi))
    vocab_path = WORK_DIR / f"vocab_len{n}.json"
    out_path = WORK_DIR / f"table_len{n}.jsonl"
    vocab_path.write_text(json.dumps(vocab, ensure_ascii=False, indent=2), encoding="utf-8")

    cmd = (
        f"cd {REPO} && source scripts/fm_env.sh && "
        f"LEAN_NUM_THREADS=4 python3 -I formal_lab/tools/sm.py table "
        f"--space zigzag --len {n} --vocab {vocab_path} --out {out_path}"
    )
    res = subprocess.run(["bash", "-lc", cmd], capture_output=True, text=True)
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr, file=sys.stderr)
        raise RuntimeError(f"sm.py table failed for len={n} with code {res.returncode}")
    return out_path, col_meta


def main():
    rows = json.loads(LOCAL_JSON.read_text(encoding="utf-8"))
    new_rows = rows[78:]
    assert len(new_rows) == 8

    dual_pairs = [
        ("Break3Up+0", "Break3Down+0"),
        ("Break4Up+0", "Break4Down+0"),
        ("Break5Up+0", "Break5Down+0"),
        ("BreakW7Up+0", "BreakW7Down+0"),
    ]

    support_by_prop_len = defaultdict(lambda: defaultdict(int))
    total_by_prop_len = defaultdict(lambda: defaultdict(int))
    gap_depart_hits = 0
    gap_depart_leaves_only_hits = 0

    for n in range(4, 8):
        out_path, col_meta = run_sm_table(n, new_rows)
        lines = out_path.read_text(encoding="utf-8").splitlines()
        header = json.loads(lines[0])
        assert header["length"] == n
        assert header["exhaustive"] is True
        assert all(c["backed"] is True for c in header["columns"]), "Some column backed=False!"

        # Store values per key for mirror duality check
        table_map = {}
        mismatches_a = 0
        mismatches_b = 0
        row_count = 0

        for line in lines[1:]:
            rec = json.loads(line)
            key = tuple(rec["key"])
            vals = rec["v"]
            assert len(vals) == len(col_meta)
            row_count += 1
            segs = build_segs(key)

            # Check gap-departure (k = z.stop) on full untruncated zigzag for every valid center window
            for start in range(n - 2):
                m_ext = ext_run(segs, start)
                if m_ext >= 3:
                    for stop in range(start + 3, start + m_ext + 1):
                        z = window_center(segs, start, stop)
                        assert z is not None
                        for d in ("up", "down"):
                            if third_shape_at(z, d, segs, stop):
                                gap_depart_hits += 1
                            if stop < len(segs):
                                _, _, zd, zg, _ = z
                                if (d == "up" and leaves_up(zg, segs[stop])) or (d == "down" and leaves_down(zd, segs[stop])):
                                    gap_depart_leaves_only_hits += 1

            row_dict = {}
            for (prop_id, i, _hi), lean_val in zip(col_meta, vals):
                val_a = eval_model_a(prop_id, segs, i)
                val_b = eval_model_b_from_prices(prop_id, key, i)
                if lean_val != val_a:
                    mismatches_a += 1
                    print(f"MISMATCH_A len={n} key={key} prop={prop_id} i={i}: lean={lean_val} A={val_a}")
                if lean_val != val_b:
                    mismatches_b += 1
                    print(f"MISMATCH_B len={n} key={key} prop={prop_id} i={i}: lean={lean_val} B={val_b}")
                total_by_prop_len[prop_id][n] += 1
                if lean_val:
                    support_by_prop_len[prop_id][n] += 1
                row_dict[(prop_id, i)] = lean_val
            table_map[key] = row_dict

        assert row_count == header["row_count"]
        assert mismatches_a == 0, f"mismatches_a={mismatches_a} at len={n}"
        assert mismatches_b == 0, f"mismatches_b={mismatches_b} at len={n}"

        # Mirror duality check on ALL order types at length n
        dual_checks = 0
        dual_mismatches = 0
        for key, row_dict in table_map.items():
            max_p = max(key)
            mirror_key = tuple(max_p - p for p in key)
            assert mirror_key in table_map, f"Mirror key missing: {mirror_key}"
            mirror_dict = table_map[mirror_key]
            for up_id, down_id in dual_pairs:
                for (pid, i), v_up in row_dict.items():
                    if pid == up_id:
                        v_mirror_down = mirror_dict[(down_id, i)]
                        dual_checks += 1
                        if v_up != v_mirror_down:
                            dual_mismatches += 1
                            print(f"DUAL_MISMATCH len={n} key={key} mirror={mirror_key} {up_id}@{i}: {v_up} vs {v_mirror_down}")
        assert dual_mismatches == 0, f"dual_mismatches={dual_mismatches} at len={n}"
        print(f"len={n}: rows={row_count} cols={len(col_meta)} mismatches_A=0 mismatches_B=0 dual_checks={dual_checks} dual_mismatches=0")

    print("\n--- Support counts (true / total) across len 4..7 ---")
    for r in new_rows:
        pid = r["id"]
        parts = []
        tot_true = 0
        tot_all = 0
        for n in range(4, 8):
            t = support_by_prop_len[pid][n]
            a = total_by_prop_len[pid][n]
            tot_true += t
            tot_all += a
            if a > 0:
                parts.append(f"len{n}:{t}/{a}")
        print(f"  {pid:14s}: total={tot_true}/{tot_all}  ({', '.join(parts)})")

    # Verify required assertions
    assert sum(support_by_prop_len["Break3Up+0"].values()) == 0
    assert sum(support_by_prop_len["Break3Down+0"].values()) == 0
    for pid in ("Break4Up+0", "Break4Down+0", "Break5Up+0", "Break5Down+0", "BreakW7Up+0", "BreakW7Down+0"):
        assert sum(support_by_prop_len[pid].values()) > 0, f"{pid} has zero support!"

    print(f"\nFull-zigzag gap-departure check (k = z.stop across all centers in len 4..7):")
    print(f"  thirdShapeAt(z, d, segs, z.stop) hits = {gap_depart_hits}")
    print(f"  leaves(core, d, segs[z.stop]) hits (ignoring back.dir) = {gap_depart_leaves_only_hits}")
    print("CRITERION_4_SEMANTICS_OK")


if __name__ == "__main__":
    main()
