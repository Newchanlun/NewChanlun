#!/usr/bin/env python3
"""Independently verify the three observation rules on zigzag len 5..7 from our generated tables."""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import check_semantics as cs

WORK_DIR = Path("/var/tmp/fm-pre-2634-verify-2663/semantics")


def z_zone(z):
    _i, _j, zd, zg, cover = z
    dir0 = cover[0].dir
    zsegs = [s for s in cover if s.dir == dir0]
    h_lo = min(zd, *(s.lo for s in zsegs))
    h_hi = max(zg, *(s.hi for s in zsegs))
    return (zd, zg), (h_lo, h_hi)


def rel_pos(za, zb):
    (ac_lo, ac_hi), (ah_lo, ah_hi) = z_zone(za)
    (bc_lo, bc_hi), (bh_lo, bh_hi) = z_zone(zb)
    if ah_hi < bh_lo:
        return "separatedUp"
    if bh_hi < ah_lo:
        return "separatedDown"
    if ac_hi < bc_lo:
        return "expansionUp"
    if bc_hi < ac_lo:
        return "expansionDown"
    return "coresOverlap"


def main():
    stats = {
        "r1": {"ce": 0, "sup": {}},  # !ExpansionDown+0 -> !Break4Down+0  (equiv Break4Down+0 -> ExpansionDown+0)
        "r2": {"ce": 0, "sup": {}},  # Break5Down+0 -> !CoresOverlap+0
        "r3": {"ce": 0, "sup": {}},  # !Up+0 -> !Break4Down+0  (equiv Break4Down+0 -> Up+0)
    }
    b4d_rel_hist = {}
    b5d_rel_hist = {}

    for n in (5, 6, 7):
        lines = (WORK_DIR / f"table_len{n}.jsonl").read_text(encoding="utf-8").splitlines()[1:]
        for k in stats:
            stats[k]["sup"][n] = 0
        for line in lines:
            key = json.loads(line)["key"]
            segs = cs.build_segs(key)
            # Rule 3: span [0, 5]
            for i in range(n - 5 + 1):
                up0 = segs[i].dir == "up"
                b4d = cs.eval_model_a("Break4Down+0", segs, i)
                if not up0:
                    if b4d:
                        stats["r3"]["ce"] += 1
                    else:
                        stats["r3"]["sup"][n] += 1
            # Rules 1 & 2: span [0, 6]
            if n >= 6:
                for i in range(n - 6 + 1):
                    za = cs.window_center(segs, i, i + 3)
                    zb = cs.window_center(segs, i + 3, i + 6)
                    rp = rel_pos(za, zb) if (za is not None and zb is not None) else None
                    exp_down = rp == "expansionDown"
                    cores_ov = rp == "coresOverlap"
                    b4d = cs.eval_model_a("Break4Down+0", segs, i)
                    b5d = cs.eval_model_a("Break5Down+0", segs, i)
                    if b4d:
                        b4d_rel_hist[rp] = b4d_rel_hist.get(rp, 0) + 1
                    if b5d:
                        b5d_rel_hist[rp] = b5d_rel_hist.get(rp, 0) + 1
                    if not exp_down:
                        if b4d:
                            stats["r1"]["ce"] += 1
                        else:
                            stats["r1"]["sup"][n] += 1
                    if b5d:
                        if cores_ov:
                            stats["r2"]["ce"] += 1
                        else:
                            stats["r2"]["sup"][n] += 1

    print("Rule 1 (!ExpansionDown+0 -> !Break4Down+0):", stats["r1"])
    print("Rule 2 (Break5Down+0 -> !CoresOverlap+0):", stats["r2"])
    print("Rule 3 (!Up+0 -> !Break4Down+0):", stats["r3"])
    print("When Break4Down+0 holds (span 6), relPos(win[i,i+3], win[i+3,i+6]) distribution:", b4d_rel_hist)
    print("When Break5Down+0 holds (span 6), relPos(win[i,i+3], win[i+3,i+6]) distribution:", b5d_rel_hist)


if __name__ == "__main__":
    main()
