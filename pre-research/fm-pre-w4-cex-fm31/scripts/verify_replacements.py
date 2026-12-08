#!/usr/bin/env python3
"""Exhaustively verify the replacement & addition readings for FM-31 (#2650)."""

from __future__ import annotations
from itertools import product
import json
import sys

sys.path.insert(0, "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/scripts")
import cex_verify as cv


def verify_merged_count_up_to(n: int, max_len: int, garbage: bool) -> dict:
    bars = cv.all_bars(n)
    if not garbage:
        mbars = [cv.singleton(b, 0) for b in bars]
    else:
        mbars = [
            cv.MergedBar(b, cv.Span(50 + idx, 50 + idx + (idx % 3)), 99 - idx, 200 + idx)
            for idx, b in enumerate(bars)
        ]
    stats = {k: {"checks": 0, "violations": 0} for k in (0, 1)}
    total = 0
    for length in range(max_len + 1):
        for seq in product(mbars, repeat=length):
            total += 1
            prefs = [cv.scan_local_fractals(seq[:L]) for L in range(length + 1)]
            full = prefs[length]
            for k in (0, 1):
                for i in range(length - k):
                    pf = prefs[i + k + 1]
                    vp = sum(1 for f in pf if f.center <= i)
                    vf = sum(1 for f in full if f.center <= i)
                    stats[k]["checks"] += 1
                    if vp != vf:
                        stats[k]["violations"] += 1
    return {"n": n, "max_len": max_len, "garbage": garbage, "histories": total, "stats": stats}


def verify_raw_count_up_to_end(n: int, max_len: int, policy: str) -> dict:
    bars = cv.all_bars(n)
    stats_center = {k: {"checks": 0, "violations": 0} for k in (0, 1)}
    stats_right_drop = {k: {"checks": 0, "violations": 0} for k in (0, 1)}
    total = 0
    for length in range(max_len + 1):
        for seq in product(bars, repeat=length):
            total += 1
            norm_p = [cv.kline_normalize(policy, seq[:L]) for L in range(length + 1)]
            fs_p = [cv.scan_local_fractals(norm_p[L]) for L in range(length + 1)]
            fsd_p = [cv.scan_local_fractals(norm_p[L][:-1]) for L in range(length + 1)]
            full = fs_p[length]
            full_d = fsd_p[length]
            for k in (0, 1):
                for i in range(length - k):
                    pf = fs_p[i + k + 1]
                    vp = sum(1 for f in pf if f.middle.source.last <= i)
                    vf = sum(1 for f in full if f.middle.source.last <= i)
                    stats_center[k]["checks"] += 1
                    if vp != vf:
                        stats_center[k]["violations"] += 1

                    pfd = fsd_p[i + k + 1]
                    vpd = sum(1 for f in pfd if f.right.source.last <= i)
                    vfd = sum(1 for f in full_d if f.right.source.last <= i)
                    stats_right_drop[k]["checks"] += 1
                    if vpd != vfd:
                        stats_right_drop[k]["violations"] += 1
    return {
        "n": n,
        "max_len": max_len,
        "policy": policy,
        "histories": total,
        "center_end_countUpTo": stats_center,
        "right_end_dropLast_countUpTo": stats_right_drop,
    }


def main() -> None:
    res = {
        "merged_fin1_len6": verify_merged_count_up_to(1, 6, False),
        "merged_fin2_len7_garbage": verify_merged_count_up_to(2, 7, True),
        "merged_fin3_len6_garbage": verify_merged_count_up_to(3, 6, True),
        "raw_fin1_len6_up": verify_raw_count_up_to_end(1, 6, "up"),
        "raw_fin1_len6_down": verify_raw_count_up_to_end(1, 6, "down"),
        "raw_fin2_len7_up": verify_raw_count_up_to_end(2, 7, "up"),
        "raw_fin2_len7_down": verify_raw_count_up_to_end(2, 7, "down"),
        "raw_fin3_len6_up": verify_raw_count_up_to_end(3, 6, "up"),
        "raw_fin3_len6_down": verify_raw_count_up_to_end(3, 6, "down"),
    }
    out_path = "/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/logs/verify_replacements.json"
    with open(out_path, "w", encoding="utf-8") as fp:
        json.dump(res, fp, indent=2, ensure_ascii=False)
    print(json.dumps(res, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
