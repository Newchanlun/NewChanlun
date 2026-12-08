#!/usr/bin/env python3
"""
补充独立穷举与边界验证：
1. 4 价位 {0,1,2,3} 严格交替折线（长 0..10）全量穷举，覆盖全部 8 组 CarryNineParams 的 CarryBounded、升级分流与途径二。
2. 构造并验证严格交替但非共端（AltSeq 非 Zigzag）上 F 档与 T 档的分离反例（证明 Zigzag 的共端条件不可省）。
3. 检验在线扫描器 F 档与 T 档在 Zigzag（含退化段）与一般段列上的行为。
4. 检验 Fm22Stmts.lean 与 Fm22Witnesses.lean 的禁用构造与命名冲突。
"""

import json
import re
import time
from pathlib import Path
from cex_search import (
    ALL_PARAMS, DEFAULT_PARAMS, Seg, CarryNineParams,
    poly_segs, is_zigzag, first_break_or_expand, first_online_break_or_expand,
    rhs_offline_dep, rhs_online_dep, early_timing_pullback, check_etp_conclusion,
    rule_ends, block_ext_within, carry_class, check_upgrade_cases, ext_run, window_opt,
)

LOGS = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm22/logs")
IN = Path("/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm22/inputs")
if not IN.exists():
    IN = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm22/inputs")


def main():
    t0 = time.time()
    out = {}

    # 1. Exhaustive alternating polylines on {0,1,2,3}, len 0..10
    alt4_paths = 0
    alt4_cb_checks = 0
    alt4_cb_cex = 0
    alt4_upg_hits = 0
    alt4_upg_nine = 0
    alt4_upg_pb = 0
    alt4_upg_both = 0
    alt4_upg_cex = 0
    alt4_etp_hits = 0
    alt4_etp_cex = 0
    alt4_s3_cex = 0
    alt4_s4_cex = 0
    alt4_s5_cex = 0
    alt4_on_ft_cex = 0
    alt4_max_ext = {p: 0 for p in ALL_PARAMS}
    alt4_max_len = {p: 0 for p in ALL_PARAMS}

    def dfs4(pts, last_dir, max_segs):
        nonlocal alt4_paths, alt4_cb_checks, alt4_cb_cex
        nonlocal alt4_upg_hits, alt4_upg_nine, alt4_upg_pb, alt4_upg_both, alt4_upg_cex
        nonlocal alt4_etp_hits, alt4_etp_cex, alt4_s3_cex, alt4_s4_cex, alt4_s5_cex, alt4_on_ft_cex
        L = len(pts) - 1
        xs = poly_segs(pts)
        alt4_paths += 1

        # Scanner checks at seed 0 and 1
        for seed in (0, 1):
            ft = first_break_or_expand(xs, seed, True)
            ff = first_break_or_expand(xs, seed, False)
            r3 = rhs_offline_dep(xs, seed)
            ot = first_online_break_or_expand(xs, seed, True)
            of = first_online_break_or_expand(xs, seed, False)
            r4 = rhs_online_dep(xs, seed)
            if ft != r3:
                alt4_s3_cex += 1
            if ot != r4:
                alt4_s4_cex += 1
            if ff != ft:
                alt4_s5_cex += 1
            if of != ot:
                alt4_on_ft_cex += 1

        if L >= 7:
            for seed in (0, 1):
                for j in range(seed + 7, L + 2):
                    if early_timing_pullback(xs, seed, j):
                        alt4_etp_hits += 1
                        if not check_etp_conclusion(xs, seed, j):
                            alt4_etp_cex += 1

        # CarryBounded and upgrade cases on all 8 params at i=0
        for p in ALL_PARAMS:
            alt4_cb_checks += 1
            ends = rule_ends(p, xs, 0)
            for j, sc in ends:
                blk = xs[0:j]
                if not (3 <= j and block_ext_within(p.carry_bound, blk)):
                    alt4_cb_cex += 1
                me = max((ext_run(blk, s) for s in range(len(blk))), default=0)
                if me > alt4_max_ext[p]:
                    alt4_max_ext[p] = me
                if len(blk) > alt4_max_len[p]:
                    alt4_max_len[p] = len(blk)
                if carry_class(p, xs, 0, j) == 1:
                    alt4_upg_hits += 1
                    ok, kind = check_upgrade_cases(p, xs, 0, j)
                    if not ok:
                        alt4_upg_cex += 1
                    if kind == "nine":
                        alt4_upg_nine += 1
                    elif kind == "pullback":
                        alt4_upg_pb += 1
                    elif kind == "both":
                        alt4_upg_both += 1

        if L < max_segs:
            last = pts[-1]
            for nxt in range(4):
                if nxt == last:
                    continue
                nd = "up" if last < nxt else "down"
                if last_dir is not None and nd == last_dir:
                    continue
                pts.append(nxt)
                dfs4(pts, nd, max_segs)
                pts.pop()

    for p0 in range(4):
        dfs4([p0], None, 10)

    out["alt_poly_4val_len0_10_all8params"] = {
        "paths": alt4_paths,
        "cb_checks": alt4_cb_checks,
        "cb_cex": alt4_cb_cex,
        "upg_hits": alt4_upg_hits,
        "upg_nine": alt4_upg_nine,
        "upg_pullback": alt4_upg_pb,
        "upg_both": alt4_upg_both,
        "upg_cex": alt4_upg_cex,
        "etp_hits": alt4_etp_hits,
        "etp_cex": alt4_etp_cex,
        "s3_cex": alt4_s3_cex,
        "s4_cex": alt4_s4_cex,
        "s5_cex": alt4_s5_cex,
        "online_f_vs_t_on_zigzag_cex": alt4_on_ft_cex,
        "max_ext_per_param": {str(k): v for k, v in alt4_max_ext.items()},
        "max_blklen_per_param": {str(k): v for k, v in alt4_max_len.items()},
    }

    # 2. AltSeq (strictly alternating, NOT joined) counterexample for F vs T
    alt_nonjoined = [
        Seg("up", 2, 4, 0, 1, 2, 4),
        Seg("down", 2, 3, 1, 2, 3, 2),
        Seg("up", 2, 3, 2, 3, 2, 3),
        Seg("down", 2, 3, 3, 4, 3, 2),
        Seg("up", 4, 5, 4, 5, 4, 5),      # gap up, zigStart=4 != 2=prev.zigEnd
        Seg("down", 3, 5, 5, 6, 5, 3),    # touches core [2,3] at 3 -> NOT leavesUp -> third=false!
        Seg("up", 4, 5, 6, 7, 4, 5),
        Seg("down", 4, 5, 7, 8, 5, 4),
    ]
    is_alt = all(a.dir != b.dir for a, b in zip(alt_nonjoined, alt_nonjoined[1:]))
    out["alt_nonjoined_F_vs_T_sep"] = {
        "strictly_alternating": is_alt,
        "is_zigzag": is_zigzag(alt_nonjoined),
        "offline_true": first_break_or_expand(alt_nonjoined, 0, True),
        "offline_false": first_break_or_expand(alt_nonjoined, 0, False),
        "online_true": first_online_break_or_expand(alt_nonjoined, 0, True),
        "online_false": first_online_break_or_expand(alt_nonjoined, 0, False),
    }

    # 3. Static audit of banned constructs in Fm22Stmts.lean and Fm22Witnesses.lean
    banned = ["native_decide", "axiom ", "unsafe ", "implemented_by", "set_option", "#eval", "extern ", "partial "]
    static = {}
    for fn in ("Fm22Stmts.lean", "Fm22Witnesses.lean"):
        txt = (IN / fn).read_text()
        hits = {b.strip(): len(re.findall(re.escape(b), txt)) for b in banned}
        sorry_cnt = len(re.findall(r"\bsorry\b", txt))
        static[fn] = {"banned_hits": hits, "sorry_tokens": sorry_cnt}
    out["static_audit"] = static

    out["elapsed_sec"] = round(time.time() - t0, 2)
    (LOGS / "cex_extra_summary.json").write_text(json.dumps(out, indent=2, ensure_ascii=False))
    print(json.dumps(out, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
