#!/usr/bin/env python3
"""
#2634 猜想第三批庚：美式看涨期权 CRR 二叉树数值读数（200 步）
读取 Lean 导出的 15、17 段随机样本事件（保护区、失效时刻、等待确认块型），
在 σ ∈ {0.20, 0.40, 0.60}、剩余期限 T ∈ {30, 90, 180} 交易日（日线，252 交易日/年）、
无风险利率 r ∈ {0.00, 0.04} 下，用 200 步美式 CRR 二叉树计算：
1. 保护区内（S > GG）的 Δ、Ω 分布（分位数 p10/p50/p90 与均值）及相对 GG 参考界的满足率；
2. 失效首次可观察时刻（S_min ≤ GG）的 Δ、Ω 分布及相对 GG 参考界的满足率；
3. 等待确认期间（按 O1 下界 L ∈ {1, 2, 4} 对应 12/24/48 日与 15/30/60 日）的时间价值损失分布。
同时校验无股息美式看涨与欧式看涨的价差（应为 0）。
"""

import json
import math
import statistics
import sys
from collections import defaultdict

TRADING_DAYS_PER_YEAR = 252.0
CRR_STEPS = 200


def crr_american_call(S: float, K: float, T_years: float, sigma: float, r: float, steps: int = CRR_STEPS):
    """
    200 步美式看涨期权 CRR 二叉树定价，同时返回：
    (price_am, delta, omega, theta_per_year, max_am_eu_diff)
    """
    if T_years <= 0.0:
        intr = max(S - K, 0.0)
        delta = 1.0 if S > K else (0.5 if S == K else 0.0)
        omega = (delta * S / intr) if intr > 0.0 else 0.0
        return intr, delta, omega, 0.0, 0.0

    dt = T_years / steps
    u = math.exp(sigma * math.sqrt(dt))
    d = 1.0 / u
    disc = math.exp(-r * dt)
    p = (math.exp(r * dt) - d) / (u - d)
    q = 1.0 - p

    # 终端节点收益：j = 0..steps 对应 S * u^(steps - 2*j)
    # 使用对数递推避免 pow 精度问题
    vals_am = [0.0] * (steps + 1)
    vals_eu = [0.0] * (steps + 1)
    for j in range(steps + 1):
        st = S * (u ** (steps - j)) * (d ** j)
        payoff = st - K if st > K else 0.0
        vals_am[j] = payoff
        vals_eu[j] = payoff

    c_u = c_d = c_ud = 0.0
    max_diff = 0.0

    for step in range(steps - 1, -1, -1):
        for j in range(step + 1):
            cont_am = disc * (p * vals_am[j] + q * vals_am[j + 1])
            cont_eu = disc * (p * vals_eu[j] + q * vals_eu[j + 1])
            st = S * (u ** (step - j)) * (d ** j)
            intr = st - K if st > K else 0.0
            v_am = cont_am if cont_am >= intr else intr
            vals_am[j] = v_am
            vals_eu[j] = cont_eu
            diff = abs(v_am - cont_eu)
            if diff > max_diff:
                max_diff = diff
        if step == 2:
            c_ud = vals_am[1]
        elif step == 1:
            c_u = vals_am[0]
            c_d = vals_am[1]

    price = vals_am[0]
    delta = (c_u - c_d) / (S * u - S * d)
    omega = (delta * S / price) if price > 1e-15 else float("inf")
    theta_year = (c_ud - price) / (2.0 * dt)
    return price, delta, omega, theta_year, max_diff


def map_price(v: int, gg: int, dd: int) -> float:
    """将序型整数价位映射到以 GG = 100.0、前枢振幅 max(GG - DD, 1) = 10% 为刻度的正价格。"""
    amp = max(gg - dd, 1)
    p = 100.0 + 10.0 * (v - gg) / amp
    return max(p, 5.0)


def quantiles(xs):
    if not xs:
        return None
    s = sorted(xs)
    n = len(s)
    def q(frac):
        idx = min(n - 1, max(0, int(round(frac * (n - 1)))))
        return s[idx]
    return {
        "n": n,
        "mean": sum(s) / n,
        "p10": q(0.10),
        "p50": q(0.50),
        "p90": q(0.90),
        "min": s[0],
        "max": s[-1],
    }


def main():
    if len(sys.argv) < 2:
        print("Usage: crr_census.py <events.jsonl>", file=sys.stderr)
        sys.exit(2)

    events_by_len = defaultdict(list)
    with open(sys.argv[1], "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line or not line.startswith("{"):
                continue
            obj = json.loads(line)
            events_by_len[obj["len"]].append(obj)

    sigmas = [0.20, 0.40, 0.60]
    days_list = [30, 90, 180]
    rates = [0.00, 0.04]

    cache = {}
    def cached_crr(S_key: float, K: float, days: int, sigma: float, r: float):
        sk = round(S_key, 2)
        key = (sk, K, days, sigma, r)
        if key not in cache:
            cache[key] = crr_american_call(sk, K, days / TRADING_DAYS_PER_YEAR, sigma, r, CRR_STEPS)
        return cache[key]

    max_am_eu_global = 0.0

    for n_len in sorted(events_by_len.keys()):
        evs = events_by_len[n_len]
        prot_evs = [e for e in evs if e["kind"] == "prot"]
        fail_evs = [e for e in evs if e["kind"] == "fail"]
        print(f"================ LEN={n_len} (prot={len(prot_evs)}, fail={len(fail_evs)}) ================")
        for r in rates:
            for days in days_list:
                for sigma in sigmas:
                    c_gg, d_gg, om_gg, th_gg, diff_gg = cached_crr(100.0, 100.0, days, sigma, r)
                    max_am_eu_global = max(max_am_eu_global, diff_gg)

                    # 1. 保护区内 Δ、Ω（以保护区最低端点 S_min 与末端点 S_end 统计）
                    prot_d_min, prot_om_min = [], []
                    prot_d_end, prot_om_end = [], []
                    prot_g1_ok = 0
                    for e in prot_evs:
                        s_min = map_price(e["sMin"], e["gg"], e["dd"])
                        s_end = map_price(e["sEnd"], e["gg"], e["dd"])
                        _, d1, om1, _, df1 = cached_crr(s_min, 100.0, days, sigma, r)
                        _, d2, om2, _, df2 = cached_crr(s_end, 100.0, days, sigma, r)
                        max_am_eu_global = max(max_am_eu_global, df1, df2)
                        prot_d_min.append(d1)
                        prot_om_min.append(om1)
                        prot_d_end.append(d2)
                        prot_om_end.append(om2)
                        if d1 > d_gg and om1 < om_gg and d2 > d_gg and om2 < om_gg:
                            prot_g1_ok += 1

                    # 2. 失效首次可观察前缀上的 Δ、Ω（取首次改写前缀内的最低端点 S_fail ≤ GG）
                    fail_d, fail_om = [], []
                    fail_g2_ok = 0
                    for e in fail_evs:
                        s_fail = map_price(e["sFail"], e["gg"], e["dd"])
                        _, d1, om1, _, df1 = cached_crr(s_fail, 100.0, days, sigma, r)
                        max_am_eu_global = max(max_am_eu_global, df1)
                        fail_d.append(d1)
                        fail_om.append(om1)
                        if d1 <= d_gg + 1e-12 and om1 >= om_gg - 1e-12:
                            fail_g2_ok += 1

                    # 3. 等待确认期间的时间价值损失分布（对所有保护区入场价 p，测 L=1(12d/15d), L=2(24d/30d), L=4(48d/60d)）
                    loss_stats = {}
                    for label, dk in [("L1_12d", 12), ("L1_15d", 15), ("L2_24d", 24), ("L2_30d", 30), ("L4_48d", 48), ("L4_60d", 60)]:
                        pct_losses = []
                        deq_losses = []
                        for e in prot_evs:
                            s_ent = map_price(e["pEntry"], e["gg"], e["dd"])
                            c0, d0, _, _, _ = cached_crr(s_ent, 100.0, days, sigma, r)
                            rem = max(0, days - dk)
                            c1, _, _, _, _ = cached_crr(s_ent, 100.0, rem, sigma, r)
                            loss = c0 - c1
                            tv0 = max(c0 - max(s_ent - 100.0, 0.0), 1e-9)
                            pct_losses.append(100.0 * loss / tv0)
                            deq_losses.append(loss / d0)
                        q_pct = quantiles(pct_losses)
                        q_deq = quantiles(deq_losses)
                        loss_stats[label] = (q_pct["p50"], q_deq["p50"]) if q_pct else (0.0, 0.0)

                    qp_d = quantiles(prot_d_min)
                    qp_om = quantiles(prot_om_min)
                    qf_d = quantiles(fail_d)
                    qf_om = quantiles(fail_om)
                    print(
                        f"r={r*100:.0f}% T={days:3d}d sig={sigma*100:.0f}% | "
                        f"GG(C={c_gg:.2f},D={d_gg:.3f},Om={om_gg:.2f}) | "
                        f"ProtMin D={qp_d['p10']:.3f}/{qp_d['p50']:.3f}/{qp_d['p90']:.3f} "
                        f"Om={qp_om['p10']:.2f}/{qp_om['p50']:.2f}/{qp_om['p90']:.2f} ok={prot_g1_ok}/{len(prot_evs)} | "
                        f"Fail D={qf_d['p10']:.3f}/{qf_d['p50']:.3f}/{qf_d['p90']:.3f} "
                        f"Om={qf_om['p10']:.2f}/{qf_om['p50']:.2f}/{qf_om['p90']:.2f} ok={fail_g2_ok}/{len(fail_evs)} | "
                        f"TVLossMed%(deq$) L1(12d)={loss_stats['L1_12d'][0]:.1f}%({loss_stats['L1_12d'][1]:.2f}) "
                        f"L2(24d)={loss_stats['L2_24d'][0]:.1f}%({loss_stats['L2_24d'][1]:.2f}) "
                        f"L4(48d)={loss_stats['L4_48d'][0]:.1f}%({loss_stats['L4_48d'][1]:.2f}) "
                        f"L4(60d)={loss_stats['L4_60d'][0]:.1f}%({loss_stats['L4_60d'][1]:.2f})"
                    )
    print(f"MAX_AM_EU_CALL_DIFF={max_am_eu_global:.3e} (steps={CRR_STEPS})")


if __name__ == "__main__":
    main()
