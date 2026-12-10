import json, statistics

with open("/Volumes/AgentStorage/fm/tmp/fm-pre-2634-conj3-kline/study_results.json") as f:
    data = json.load(f)
grid = data["grid"]

print("=== len9_full exact rows (all 60) ===")
for r in grid:
    if r["dataset"] == "len9_full":
        m = r["moneyness"]
        opt = r["opt"]
        iv = r["iv_mode"]
        sig = int(r["sigma"] * 100)
        T = r["T_days"]
        rv = int(r["r"] * 100)
        print(f"  {opt:4s} {iv:5s} {m:6s} sig={sig:2d}% T={T:3d}d r={rv}%: "
              f"cut={r['cut_diff_rate']*100:5.2f}% sig={r['sig_diff_rate']*100:5.2f}% "
              f"miss={r['opt_miss_rate']*100:5.2f}% extra={r['opt_extra_rate']*100:5.2f}% "
              f"shift={r['sig_shift_rate']*100:5.2f}%")

print("\n=== K5 OMEGA & |DELTA| p10/median/p90 on len15_rand (r=4%, sig=40%) ===")
for opt in ["call", "put"]:
    for iv in ["const", "rw"]:
        for m in ["ITM10", "ATM", "OTM10"]:
            for T in [30, 90, 180]:
                rows = [r for r in grid if r["dataset"] == "len15_rand" and r["opt"] == opt and r["iv_mode"] == iv and r["r"] == 0.04 and r["sigma"] == 0.4 and r["moneyness"] == m and r["T_days"] == T]
                r = rows[0]
                dd = r["dist_diff"]
                ds = r["dist_same"]
                print(f"  {opt:4s} {iv:5s} {m:6s} T={T:3d}d | sig_diff={r['sig_diff_rate']*100:5.2f}% | "
                      f"DIFF Ω={dd['omega']['median']:5.2f}[{dd['omega']['p10']:5.2f},{dd['omega']['p90']:5.2f}] |Δ|={dd['abs_delta']['median']:.3f}[{dd['abs_delta']['p10']:.3f},{dd['abs_delta']['p90']:.3f}] | "
                      f"SAME Ω={ds['omega']['median']:5.2f} |Δ|={ds['abs_delta']['median']:.3f}")
