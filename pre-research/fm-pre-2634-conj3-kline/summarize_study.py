import ctypes, json, math, statistics, time
from collections import defaultdict

LIB_PATH = "/Volumes/AgentStorage/fm/tmp/fm-pre-2634-conj3-kline/crr_chan_engine.dylib"
STUDY_JSON = "/Volumes/AgentStorage/fm/tmp/fm-pre-2634-conj3-kline/study_results.json"

with open(STUDY_JSON) as f:
    data = json.load(f)

grid = data["grid"]

print("=== 1. OVERALL BY DATASET x OPT x IV_MODE ===")
groups = defaultdict(list)
for r in grid:
    if r["moneyness"] in ("ATM", "ITM10", "OTM10"):
        groups[(r["dataset"], r["opt"], r["iv_mode"])].append(r)

for k in sorted(groups.keys()):
    rows = groups[k]
    n_cfg = len(rows)
    mean_cut = statistics.mean(r["cut_diff_rate"] for r in rows)
    mean_sig = statistics.mean(r["sig_diff_rate"] for r in rows)
    mean_miss = statistics.mean(r["opt_miss_rate"] for r in rows)
    mean_extra = statistics.mean(r["opt_extra_rate"] for r in rows)
    mean_shift = statistics.mean(r["sig_shift_rate"] for r in rows)
    mean_flip = statistics.mean(r["dir_flip_rate"] for r in rows)
    print(f"{k[0]:10s} {k[1]:4s} {k[2]:5s} (cfgs={n_cfg:2d}): "
          f"cut={mean_cut*100:5.2f}% sig={mean_sig*100:5.2f}% "
          f"miss={mean_miss*100:5.2f}% extra={mean_extra*100:5.2f}% "
          f"shift={mean_shift*100:5.2f}% flip={mean_flip*100:5.3f}%")

print("\n=== 2. BY MONEYNESS x T_days x IV_MODE (len8_full, len9_full, len15_rand, len17_rand) ===")
for ds in ["len8_full", "len9_full", "len15_rand", "len17_rand"]:
    print(f"\n--- {ds} ---")
    g2 = defaultdict(list)
    for r in grid:
        if r["dataset"] == ds:
            g2[(r["opt"], r["iv_mode"], r["moneyness"], r["T_days"])].append(r)
    for k in sorted(g2.keys()):
        rows = g2[k]
        print(f"  {k[0]:4s} {k[1]:5s} {k[2]:10s} T={k[3]:3d}d (cfgs={len(rows)}): "
              f"cut={statistics.mean(r['cut_diff_rate'] for r in rows)*100:5.2f}% "
              f"sig={statistics.mean(r['sig_diff_rate'] for r in rows)*100:5.2f}% "
              f"miss={statistics.mean(r['opt_miss_rate'] for r in rows)*100:5.2f}% "
              f"extra={statistics.mean(r['opt_extra_rate'] for r in rows)*100:5.2f}% "
              f"shift={statistics.mean(r['sig_shift_rate'] for r in rows)*100:5.2f}% "
              f"flip={statistics.mean(r['dir_flip_rate'] for r in rows)*100:5.3f}%")

print("\n=== 3. BY SIGMA x r (len8_full & len15_rand, ATM/ITM10/OTM10) ===")
for ds in ["len8_full", "len15_rand", "len17_rand"]:
    print(f"\n--- {ds} ---")
    g3 = defaultdict(list)
    for r in grid:
        if r["dataset"] == ds and r["moneyness"] in ("ATM", "ITM10", "OTM10"):
            g3[(r["opt"], r["iv_mode"], r["sigma"], r["r"])].append(r)
    for k in sorted(g3.keys()):
        rows = g3[k]
        print(f"  {k[0]:4s} {k[1]:5s} sig={int(k[2]*100):2d}% r={int(k[3]*100)}% (cfgs={len(rows)}): "
              f"cut={statistics.mean(r['cut_diff_rate'] for r in rows)*100:5.2f}% "
              f"sig={statistics.mean(r['sig_diff_rate'] for r in rows)*100:5.2f}%")

print("\n=== 4. AMERICAN PUT EARLY EXERCISE BREAKDOWN ===")
for ds in ["len8_full", "len9_full", "len15_rand", "len17_rand"]:
    print(f"\n--- {ds} (put, r=4%) ---")
    for r in grid:
        if r["dataset"] == ds and r["opt"] == "put" and r["r"] == 0.04:
            eb = r["put_early_ex_breakdown"]
            if eb["all_early_n"] > 0 or eb["partial_early_n"] > 0:
                print(f"  {r['moneyness']:10s} sig={int(r['sigma']*100):2d}% T={r['T_days']:3d}d iv={r['iv_mode']:5s}: "
                      f"all_early={eb['all_early_n']} (cut={eb['all_early_cut_diff']}, sig={eb['all_early_sig_diff']}) | "
                      f"partial={eb['partial_early_n']} (cut={eb['partial_early_cut_diff']}, sig={eb['partial_early_sig_diff']}) | "
                      f"no_early={eb['no_early_n']} (cut={eb['no_early_cut_diff']}, sig={eb['no_early_sig_diff']})")

print("\n=== 5. TIMING (K5: STOCK EARLIER vs OPT EARLIER vs SAME) ===")
for ds in ["len8_full", "len15_rand", "len17_rand"]:
    print(f"\n--- {ds} (ATM/ITM10/OTM10) ---")
    gt = defaultdict(lambda: {"bs": 0, "bo": 0, "beq": 0, "ss": 0, "so": 0, "seq": 0})
    for r in grid:
        if r["dataset"] == ds and r["moneyness"] in ("ATM", "ITM10", "OTM10"):
            k = (r["opt"], r["iv_mode"])
            gt[k]["bs"] += r["buy_timing"]["stock_earlier"]
            gt[k]["bo"] += r["buy_timing"]["opt_earlier"]
            gt[k]["beq"] += r["buy_timing"]["same"]
            gt[k]["ss"] += r["sell_timing"]["stock_earlier"]
            gt[k]["so"] += r["sell_timing"]["opt_earlier"]
            gt[k]["seq"] += r["sell_timing"]["same"]
    for k, v in sorted(gt.items()):
        btot = v["bs"] + v["bo"] + v["beq"]
        stot = v["ss"] + v["so"] + v["seq"]
        print(f"  {k[0]:4s} {k[1]:5s}: BUY stock_earlier={v['bs']} ({v['bs']/max(btot,1)*100:.2f}%) "
              f"opt_earlier={v['bo']} ({v['bo']/max(btot,1)*100:.2f}%) same={v['beq']} | "
              f"SELL stock_earlier={v['ss']} ({v['ss']/max(stot,1)*100:.2f}%) "
              f"opt_earlier={v['so']} ({v['so']/max(stot,1)*100:.2f}%) same={v['seq']}")

print("\n=== 6. K5 OMEGA & |DELTA| DISTRIBUTIONS (len15_rand & len17_rand) ===")
for ds in ["len15_rand", "len17_rand"]:
    print(f"\n--- {ds} ---")
    for r in grid:
        if r["dataset"] == ds and r["r"] == 0.04 and r["sigma"] == 0.4 and r["T_days"] in (30, 180) and r["moneyness"] in ("ITM10", "ATM", "OTM10"):
            dd = r["dist_diff"]
            dsame = r["dist_same"]
            print(f"  {r['opt']:4s} {r['moneyness']:6s} T={r['T_days']:3d}d iv={r['iv_mode']:5s}: "
                  f"sig_diff={r['sig_diff_rate']*100:5.2f}% | DIFF={dd} | SAME={dsame}")
