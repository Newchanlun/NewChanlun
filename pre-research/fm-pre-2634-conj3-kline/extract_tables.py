import ctypes, json, statistics, time
from collections import defaultdict

LIB_PATH = "/Volumes/AgentStorage/fm/tmp/fm-pre-2634-conj3-kline/crr_chan_engine.dylib"
STUDY_JSON = "/Volumes/AgentStorage/fm/tmp/fm-pre-2634-conj3-kline/study_results.json"

with open(STUDY_JSON) as f:
    data = json.load(f)
grid = data["grid"]

print("=== A. PUT EARLY EXERCISE SUMMARY (PUT ROWS WITH r=0.04) ===")
for ds in ["len8_full", "len9_full", "len15_rand", "len17_rand"]:
    print(f"--- {ds} ---")
    for m in ["DEEP_ITM30", "ITM10", "ATM", "OTM10"]:
        rows = [r for r in grid if r["dataset"] == ds and r["opt"] == "put" and r["r"] == 0.04 and r["moneyness"] == m]
        if not rows:
            continue
        for iv in ["const", "rw"]:
            sub = [r for r in rows if r["iv_mode"] == iv]
            if not sub:
                continue
            ae_n = sum(r["put_early_ex_breakdown"]["all_early_n"] for r in sub)
            pe_n = sum(r["put_early_ex_breakdown"]["partial_early_n"] for r in sub)
            ne_n = sum(r["put_early_ex_breakdown"]["no_early_n"] for r in sub)
            ae_cut = sum((r["put_early_ex_breakdown"]["all_early_cut_diff"] or 0) * r["put_early_ex_breakdown"]["all_early_n"] for r in sub)
            ae_sig = sum((r["put_early_ex_breakdown"]["all_early_sig_diff"] or 0) * r["put_early_ex_breakdown"]["all_early_n"] for r in sub)
            pe_cut = sum((r["put_early_ex_breakdown"]["partial_early_cut_diff"] or 0) * r["put_early_ex_breakdown"]["partial_early_n"] for r in sub)
            pe_sig = sum((r["put_early_ex_breakdown"]["partial_early_sig_diff"] or 0) * r["put_early_ex_breakdown"]["partial_early_n"] for r in sub)
            ne_cut = sum((r["put_early_ex_breakdown"]["no_early_cut_diff"] or 0) * r["put_early_ex_breakdown"]["no_early_n"] for r in sub)
            ne_sig = sum((r["put_early_ex_breakdown"]["no_early_sig_diff"] or 0) * r["put_early_ex_breakdown"]["no_early_n"] for r in sub)
            def pct(a, b):
                return f"{a/b*100:.2f}%" if b > 0 else "N/A"
            print(f"  {m:10s} {iv:5s}: all_early={ae_n:7d} (cut={pct(ae_cut,ae_n):>6s}, sig={pct(ae_sig,ae_n):>6s}) | "
                  f"partial={pe_n:7d} (cut={pct(pe_cut,pe_n):>6s}, sig={pct(pe_sig,pe_n):>6s}) | "
                  f"no_early={ne_n:7d} (cut={pct(ne_cut,ne_n):>6s}, sig={pct(ne_sig,ne_n):>6s})")

print("\n=== B. K5 BUY/SELL TIMING SUMMARY (ATM/ITM10/OTM10) ===")
for ds in ["len8_full", "len9_full", "len15_rand", "len17_rand"]:
    print(f"--- {ds} ---")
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
        bs, bo, ss, so = v["bs"], v["bo"], v["ss"], v["so"]
        print(f"  {k[0]:4s} {k[1]:5s}: BUY stock_early={bs:7d}({bs/max(btot,1)*100:5.2f}%) opt_early={bo:7d}({bo/max(btot,1)*100:5.2f}%) | "
              f"SELL stock_early={ss:7d}({ss/max(stot,1)*100:5.2f}%) opt_early={so:7d}({so/max(stot,1)*100:5.2f}%)")

print("\n=== C. K5 OMEGA & |DELTA| POOLED ACROSS len15_rand & len17_rand ===")
for ds in ["len15_rand", "len17_rand"]:
    print(f"--- {ds} (ATM/ITM10/OTM10) ---")
    for opt in ["call", "put"]:
        for iv in ["const", "rw"]:
            rows = [r for r in grid if r["dataset"] == ds and r["opt"] == opt and r["iv_mode"] == iv and r["moneyness"] in ("ATM", "ITM10", "OTM10")]
            dn = sum(r["dist_diff"]["omega"]["n"] for r in rows)
            sn = sum(r["dist_same"]["omega"]["n"] for r in rows)
            d_om = sum(r["dist_diff"]["omega"]["mean"] * r["dist_diff"]["omega"]["n"] for r in rows) / max(dn, 1)
            s_om = sum(r["dist_same"]["omega"]["mean"] * r["dist_same"]["omega"]["n"] for r in rows) / max(sn, 1)
            d_dl = sum(r["dist_diff"]["abs_delta"]["mean"] * r["dist_diff"]["abs_delta"]["n"] for r in rows) / max(dn, 1)
            s_dl = sum(r["dist_same"]["abs_delta"]["mean"] * r["dist_same"]["abs_delta"]["n"] for r in rows) / max(sn, 1)
            print(f"  {opt:4s} {iv:5s}: diff_n={dn:6d} (mean_Ω={d_om:6.2f}, mean_|Δ|={d_dl:.3f}) | same_n={sn:6d} (mean_Ω={s_om:6.2f}, mean_|Δ|={s_dl:.3f})")

print("\n=== D. BY MONEYNESS x T_days x SIGMA (len15_rand & len17_rand, r=4%) ===")
for ds in ["len15_rand", "len17_rand"]:
    print(f"--- {ds} (r=4%) ---")
    for opt in ["call", "put"]:
        for iv in ["const", "rw"]:
            for m in ["ITM10", "ATM", "OTM10"]:
                for T in [30, 90, 180]:
                    rows = [r for r in grid if r["dataset"] == ds and r["opt"] == opt and r["iv_mode"] == iv and r["r"] == 0.04 and r["moneyness"] == m and r["T_days"] == T]
                    cut_m = statistics.mean(r["cut_diff_rate"] for r in rows) * 100
                    sig_m = statistics.mean(r["sig_diff_rate"] for r in rows) * 100
                    miss_m = statistics.mean(r["opt_miss_rate"] for r in rows) * 100
                    extra_m = statistics.mean(r["opt_extra_rate"] for r in rows) * 100
                    dn = sum(r["dist_diff"]["omega"]["n"] for r in rows)
                    d_om = sum(r["dist_diff"]["omega"]["mean"] * r["dist_diff"]["omega"]["n"] for r in rows) / max(dn, 1)
                    d_dl = sum(r["dist_diff"]["abs_delta"]["mean"] * r["dist_diff"]["abs_delta"]["n"] for r in rows) / max(dn, 1)
                    print(f"  {opt:4s} {iv:5s} {m:6s} T={T:3d}d: cut={cut_m:5.2f}% sig={sig_m:5.2f}% miss={miss_m:5.2f}% extra={extra_m:5.2f}% | diff_Ω={d_om:5.2f} diff_|Δ|={d_dl:.3f}")

print("\n=== E. BY SIGMA (len8_full, len9_full, len15_rand, len17_rand, ATM/ITM10/OTM10) ===")
for ds in ["len8_full", "len9_full", "len15_rand", "len17_rand"]:
    print(f"--- {ds} ---")
    for opt in ["call", "put"]:
        for iv in ["const", "rw"]:
            for sig in [0.2, 0.4, 0.6]:
                rows = [r for r in grid if r["dataset"] == ds and r["opt"] == opt and r["iv_mode"] == iv and r["sigma"] == sig and r["moneyness"] in ("ATM", "ITM10", "OTM10")]
                if not rows:
                    continue
                cut_m = statistics.mean(r["cut_diff_rate"] for r in rows) * 100
                sig_m = statistics.mean(r["sig_diff_rate"] for r in rows) * 100
                print(f"  {opt:4s} {iv:5s} sig={int(sig*100):2d}% (cfgs={len(rows):2d}): cut={cut_m:5.2f}% sig={sig_m:5.2f}%")

print("\n=== F. CHECK r=0% vs r=4% EFFECT (len15_rand, ATM/ITM10/OTM10) ===")
for opt in ["call", "put"]:
    for iv in ["const", "rw"]:
        for rval in [0.0, 0.04]:
            rows = [r for r in grid if r["dataset"] == "len15_rand" and r["opt"] == opt and r["iv_mode"] == iv and r["r"] == rval and r["moneyness"] in ("ATM", "ITM10", "OTM10")]
            cut_m = statistics.mean(r["cut_diff_rate"] for r in rows) * 100
            sig_m = statistics.mean(r["sig_diff_rate"] for r in rows) * 100
            print(f"  {opt:4s} {iv:5s} r={int(rval*100)}% (cfgs={len(rows):2d}): cut={cut_m:5.2f}% sig={sig_m:5.2f}%")
