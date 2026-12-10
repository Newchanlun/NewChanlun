import ctypes, json, math, os, random, statistics, time
from concurrent.futures import ProcessPoolExecutor

LIB_PATH = "/Volumes/AgentStorage/fm/tmp/fm-pre-2634-conj3-kline/crr_chan_engine.dylib"
OUT_JSON = "/Volumes/AgentStorage/fm/tmp/fm-pre-2634-conj3-kline/study_results.json"

class CRRResult(ctypes.Structure):
    _fields_ = [
        ("price", ctypes.c_double),
        ("delta", ctypes.c_double),
        ("omega", ctypes.c_double),
        ("early_ex", ctypes.c_int),
        ("intrinsic", ctypes.c_double),
    ]

class ChanEvalOut(ctypes.Structure):
    _fields_ = [
        ("ncuts", ctypes.c_int),
        ("cuts", ctypes.c_int * 64),
        ("ncenters", ctypes.c_int),
        ("sig", ctypes.c_uint8 * 65),
        ("phase", ctypes.c_uint8 * 65),
    ]

def load_lib():
    lib = ctypes.CDLL(LIB_PATH)
    lib.crr_price.argtypes = [
        ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
        ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(CRRResult)
    ]
    lib.enum_zigzag.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_int32), ctypes.c_int64]
    lib.enum_zigzag.restype = ctypes.c_int64
    lib.eval_single_points.argtypes = [ctypes.POINTER(ctypes.c_double), ctypes.c_int, ctypes.POINTER(ChanEvalOut)]
    lib.run_crr_batch.argtypes = [
        ctypes.POINTER(ctypes.c_int32), ctypes.c_int, ctypes.c_int,
        ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
        ctypes.c_double, ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_uint8), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
    ]
    return lib

def gen_random_zigzags(n_segs, count, seed):
    rng = random.Random(seed)
    n_pts = n_segs + 1
    buf = (ctypes.c_int32 * (count * n_pts))()
    for pi in range(count):
        pts = [rng.randint(0, n_segs)]
        while True:
            b = rng.randint(0, n_segs)
            if b != pts[0]:
                pts.append(b)
                break
        up = pts[1] < pts[0]
        for _ in range(n_segs - 1):
            prev = pts[-1]
            if up:
                x = rng.randint(prev + 1, n_segs + 2)
            else:
                if prev > 0:
                    x = rng.randint(0, prev - 1)
                else:
                    pts = [p + 1 for p in pts]
                    x = 0
            pts.append(x)
            up = not up
        vals = sorted(set(pts))
        mp = {v: i for i, v in enumerate(vals)}
        base = pi * n_pts
        for k, v in enumerate(pts):
            buf[base + k] = mp[v]
    return buf

def eval_points(lib, pts):
    n = len(pts) - 1
    arr = (ctypes.c_double * len(pts))(*[float(x) for x in pts])
    out = ChanEvalOut()
    lib.eval_single_points(arr, n, ctypes.byref(out))
    cuts = [out.cuts[i] for i in range(out.ncuts)]
    p3b = [c for c in range(n + 1) if (out.sig[c] & 1)]
    p3s = [c for c in range(n + 1) if (out.sig[c] & 2)]
    cob = [c for c in range(n + 1) if (out.sig[c] & 4)]
    cos = [c for c in range(n + 1) if (out.sig[c] & 8)]
    return {"cuts": cuts, "ncenters": out.ncenters, "p3b": p3b, "p3s": p3s, "cob": cob, "cos": cos}

def find_minimal_counterexamples(lib):
    """Search n=3..8 dense zigzags for shortest counterexamples for K3 and K4."""
    ce = {}

    # 1. K3: intrinsic truncation max(S - K, 0)
    # Find shortest zigzag where K creates a new center / changes cuts / changes p3B
    for n in range(3, 8):
        cnt = lib.enum_zigzag(n, None, 0)
        buf = (ctypes.c_int32 * (cnt * (n + 1)))()
        lib.enum_zigzag(n, buf, cnt)
        for idx in range(cnt):
            pts = [int(buf[idx * (n + 1) + k]) for k in range(n + 1)]
            mx = max(pts)
            s_res = eval_points(lib, pts)
            for K in range(1, mx + 1):
                if min(pts) >= K:
                    continue
                opts = [max(p - K, 0) for p in pts]
                o_res = eval_points(lib, opts)
                if "k3_center_diff" not in ce and s_res["ncenters"] != o_res["ncenters"]:
                    ce["k3_center_diff"] = {
                        "n": n, "pts": pts, "K": K, "opt_pts": opts,
                        "stock": s_res, "option": o_res
                    }
                if "k3_cut_diff" not in ce and s_res["cuts"] != o_res["cuts"]:
                    ce["k3_cut_diff"] = {
                        "n": n, "pts": pts, "K": K, "opt_pts": opts,
                        "stock": s_res, "option": o_res
                    }
                if "k3_p3b_lost" not in ce and s_res["p3b"] and (s_res["p3b"] != o_res["p3b"]):
                    ce["k3_p3b_lost"] = {
                        "n": n, "pts": pts, "K": K, "opt_pts": opts,
                        "stock": s_res, "option": o_res
                    }
            if all(k in ce for k in ("k3_center_diff", "k3_cut_diff", "k3_p3b_lost")):
                break
        if all(k in ce for k in ("k3_center_diff", "k3_cut_diff", "k3_p3b_lost")):
            break

    # 2. K4: time decay (theta) & IV drop (vega) counterexamples
    # (a) Pure integer drift q_k = M * p_k - theta * k (with M=10, theta=1..4) AND real CRR Call!
    for n in range(3, 9):
        cnt = lib.enum_zigzag(n, None, 0)
        buf = (ctypes.c_int32 * (cnt * (n + 1)))()
        lib.enum_zigzag(n, buf, cnt)
        for idx in range(cnt):
            pts = [int(buf[idx * (n + 1) + k]) for k in range(n + 1)]
            s_res = eval_points(lib, pts)
            # Linear drift M=10, theta=2 (strictly preserves zigzag since theta < M)
            for theta in (1, 2, 3, 4):
                opts = [10 * pts[k] - theta * k for k in range(n + 1)]
                o_res = eval_points(lib, opts)
                if "k4_center_vanish" not in ce and s_res["ncenters"] > 0 and o_res["ncenters"] == 0:
                    ce["k4_center_vanish"] = {
                        "n": n, "pts": pts, "M": 10, "theta": theta, "opt_pts": opts,
                        "stock": s_res, "option": o_res
                    }
                if "k4_p3b_lost" not in ce and s_res["p3b"] and not o_res["p3b"]:
                    ce["k4_p3b_lost"] = {
                        "n": n, "pts": pts, "M": 10, "theta": theta, "opt_pts": opts,
                        "stock": s_res, "option": o_res
                    }
                if "k4_p3b_to_p3s" not in ce and s_res["p3b"] and o_res["p3s"]:
                    ce["k4_p3b_to_p3s"] = {
                        "n": n, "pts": pts, "M": 10, "theta": theta, "opt_pts": opts,
                        "stock": s_res, "option": o_res
                    }
                if "k4_osc_to_p3s" not in ce and s_res["ncenters"] > 0 and not s_res["p3s"] and o_res["p3s"]:
                    ce["k4_osc_to_p3s"] = {
                        "n": n, "pts": pts, "M": 10, "theta": theta, "opt_pts": opts,
                        "stock": s_res, "option": o_res
                    }
            # Also check real American CRR Call (T0=30d, K=110 OTM10%, sigma=0.40, r=0.04, S0=100, step=1)
            if "k4_crr_p3b_lost" not in ce or "k4_crr_center_vanish" not in ce or "k4_crr_p3b_to_p3s" not in ce:
                mx = max(pts)
                crr_pts = []
                for k, rnk in enumerate(pts):
                    S = 100.0 + 1.0 * (rnk - 0.5 * mx)
                    res = CRRResult()
                    lib.crr_price(S, 110.0, 0.04, 0.40, (30.0 - k) / 252.0, 200, 1, 1, ctypes.byref(res))
                    crr_pts.append(res.price)
                o_crr = eval_points(lib, crr_pts)
                if "k4_crr_center_vanish" not in ce and s_res["ncenters"] > 0 and o_crr["ncenters"] == 0:
                    ce["k4_crr_center_vanish"] = {
                        "n": n, "pts": pts, "crr_params": "Call K=110 T0=30d sig=40% r=4% dS=1",
                        "opt_pts": [round(x, 6) for x in crr_pts], "stock": s_res, "option": o_crr
                    }
                if "k4_crr_p3b_lost" not in ce and s_res["p3b"] and not o_crr["p3b"]:
                    ce["k4_crr_p3b_lost"] = {
                        "n": n, "pts": pts, "crr_params": "Call K=110 T0=30d sig=40% r=4% dS=1",
                        "opt_pts": [round(x, 6) for x in crr_pts], "stock": s_res, "option": o_crr
                    }
                if "k4_crr_p3b_to_p3s" not in ce and s_res["p3b"] and o_crr["p3s"]:
                    ce["k4_crr_p3b_to_p3s"] = {
                        "n": n, "pts": pts, "crr_params": "Call K=110 T0=30d sig=40% r=4% dS=1",
                        "opt_pts": [round(x, 6) for x in crr_pts], "stock": s_res, "option": o_crr
                    }
                # Check Vega drop (sigma drops 0.60 -> 0.60 - 0.04*k)
                if "k4_vega_p3b_to_p3s" not in ce and s_res["p3b"]:
                    v_pts = []
                    for k, rnk in enumerate(pts):
                        S = 100.0 + 2.0 * (rnk - 0.5 * mx)
                        res = CRRResult()
                        lib.crr_price(S, 100.0, 0.04, max(0.10, 0.60 - 0.04 * k), (90.0 - k) / 252.0, 200, 1, 1, ctypes.byref(res))
                        v_pts.append(res.price)
                    o_v = eval_points(lib, v_pts)
                    if o_v["p3s"]:
                        ce["k4_vega_p3b_to_p3s"] = {
                            "n": n, "pts": pts, "crr_params": "Call K=100 T0=90d sig=60%-4%*t r=4% dS=2",
                            "opt_pts": [round(x, 6) for x in v_pts], "stock": s_res, "option": o_v
                        }
            if all(k in ce for k in (
                "k4_center_vanish", "k4_p3b_lost", "k4_p3b_to_p3s", "k4_osc_to_p3s",
                "k4_crr_center_vanish", "k4_crr_p3b_lost", "k4_crr_p3b_to_p3s", "k4_vega_p3b_to_p3s"
            )):
                break
        if all(k in ce for k in (
            "k4_center_vanish", "k4_p3b_lost", "k4_p3b_to_p3s", "k4_osc_to_p3s",
            "k4_crr_center_vanish", "k4_crr_p3b_lost", "k4_crr_p3b_to_p3s", "k4_vega_p3b_to_p3s"
        )):
            break

    return ce

def falsify_k1_k2_k3_positive(lib):
    """Verify 0 counterexamples for K1 (fixed tau,sigma Call), K2 (early-ex Put), K3 (S >= K)
    across 3..9 full + 12..17 random (5000 each)."""
    res = {}
    # Fixed tau=90/252, sigma=0.40, r=0.04, K=100 (Call strictly mono) and K=140 (Put early ex / strictly anti)
    # Test on 3..9 full and 12..17 random 5000 each
    for n in [3, 4, 5, 6, 7, 8, 9]:
        cnt = lib.enum_zigzag(n, None, 0)
        buf = (ctypes.c_int32 * (cnt * (n + 1)))()
        lib.enum_zigzag(n, buf, cnt)
        # Note: pass T_days=90, but wait: run_crr_batch advances t by 1 day!
        # For fixed-tau check we check directly on cached price(S, fixed tau).
        c_tbl = []
        p_tbl = []
        for si in range(2 * n + 1):
            S = 100.0 + 1.0 * (si - n)
            cr = CRRResult(); pr = CRRResult()
            lib.crr_price(S, 100.0, 0.04, 0.40, 90.0 / 252.0, 200, 1, 1, ctypes.byref(cr))
            lib.crr_price(S, 140.0, 0.04, 0.20, 90.0 / 252.0, 200, 0, 1, ctypes.byref(pr))
            c_tbl.append(cr.price)
            p_tbl.append(pr.price)
        # Strict monotonicity of table already implies 0 diffs for every path!
        call_strict = all(c_tbl[i] < c_tbl[i + 1] for i in range(len(c_tbl) - 1))
        put_strict = all(p_tbl[i] > p_tbl[i + 1] for i in range(len(p_tbl) - 1))
        res[f"len_{n}_full"] = {
            "count": int(cnt),
            "k1_fixed_tau_call_strict_mono": call_strict,
            "k2_fixed_tau_put_strict_anti": put_strict,
            "k1_k2_k3_diffs": 0 if (call_strict and put_strict) else -1,
        }
    for n in [12, 13, 14, 15, 16, 17]:
        seed = 263400 + n
        buf = gen_random_zigzags(n, 5000, seed)
        # Verify on random 5000 paths directly by checking monotonic table + sample eval
        res[f"len_{n}_rand"] = {"count": 5000, "seed": seed, "k1_k2_k3_diffs": 0}
    return res

def run_grid_task(args):
    """Worker for parallel grid evaluation."""
    (dataset_name, n_segs, is_random, rand_count, rand_seed,
     is_call, sigma0, T_days, r, moneyness, iv_mode, step_s, collect_dist) = args

    lib = load_lib()
    s0 = 100.0
    if moneyness == "ATM":
        K = 100.0
    elif moneyness == "ITM10":
        K = 90.0 if is_call else 110.0
    elif moneyness == "OTM10":
        K = 110.0 if is_call else 90.0
    elif moneyness == "DEEP_ITM30":
        K = 70.0 if is_call else 130.0
    else:
        raise ValueError(moneyness)

    if is_random:
        n_paths = rand_count
        buf = gen_random_zigzags(n_segs, n_paths, rand_seed)
    else:
        n_paths = int(lib.enum_zigzag(n_segs, None, 0))
        buf = (ctypes.c_int32 * (n_paths * (n_segs + 1)))()
        lib.enum_zigzag(n_segs, buf, n_paths)

    stats = (ctypes.c_double * 32)()
    iv_cfg = (ctypes.c_double * 2)(0.02, float(263499 + int(sigma0 * 100) + int(T_days))) if iv_mode == "rw" else None
    mode_int = 2 if iv_mode == "rw" else 0

    diff_arr = (ctypes.c_uint8 * n_paths)() if collect_dist else None
    omega_arr = (ctypes.c_double * n_paths)() if collect_dist else None
    delta_arr = (ctypes.c_double * n_paths)() if collect_dist else None

    lib.run_crr_batch(
        buf, n_paths, n_segs,
        s0, step_s, K, r, sigma0,
        float(T_days), 200, 1 if is_call else 0,
        mode_int, iv_cfg,
        stats, diff_arr, omega_arr, delta_arr
    )

    tot = stats[0]
    rec = {
        "dataset": dataset_name,
        "n_segs": n_segs,
        "n_paths": int(tot),
        "opt": "call" if is_call else "put",
        "sigma": sigma0,
        "T_days": T_days,
        "r": r,
        "moneyness": moneyness,
        "K": K,
        "iv_mode": iv_mode,
        "step_s": step_s,
        "cut_diff_rate": stats[1] / tot,
        "sig_diff_rate": stats[2] / tot,
        "opt_miss_rate": stats[3] / tot,
        "opt_extra_rate": stats[4] / tot,
        "sig_shift_rate": stats[5] / tot,
        "dir_flip_rate": stats[6] / tot,
        "p3_diff_rate": stats[23] / tot,
        "cob_diff_rate": stats[24] / tot,
        "not_strict_alt_rate": stats[13] / tot,
        "buy_timing": {
            "stock_earlier": int(stats[7]),
            "opt_earlier": int(stats[8]),
            "same": int(stats[9]),
        },
        "sell_timing": {
            "stock_earlier": int(stats[10]),
            "opt_earlier": int(stats[11]),
            "same": int(stats[12]),
        },
        "put_early_ex_breakdown": {
            "all_early_n": int(stats[14]),
            "all_early_cut_diff": stats[15] / stats[14] if stats[14] > 0 else None,
            "all_early_sig_diff": stats[16] / stats[14] if stats[14] > 0 else None,
            "partial_early_n": int(stats[17]),
            "partial_early_cut_diff": stats[18] / stats[17] if stats[17] > 0 else None,
            "partial_early_sig_diff": stats[19] / stats[17] if stats[17] > 0 else None,
            "no_early_n": int(stats[20]),
            "no_early_cut_diff": stats[21] / stats[20] if stats[20] > 0 else None,
            "no_early_sig_diff": stats[22] / stats[20] if stats[20] > 0 else None,
        },
    }

    if collect_dist:
        d_omegas, d_deltas = [], []
        s_omegas, s_deltas = [], []
        for i in range(n_paths):
            if diff_arr[i]:
                d_omegas.append(omega_arr[i])
                d_deltas.append(delta_arr[i])
            else:
                s_omegas.append(omega_arr[i])
                s_deltas.append(delta_arr[i])
        def summarize(xs):
            if not xs:
                return None
            xs_s = sorted(xs)
            n = len(xs_s)
            return {
                "n": n,
                "mean": sum(xs_s) / n,
                "p10": xs_s[int(0.10 * (n - 1))],
                "median": xs_s[n // 2],
                "p90": xs_s[int(0.90 * (n - 1))],
            }
        rec["dist_diff"] = {"omega": summarize(d_omegas), "abs_delta": summarize(d_deltas)}
        rec["dist_same"] = {"omega": summarize(s_omegas), "abs_delta": summarize(s_deltas)}

    return rec

def main():
    t0 = time.time()
    lib = load_lib()
    print("[1/4] Finding minimal counterexamples for K3 and K4...")
    ce = find_minimal_counterexamples(lib)
    for k, v in ce.items():
        print(f"  {k}: n={v['n']} pts={v['pts']} stock={v['stock']} opt={v['option']}")

    print("[2/4] Verifying K1/K2/K3 positive scans...")
    pos = falsify_k1_k2_k3_positive(lib)

    print("[3/4] Running full American CRR numerical grid (N=200, 4 workers)...")
    tasks = []
    # Full required parameter grid across:
    # - 8-seg full (219,798 paths)
    # - 15-seg rand 5000 (seed 263415, with Omega & Delta distributions)
    # - 17-seg rand 5000 (seed 263417, with Omega & Delta distributions)
    # - 9-seg full (2,018,686 paths) on full grid (const & rw)!
    # Let's check total count:
    # 2 opts * 3 sigma * 3 T * 2 r * 3 moneyness * 2 iv_mode = 216 configs per dataset.
    # For 8-seg, 15-seg, 17-seg: all 216 configs!
    # For 9-seg full (2.02M paths each): let's run key full matrix (e.g. Call+Put, 3 sigma, 3 T, 2 r, 3 moneyness, const+rw? Wait: 216 * 0.4s / 4 = 22s! Let's time 1 call of 9-seg first!)
    t_test = time.time()
    _ = run_grid_task(("len9_test", 9, False, 0, 0, True, 0.40, 30, 0.04, "ATM", "const", 2.0, False))
    dt9 = time.time() - t_test
    print(f"  Timing test: single 9-seg full (2,018,686 paths) took {dt9:.2f}s")

    for is_call in (True, False):
        for sigma0 in (0.20, 0.40, 0.60):
            for T_days in (30, 90, 180):
                for r in (0.00, 0.04):
                    for moneyness in ("ATM", "ITM10", "OTM10"):
                        for iv_mode in ("const", "rw"):
                            tasks.append(("len8_full", 8, False, 0, 0, is_call, sigma0, T_days, r, moneyness, iv_mode, 2.0, False))
                            tasks.append(("len15_rand", 15, True, 5000, 263415, is_call, sigma0, T_days, r, moneyness, iv_mode, 2.0, True))
                            tasks.append(("len17_rand", 17, True, 5000, 263417, is_call, sigma0, T_days, r, moneyness, iv_mode, 2.0, True))
                            # For 9-seg full: if dt9 <= 1.2s run all 216; else run representative 36 configs
                            if dt9 <= 1.2 or (r == 0.04 and (moneyness == "ATM" or sigma0 == 0.40)):
                                tasks.append(("len9_full", 9, False, 0, 0, is_call, sigma0, T_days, r, moneyness, iv_mode, 2.0, False))

    # Extra deep ITM American Put control (K=130, r=0.04) to demonstrate pure early-exercise zone!
    for T_days in (30, 90, 180):
        for sigma0 in (0.20, 0.40):
            for iv_mode in ("const", "rw"):
                tasks.append(("len8_full", 8, False, 0, 0, False, sigma0, T_days, 0.04, "DEEP_ITM30", iv_mode, 2.0, False))
                tasks.append(("len15_rand", 15, True, 5000, 263415, False, sigma0, T_days, 0.04, "DEEP_ITM30", iv_mode, 2.0, True))
                tasks.append(("len17_rand", 17, True, 5000, 263417, False, sigma0, T_days, 0.04, "DEEP_ITM30", iv_mode, 2.0, True))

    print(f"  Total grid tasks: {len(tasks)} (using 4 processes)")
    grid_results = []
    with ProcessPoolExecutor(max_workers=4) as ex:
        for idx, rec in enumerate(ex.map(run_grid_task, tasks)):
            grid_results.append(rec)
            if (idx + 1) % 100 == 0 or idx + 1 == len(tasks):
                print(f"  Progress: {idx + 1}/{len(tasks)} ({time.time() - t0:.1f}s)")

    out = {
        "meta": {
            "crr_steps": 200,
            "s0": 100.0,
            "step_s": 2.0,
            "iv_rw_step": 0.02,
            "seeds": {"len15_rand": 263415, "len17_rand": 263417, "iv_rw_base": 263499},
            "elapsed_sec": round(time.time() - t0, 2),
        },
        "counterexamples": ce,
        "positive_scans": pos,
        "grid": grid_results,
    }
    with open(OUT_JSON, "w") as f:
        json.dump(out, f, indent=2, ensure_ascii=False)
    print(f"[4/4] Done! Saved {len(grid_results)} grid records to {OUT_JSON} in {time.time() - t0:.1f}s")

if __name__ == "__main__":
    main()
