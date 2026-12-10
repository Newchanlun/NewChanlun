import ctypes, time

LIB_PATH = "/Volumes/AgentStorage/fm/tmp/fm-pre-2634-conj3-kline/crr_chan_engine.dylib"
lib = ctypes.CDLL(LIB_PATH)
lib.enum_zigzag.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_int32), ctypes.c_int64]
lib.enum_zigzag.restype = ctypes.c_int64
lib.eval_single_points.argtypes = [ctypes.POINTER(ctypes.c_double), ctypes.c_int, ctypes.c_void_p]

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

lib.crr_price.argtypes = [
    ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
    ctypes.c_double, ctypes.c_int, ctypes.c_int, ctypes.c_int,
    ctypes.POINTER(CRRResult)
]
lib.eval_single_points.argtypes = [ctypes.POINTER(ctypes.c_double), ctypes.c_int, ctypes.POINTER(ChanEvalOut)]

# Premise-filtered 10-seg scan: generate all 8-seg paths extended by 2 up-guarded steps
# AND sample/enumerate 10-seg paths where K1/K2/K3/K4 premises hold.
# Actually, let's check how many 10-seg zigzags have first-block up departure (cut j=4) and guard window > GG:
# We can generate 10-seg zigzags with fixed prefix structure [1,0,1,0,3,2,...] or all 7-seg prefixes with p_0=0,p_1=1
# Even simpler: 9-seg full has 2,018,686; filter 9-seg paths with up-departure at cut j=4 and guard, then enumerate ALL
# 10-seg extensions (10-seg premise-filtered exhaustive over structural-stop-guard + K3!).
t0 = time.time()
cnt8 = lib.enum_zigzag(8, None, 0)
buf8 = (ctypes.c_int32 * (cnt8 * 9))()
lib.enum_zigzag(8, buf8, cnt8)

# Precompute CRR call/put price table at fixed T=90d, sigma=0.4, r=0.04, K=100 for S = 100 + 2*k (k=0..11)
call_tbl = []
put_tbl = []
for k in range(12):
    res = CRRResult()
    lib.crr_price(100.0 + 2.0 * k, 100.0, 90.0 / 365.0, 0.04, 0.4, 200, 1, 1, ctypes.byref(res))
    call_tbl.append(res.price)
    lib.crr_price(100.0 + 2.0 * k, 100.0, 90.0 / 365.0, 0.04, 0.4, 200, 0, 1, ctypes.byref(res))
    put_tbl.append(res.price)

assert all(call_tbl[i] < call_tbl[i+1] for i in range(11))
assert all(put_tbl[i] > put_tbl[i+1] for i in range(11))

# Enumerate 10-seg premise-filtered set: start from all 8-seg zigzags that have a cut at 4 and
# pts[4] > max(pts[0..3]) (up departure) and pts[5..8] > GG, extend by all 2-step dense zigzag endings (10 segs)
# staying above GG.
checked_10 = 0
diffs_10 = 0
out_s = ChanEvalOut()
out_c = ChanEvalOut()
out_p = ChanEvalOut()
out_k3 = ChanEvalOut()

for idx in range(cnt8):
    base = idx * 9
    p = [int(buf8[base + k]) for k in range(9)]
    # Premise: starts down (p[0]>p[1]), first 4 pts form center, p[4] breaks above max(p[0..3])=GG,
    # and p[5..8] > GG (guard window above GG, so K <= GG keeps all guard points > K)
    if not (p[0] > p[1]):
        continue
    gg = max(p[0], p[1], p[2], p[3])
    zd = max(min(p[0], p[1]), min(p[1], p[2]), min(p[2], p[3]))
    zg = min(max(p[0], p[1]), max(p[1], p[2]), max(p[2], p[3]))
    if zd > zg:
        continue
    if not (p[4] > gg and min(p[5], p[6], p[7], p[8]) > gg):
        continue
    # p[7] < p[8] (up) since 0->1 down, 1->2 up, ..., 7->8 up.
    # Extend by p9 < p8 (with p9 > gg) and p10 > p9 (up to max(p)+2)
    mx = max(p)
    for p9 in range(gg + 1, p[8]):
        for p10 in range(p9 + 1, mx + 2):
            pts10 = p + [p9, p10]
            # compress
            vals = sorted(set(pts10))
            mp = {v: i for i, v in enumerate(vals)}
            c10 = [mp[v] for v in pts10]
            arr_s = (ctypes.c_double * 11)(*[float(x) for x in c10])
            arr_c = (ctypes.c_double * 11)(*[call_tbl[x] for x in c10])
            arr_p = (ctypes.c_double * 11)(*[put_tbl[x] for x in c10])
            # K3: K = mp[gg] (so on drop 4, all pts > K; full sequence shifted by K=0 checks K <= min)
            arr_k3 = (ctypes.c_double * 11)(*[max(float(x) - 0.0, 0.0) for x in c10])
            lib.eval_single_points(arr_s, 10, ctypes.byref(out_s))
            lib.eval_single_points(arr_c, 10, ctypes.byref(out_c))
            lib.eval_single_points(arr_p, 10, ctypes.byref(out_p))
            # Check K1 (cuts & sigs identical) and K2 (cuts identical, buy/sell swapped: bit0<->bit1, bit2<->bit3)
            ok = (out_s.ncuts == out_c.ncuts == out_p.ncuts)
            if ok:
                for i in range(out_s.ncuts):
                    if not (out_s.cuts[i] == out_c.cuts[i] == out_p.cuts[i]):
                        ok = False; break
            if ok:
                for c in range(11):
                    ss = out_s.sig[c]
                    sc = out_c.sig[c]
                    sp = out_p.sig[c]
                    # swap bit0<->bit1 (p3b/p3s), bit2<->bit3 (cob/cos), bit4<->bit5 (ob/os)
                    swapped = (((ss & 1) << 1) | ((ss & 2) >> 1) |
                               ((ss & 4) << 1) | ((ss & 8) >> 1) |
                               ((ss & 16) << 1) | ((ss & 32) >> 1))
                    if sc != ss or sp != swapped:
                        ok = False; break
            # Also check K3 on guard window drop 4 with K = mp[gg]
            if ok:
                g_pts = c10[4:]
                K_gg = float(mp[gg])
                arr_gs = (ctypes.c_double * 7)(*[float(x) for x in g_pts])
                arr_gk = (ctypes.c_double * 7)(*[max(float(x) - K_gg, 0.0) for x in g_pts])
                lib.eval_single_points(arr_gs, 6, ctypes.byref(out_s))
                lib.eval_single_points(arr_gk, 6, ctypes.byref(out_k3))
                if out_s.ncuts != out_k3.ncuts or any(out_s.cuts[i] != out_k3.cuts[i] for i in range(out_s.ncuts)) or any(out_s.sig[c] != out_k3.sig[c] for c in range(7)):
                    ok = False
            checked_10 += 1
            if not ok:
                diffs_10 += 1

print(f"10-seg premise-filtered (structural stop guard + K1/K2/K3): checked={checked_10}, diffs={diffs_10}, elapsed={time.time()-t0:.2f}s")
